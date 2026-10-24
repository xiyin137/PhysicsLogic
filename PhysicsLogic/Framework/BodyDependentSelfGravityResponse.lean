import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic

/-!
# Body-Dependent Self-Gravity Response

Nordtvedt 1968 and Eardley 1975 independently use the same narrow physical
inference. A selected self-gravitating body is compared with another body in
a common external gravitational setting. Internal binding contributes to
the selected body's inertial mass, a paper-local calculation assigns
distinguishable gravitational responses to the two bodies, and a second
paper-local calculation obtains a motion or radiation effect. A separate
interpretation attributes that effect to the response difference.

The proof-free shared model retains the seven selected physical objects and
all nine relation families used by this route. Paper adapters must certify
those exact semantics before either route applicability or theory/world
grounding can be used.

This component does not define gravitational self-energy, a scalar field,
metric coefficients, sensitivity, a point-particle action, an equation of
state, a compact star, a black hole, an anomalous acceleration, dipole
radiation, or pulsar timing. Those meanings and calculations remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uBody uExternalField uResponse uEffect uRegime uTheory uWorld uDerivation

/-- The two physical bodies compared by one self-gravity response argument. -/
structure SelfGravityBodyComparison (Body : Type uBody) where
  comparisonBody : Body
  selfGravitatingBody : Body

/-- The two calculated response descriptors whose difference drives the effect. -/
structure DistinguishedSelfGravityResponseActivity
    (Response : Type uResponse) where
  comparisonResponse : Response
  selfGravitatingResponse : Response

/-- A paper-local gravitational effect produced by body-dependent response. -/
structure BodyDependentGravitationalPhenomenon (Effect : Type uEffect) where
  effect : Effect

/-!
The source-sensitive activity retains the selected pair of response
descriptors together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of a
response calculation, observable effect, or interpretation.
-/
structure BodyDependentSelfGravityDerivationSourceActivity
    (Response : Type uResponse)
    (Derivation : Type uDerivation) where
  responseActivity : DistinguishedSelfGravityResponseActivity Response
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
Proof-free semantics selected from one self-gravity response argument. No
field stores a setup proof, calculation, interpretation, or conclusion.
-/
structure BodyDependentSelfGravityModel
    (Body : Type uBody)
    (ExternalField : Type uExternalField)
    (Response : Type uResponse)
    (Effect : Type uEffect)
    (Regime : Type uRegime) where
  comparisonBody : Body
  selectedBody : Body
  externalField : ExternalField
  comparisonResponse : Response
  selectedResponse : Response
  effect : Effect
  regime : Regime
  validity : ValidityContext (Body × Body × ExternalField) Regime
  comparisonBodyAdmissibleAt : Body → Regime → Prop
  selectedBodySelfGravitatingAt : Body → Regime → Prop
  bodiesShareExternalGravitationalSettingAt :
    Body → Body → ExternalField → Regime → Prop
  internalSelfGravityAffectsInertialMassAt :
    Body → ExternalField → Regime → Prop
  gravitationalResponseCalculatedAt :
    Response → Body → ExternalField → Regime → Prop
  responseDescriptorsDistinguishedAt :
    Response → Response → Regime → Prop
  bodyDependentGravitationalEffectCalculatedAt :
    Effect → Body → Body → ExternalField → Regime → Prop
  effectAttributedToResponseDifferenceAt :
    Response → Response → Effect →
      Body → Body → ExternalField → Regime → Prop

namespace BodyDependentSelfGravityModel

variable
  {Body : Type uBody}
  {ExternalField : Type uExternalField}
  {Response : Type uResponse}
  {Effect : Type uEffect}
  {Regime : Type uRegime}

/--
The complete inhabited body-dependent self-gravity route, stated directly at
one model. The comparison body and selected self-gravitating body, and their
two response descriptors, must be genuinely distinct; the setup relations,
both response calculations, the body-dependent effect, and its attribution
all hold at that same model.
-/
def NonvacuousBodyDependentSelfGravityResponseAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  model.validity.validAt
      (model.comparisonBody, model.selectedBody, model.externalField)
        model.regime ∧
    model.comparisonBody ≠ model.selectedBody ∧
      model.comparisonResponse ≠ model.selectedResponse ∧
        model.comparisonBodyAdmissibleAt
            model.comparisonBody model.regime ∧
          model.selectedBodySelfGravitatingAt
              model.selectedBody model.regime ∧
            model.bodiesShareExternalGravitationalSettingAt
                model.comparisonBody model.selectedBody model.externalField
                  model.regime ∧
              model.internalSelfGravityAffectsInertialMassAt
                  model.selectedBody model.externalField model.regime ∧
                model.gravitationalResponseCalculatedAt
                    model.comparisonResponse model.comparisonBody
                      model.externalField model.regime ∧
                  model.gravitationalResponseCalculatedAt
                      model.selectedResponse model.selectedBody
                        model.externalField model.regime ∧
                    model.responseDescriptorsDistinguishedAt
                        model.comparisonResponse model.selectedResponse
                          model.regime ∧
                      model.bodyDependentGravitationalEffectCalculatedAt
                          model.effect model.comparisonBody model.selectedBody
                            model.externalField model.regime ∧
                        model.effectAttributedToResponseDifferenceAt
                          model.comparisonResponse model.selectedResponse
                            model.effect model.comparisonBody
                              model.selectedBody model.externalField
                                model.regime

/-- The exact body comparison retained by this calculation model. -/
def selectedSelfGravityBodyComparison
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    SelfGravityBodyComparison Body where
  comparisonBody := model.comparisonBody
  selfGravitatingBody := model.selectedBody

/-- The exact pair of calculated response descriptors retained by the model. -/
def selectedDistinguishedSelfGravityResponseActivity
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    DistinguishedSelfGravityResponseActivity Response where
  comparisonResponse := model.comparisonResponse
  selfGravitatingResponse := model.selectedResponse

/-- The exact paper-local gravitational effect retained by the model. -/
def selectedBodyDependentGravitationalPhenomenon
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    BodyDependentGravitationalPhenomenon Effect where
  effect := model.effect

/-- The selected response activity together with one paper-local derivation. -/
def selectedBodyDependentSelfGravityDerivationSourceActivity
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BodyDependentSelfGravityDerivationSourceActivity
      Response Derivation where
  responseActivity := model.selectedDistinguishedSelfGravityResponseActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-!
The mechanistic projection retains only the roles repeated by both original
papers. The compared bodies form the component, their calculated response
difference is the activity, and the common external field is the organization.
The paper-local effect remains the phenomenon: anomalous acceleration in
Nordtvedt and dipole orbital decay in Eardley are not identified.
-/
def toMechanisticExplanationContext
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    MechanisticExplanationContext
      (SelfGravityBodyComparison Body)
      (DistinguishedSelfGravityResponseActivity Response)
      ExternalField (BodyDependentGravitationalPhenomenon Effect) Regime where
  componentIn := fun component organization regime =>
    component = model.selectedSelfGravityBodyComparison ∧
      organization = model.externalField ∧
        regime = model.regime ∧
          component.comparisonBody ≠ component.selfGravitatingBody ∧
            model.comparisonBodyAdmissibleAt
                component.comparisonBody regime ∧
              model.selectedBodySelfGravitatingAt
                component.selfGravitatingBody regime
  activityOf := fun activity component regime =>
    activity = model.selectedDistinguishedSelfGravityResponseActivity ∧
      component = model.selectedSelfGravityBodyComparison ∧
        regime = model.regime ∧
          activity.comparisonResponse ≠ activity.selfGravitatingResponse ∧
            model.internalSelfGravityAffectsInertialMassAt
                component.selfGravitatingBody model.externalField regime ∧
              model.gravitationalResponseCalculatedAt
                  activity.comparisonResponse component.comparisonBody
                    model.externalField regime ∧
                model.gravitationalResponseCalculatedAt
                    activity.selfGravitatingResponse
                      component.selfGravitatingBody model.externalField regime ∧
                  model.responseDescriptorsDistinguishedAt
                    activity.comparisonResponse
                      activity.selfGravitatingResponse regime
  organizedAs := fun organization regime =>
    organization = model.externalField ∧
      regime = model.regime ∧
        model.validity.validAt
            (model.comparisonBody, model.selectedBody, organization) regime ∧
          model.bodiesShareExternalGravitationalSettingAt
            model.comparisonBody model.selectedBody organization regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.externalField ∧
      phenomenon = model.selectedBodyDependentGravitationalPhenomenon ∧
        regime = model.regime ∧
          model.effectAttributedToResponseDifferenceAt
            model.comparisonResponse model.selectedResponse phenomenon.effect
              model.comparisonBody model.selectedBody organization regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedBodyDependentGravitationalPhenomenon ∧
      regime = model.regime ∧
        model.bodyDependentGravitationalEffectCalculatedAt
          phenomenon.effect model.comparisonBody model.selectedBody
            model.externalField regime

/-!
Source-sensitive mechanistic semantics. The body comparison, external field,
effect, and selected response descriptors agree with the ordinary projection.
Activity realization additionally requires an independently realized
paper-local derivation, so a common response output does not identify
Nordtvedt's stationary bound-system calculation with Eardley's compact-body
sensitivity and dipole-radiation calculation.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (SelfGravityBodyComparison Body)
      (BodyDependentSelfGravityDerivationSourceActivity Response Derivation)
      ExternalField (BodyDependentGravitationalPhenomenon Effect) Regime where
  componentIn := fun component organization regime =>
    component = model.selectedSelfGravityBodyComparison ∧
      organization = model.externalField ∧
        regime = model.regime ∧
          component.comparisonBody ≠ component.selfGravitatingBody ∧
            model.comparisonBodyAdmissibleAt
                component.comparisonBody regime ∧
              model.selectedBodySelfGravitatingAt
                component.selfGravitatingBody regime
  activityOf := fun activity component regime =>
    activity =
        model.selectedBodyDependentSelfGravityDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      component = model.selectedSelfGravityBodyComparison ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            activity.responseActivity.comparisonResponse ≠
                activity.responseActivity.selfGravitatingResponse ∧
              model.internalSelfGravityAffectsInertialMassAt
                  component.selfGravitatingBody model.externalField regime ∧
                model.gravitationalResponseCalculatedAt
                    activity.responseActivity.comparisonResponse
                      component.comparisonBody model.externalField regime ∧
                  model.gravitationalResponseCalculatedAt
                      activity.responseActivity.selfGravitatingResponse
                        component.selfGravitatingBody model.externalField
                          regime ∧
                    model.responseDescriptorsDistinguishedAt
                      activity.responseActivity.comparisonResponse
                        activity.responseActivity.selfGravitatingResponse
                          regime
  organizedAs := fun organization regime =>
    organization = model.externalField ∧
      regime = model.regime ∧
        model.validity.validAt
            (model.comparisonBody, model.selectedBody, organization) regime ∧
          model.bodiesShareExternalGravitationalSettingAt
            model.comparisonBody model.selectedBody organization regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.externalField ∧
      phenomenon = model.selectedBodyDependentGravitationalPhenomenon ∧
        regime = model.regime ∧
          model.effectAttributedToResponseDifferenceAt
            model.comparisonResponse model.selectedResponse phenomenon.effect
              model.comparisonBody model.selectedBody organization regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedBodyDependentGravitationalPhenomenon ∧
      regime = model.regime ∧
        model.bodyDependentGravitationalEffectCalculatedAt
          phenomenon.effect model.comparisonBody model.selectedBody
            model.externalField regime

/-- The complete response route mechanistically explains its paper-local effect. -/
def DirectMechanisticBodyDependentSelfGravityExplanationAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedBodyDependentGravitationalPhenomenon model.regime

/-- A source-sensitive explanation of the selected self-gravity phenomenon. -/
def DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedBodyDependentGravitationalPhenomenon model.regime

theorem nonvacuous_response_realizes_mechanistic_explanation
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    (result : model.NonvacuousBodyDependentSelfGravityResponseAt) :
    model.DirectMechanisticBodyDependentSelfGravityExplanationAt := by
  rcases result with
    ⟨valid, bodyDistinct, responseDistinct, comparisonAdmissible,
      selectedSelfGravitating, sharedSetting, internalMassResponse,
      comparisonCalculated, selectedCalculated, responsesDistinguished,
      effectCalculated, attributed⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedSelfGravityBodyComparison,
        model.selectedDistinguishedSelfGravityResponseActivity,
        model.externalField, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, bodyDistinct, comparisonAdmissible,
          selectedSelfGravitating⟩
    · exact
        ⟨rfl, rfl, rfl, responseDistinct, internalMassResponse,
          comparisonCalculated, selectedCalculated, responsesDistinguished⟩
    · exact ⟨rfl, rfl, valid, sharedSetting⟩
    · exact ⟨rfl, rfl, rfl, attributed⟩
  · exact ⟨rfl, rfl, effectCalculated⟩

/-!
A realized paper-local derivation and inhabited shared response output realize
the source-sensitive mechanism without consuming an ordinary mechanistic
explanation or an established framework result.
-/
theorem
    source_derivation_and_nonvacuous_response_realize_source_mechanistic_explanation
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousBodyDependentSelfGravityResponseAt) :
    model.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨valid, bodyDistinct, responseDistinct, comparisonAdmissible,
      selectedSelfGravitating, sharedSetting, internalMassResponse,
      comparisonCalculated, selectedCalculated, responsesDistinguished,
      effectCalculated, attributed⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedSelfGravityBodyComparison,
        model.selectedBodyDependentSelfGravityDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.externalField, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, bodyDistinct, comparisonAdmissible,
          selectedSelfGravitating⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, responseDistinct,
          internalMassResponse, comparisonCalculated, selectedCalculated,
          responsesDistinguished⟩
    · exact ⟨rfl, rfl, valid, sharedSetting⟩
    · exact ⟨rfl, rfl, rfl, attributed⟩
  · exact ⟨rfl, rfl, effectCalculated⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_mechanistic_body_dependent_self_gravity_explanation_exposes_derivation
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
body-dependent self-gravity mechanism. The compared bodies, distinguished
responses, external-field organization, effect production, and prediction are
unchanged; only the independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_body_dependent_self_gravity_explanation_entails_ordinary_explanation
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticBodyDependentSelfGravityExplanationAt := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, componentEq, regimeEq, _sourceRealized, responseDistinct,
      internalMassResponse, comparisonCalculated, selectedCalculated,
      responsesDistinguished⟩
  exact
    ⟨⟨component, model.selectedDistinguishedSelfGravityResponseActivity,
      organization, componentIn,
      ⟨rfl, componentEq, regimeEq, responseDistinct, internalMassResponse,
        comparisonCalculated, selectedCalculated, responsesDistinguished⟩,
      organizedAs, produces⟩, prediction⟩

end BodyDependentSelfGravityModel

structure BodyDependentSelfGravityTheory
    (Theory : Type uTheory)
    (Body : Type uBody)
    (ExternalField : Type uExternalField)
    (Response : Type uResponse)
    (Effect : Type uEffect)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    BodyDependentSelfGravityModel
      Body ExternalField Response Effect Regime

structure BodyDependentSelfGravityWorld
    (World : Type uWorld)
    (Body : Type uBody)
    (ExternalField : Type uExternalField)
    (Response : Type uResponse)
    (Effect : Type uEffect)
    (Regime : Type uRegime) where
  world : World
  model :
    BodyDependentSelfGravityModel
      Body ExternalField Response Effect Regime

inductive BodyDependentSelfGravityClaim where
  | selectedBodyDependentSelfGravitySemantics
  | selectedCommonFieldSetup
  | internalSelfGravityAffectsInertialMass
  | responseCalculation
  | comparisonResponseCalculated
  | selectedResponseCalculated
  | responsesDistinguished
  | effectCalculation
  | bodyDependentEffectCalculated
  | responseDifferenceInterpretation
  | routeApplicable
  | establishedBodyDependentResponse
deriving DecidableEq, Repr

structure BodyDependentSelfGravityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Body : Type uBody)
    (ExternalField : Type uExternalField)
    (Response : Type uResponse)
    (Effect : Type uEffect)
    (Regime : Type uRegime) where
  theoryUsesSelfGravityModel :
    Theory →
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime → Prop
  selfGravityModelRepresentsWorld :
    BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime →
      World → Prop
  theoryClaim :
    Theory →
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime →
      BodyDependentSelfGravityClaim → Prop
  physicalClaim :
    World →
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime →
      BodyDependentSelfGravityClaim → Prop

/--
Shared relational semantics for the repeated self-gravity-to-body-response
inference. The exact response descriptor and observable effect are supplied
by paper-local adapters.
-/
structure BodyDependentSelfGravityContext
    (Body : Type uBody)
    (ExternalField : Type uExternalField)
    (Response : Type uResponse)
    (Effect : Type uEffect)
    (Regime : Type uRegime) where
  selectedComparisonBody : Body
  selectedBody : Body
  selectedExternalField : ExternalField
  selectedComparisonResponse : Response
  selectedResponse : Response
  selectedEffect : Effect
  selectedRegime : Regime
  validity : ValidityContext (Body × Body × ExternalField) Regime
  comparisonBodyAdmissibleAt : Body → Regime → Prop
  selectedBodySelfGravitatingAt : Body → Regime → Prop
  bodiesShareExternalGravitationalSettingAt :
    Body → Body → ExternalField → Regime → Prop
  internalSelfGravityAffectsInertialMassAt :
    Body → ExternalField → Regime → Prop
  gravitationalResponseCalculatedAt :
    Response → Body → ExternalField → Regime → Prop
  responseDescriptorsDistinguishedAt :
    Response → Response → Regime → Prop
  bodyDependentGravitationalEffectCalculatedAt :
    Effect → Body → Body → ExternalField → Regime → Prop
  effectAttributedToResponseDifferenceAt :
    Response → Response → Effect →
      Body → Body → ExternalField → Regime → Prop

namespace BodyDependentSelfGravityContext

variable
  {Body : Type uBody}
  {ExternalField : Type uExternalField}
  {Response : Type uResponse}
  {Effect : Type uEffect}
  {Regime : Type uRegime}
  (context :
    BodyDependentSelfGravityContext
      Body ExternalField Response Effect Regime)

/-- The exact proof-free calculation model selected by this context. -/
def calculationModelAt
    (comparisonBody selectedBody : Body)
    (externalField : ExternalField)
    (comparisonResponse selectedResponse : Response)
    (effect : Effect)
    (regime : Regime) :
    BodyDependentSelfGravityModel
      Body ExternalField Response Effect Regime where
  comparisonBody := comparisonBody
  selectedBody := selectedBody
  externalField := externalField
  comparisonResponse := comparisonResponse
  selectedResponse := selectedResponse
  effect := effect
  regime := regime
  validity := context.validity
  comparisonBodyAdmissibleAt := context.comparisonBodyAdmissibleAt
  selectedBodySelfGravitatingAt := context.selectedBodySelfGravitatingAt
  bodiesShareExternalGravitationalSettingAt :=
    context.bodiesShareExternalGravitationalSettingAt
  internalSelfGravityAffectsInertialMassAt :=
    context.internalSelfGravityAffectsInertialMassAt
  gravitationalResponseCalculatedAt :=
    context.gravitationalResponseCalculatedAt
  responseDescriptorsDistinguishedAt :=
    context.responseDescriptorsDistinguishedAt
  bodyDependentGravitationalEffectCalculatedAt :=
    context.bodyDependentGravitationalEffectCalculatedAt
  effectAttributedToResponseDifferenceAt :=
    context.effectAttributedToResponseDifferenceAt

/-- Compatibility name for the context-selected calculation model. -/
def modelAt
    (comparisonBody selectedBody : Body)
    (externalField : ExternalField)
    (comparisonResponse selectedResponse : Response)
    (effect : Effect)
    (regime : Regime) :
    BodyDependentSelfGravityModel
      Body ExternalField Response Effect Regime :=
  context.calculationModelAt comparisonBody selectedBody externalField
    comparisonResponse selectedResponse effect regime

/-- The unique model fixed by the context's seven selected physical objects. -/
def selectedModel :
    BodyDependentSelfGravityModel
      Body ExternalField Response Effect Regime :=
  context.calculationModelAt context.selectedComparisonBody
    context.selectedBody context.selectedExternalField
      context.selectedComparisonResponse context.selectedResponse
        context.selectedEffect context.selectedRegime

/--
The selected model retains all seven physical indices and all nine semantic
families exactly. This certificate supplies no setup, calculation, route, or
physical conclusion.
-/
def SelectedBodyDependentSelfGravitySemanticsAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  model = context.selectedModel

def CommonFieldSetupAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.SelectedBodyDependentSelfGravitySemanticsAt model ∧
    model.validity.validAt
        (model.comparisonBody, model.selectedBody, model.externalField)
          model.regime ∧
      model.comparisonBodyAdmissibleAt
          model.comparisonBody model.regime ∧
        model.selectedBodySelfGravitatingAt
            model.selectedBody model.regime ∧
          model.bodiesShareExternalGravitationalSettingAt
              model.comparisonBody model.selectedBody model.externalField
                model.regime ∧
            model.internalSelfGravityAffectsInertialMassAt
              model.selectedBody model.externalField model.regime

/--
Exact selected common-field setup with a genuine comparison between two
different bodies. Response noncollapse remains an output of the subsequent
paper-local response calculation.
-/
def SelectedCommonFieldSetupAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.CommonFieldSetupAt model ∧
    model.comparisonBody ≠ model.selectedBody

def ResponseCalculationAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.CommonFieldSetupAt model →
    model.gravitationalResponseCalculatedAt
        model.comparisonResponse model.comparisonBody
          model.externalField model.regime ∧
      model.gravitationalResponseCalculatedAt
          model.selectedResponse model.selectedBody
            model.externalField model.regime ∧
        model.responseDescriptorsDistinguishedAt
          model.comparisonResponse model.selectedResponse model.regime

def EffectCalculationAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.CommonFieldSetupAt model →
    model.gravitationalResponseCalculatedAt
        model.comparisonResponse model.comparisonBody
          model.externalField model.regime →
      model.gravitationalResponseCalculatedAt
          model.selectedResponse model.selectedBody
            model.externalField model.regime →
        model.responseDescriptorsDistinguishedAt
            model.comparisonResponse model.selectedResponse model.regime →
          model.bodyDependentGravitationalEffectCalculatedAt
            model.effect model.comparisonBody model.selectedBody
              model.externalField model.regime

def ResponseDifferenceInterpretationAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.CommonFieldSetupAt model →
    model.gravitationalResponseCalculatedAt
        model.comparisonResponse model.comparisonBody
          model.externalField model.regime →
      model.gravitationalResponseCalculatedAt
          model.selectedResponse model.selectedBody
            model.externalField model.regime →
        model.responseDescriptorsDistinguishedAt
            model.comparisonResponse model.selectedResponse model.regime →
          model.bodyDependentGravitationalEffectCalculatedAt
              model.effect model.comparisonBody model.selectedBody
                model.externalField model.regime →
            model.effectAttributedToResponseDifferenceAt
              model.comparisonResponse model.selectedResponse model.effect
                model.comparisonBody model.selectedBody model.externalField
                  model.regime

def BodyDependentSelfGravityRouteApplicableAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.CommonFieldSetupAt model ∧
    context.ResponseCalculationAt model ∧
      context.EffectCalculationAt model ∧
        context.ResponseDifferenceInterpretationAt model

def EstablishedBodyDependentSelfGravityResponseAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.SelectedBodyDependentSelfGravitySemanticsAt model ∧
    model.NonvacuousBodyDependentSelfGravityResponseAt

def claimHoldsAt
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    BodyDependentSelfGravityClaim → Prop
  | .selectedBodyDependentSelfGravitySemantics =>
      context.SelectedBodyDependentSelfGravitySemanticsAt model
  | .selectedCommonFieldSetup =>
      context.CommonFieldSetupAt model
  | .internalSelfGravityAffectsInertialMass =>
      model.internalSelfGravityAffectsInertialMassAt
        model.selectedBody model.externalField model.regime
  | .responseCalculation =>
      context.ResponseCalculationAt model
  | .comparisonResponseCalculated =>
      model.gravitationalResponseCalculatedAt
        model.comparisonResponse model.comparisonBody
          model.externalField model.regime
  | .selectedResponseCalculated =>
      model.gravitationalResponseCalculatedAt
        model.selectedResponse model.selectedBody
          model.externalField model.regime
  | .responsesDistinguished =>
      model.responseDescriptorsDistinguishedAt
        model.comparisonResponse model.selectedResponse model.regime
  | .effectCalculation =>
      context.EffectCalculationAt model
  | .bodyDependentEffectCalculated =>
      model.bodyDependentGravitationalEffectCalculatedAt
        model.effect model.comparisonBody model.selectedBody
          model.externalField model.regime
  | .responseDifferenceInterpretation =>
      context.ResponseDifferenceInterpretationAt model
  | .routeApplicable =>
      context.BodyDependentSelfGravityRouteApplicableAt model
  | .establishedBodyDependentResponse =>
      context.EstablishedBodyDependentSelfGravityResponseAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    BodyDependentSelfGravityTheory
      Theory Body ExternalField Response Effect Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) :
    BodyDependentSelfGravityWorld
      World Body ExternalField Response Effect Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime) :
    TheoryModelContext
      (BodyDependentSelfGravityWorld
        World Body ExternalField Response Effect Regime)
      (BodyDependentSelfGravityTheory
        Theory Body ExternalField Response Effect Regime)
      (BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime)
      BodyDependentSelfGravityClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedCommonFieldSetupAt model ∧
        interpretation.theoryUsesSelfGravityModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedCommonFieldSetupAt model ∧
        interpretation.selfGravityModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedBodyDependentSelfGravitySemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesSelfGravityModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.selfGravityModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime)
    (theory : Theory)
    (world : World)
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (theoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (worldAt world model) ()

/--
Ground the exact selected model using an inhabited common-field comparison,
theory use, world representation, and conditional claim transfer. No response
calculation, effect calculation, interpretation bridge, route, or result is
assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime)
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (selectedSetup : context.SelectedCommonFieldSetupAt model)
    (theoryUse :
      interpretation.theoryUsesSelfGravityModel theory model)
    (worldRepresentation :
      interpretation.selfGravityModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_common_field_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime}
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedCommonFieldSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedBodyDependentSelfGravityResponseAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime)
    (theory : Theory)
    (world : World)
    (model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime) : Prop :=
  context.EstablishedBodyDependentSelfGravityResponseAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem applicable_route_establishes_body_dependent_self_gravity_response
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (applicable :
      context.BodyDependentSelfGravityRouteApplicableAt model)
    (distinctBodyWitness :
      model.comparisonBody ≠ model.selectedBody)
    (distinctResponseWitness :
      model.comparisonResponse ≠ model.selectedResponse) :
    context.EstablishedBodyDependentSelfGravityResponseAt model := by
  rcases applicable with
    ⟨setup, responseCalculation, effectCalculation, interpretation⟩
  rcases responseCalculation setup with
    ⟨comparisonCalculated, selectedCalculated, distinguished⟩
  have effectCalculated :=
    effectCalculation setup comparisonCalculated
      selectedCalculated distinguished
  have attributed :=
    interpretation setup comparisonCalculated selectedCalculated
      distinguished effectCalculated
  exact
    ⟨setup.1, setup.2.1, distinctBodyWitness, distinctResponseWitness,
      setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2, comparisonCalculated, selectedCalculated,
      distinguished, effectCalculated, attributed⟩

/-- Execute an applicable route directly into its inhabited physical output. -/
theorem applicable_route_exhibits_nonvacuous_body_dependent_self_gravity_response
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (applicable : context.BodyDependentSelfGravityRouteApplicableAt model)
    (distinctBodyWitness : model.comparisonBody ≠ model.selectedBody)
    (distinctResponseWitness :
      model.comparisonResponse ≠ model.selectedResponse) :
    model.NonvacuousBodyDependentSelfGravityResponseAt := by
  rcases applicable with
    ⟨setup, responseCalculation, effectCalculation, interpretation⟩
  rcases responseCalculation setup with
    ⟨comparisonCalculated, selectedCalculated, distinguished⟩
  have effectCalculated :=
    effectCalculation setup comparisonCalculated
      selectedCalculated distinguished
  have attributed :=
    interpretation setup comparisonCalculated selectedCalculated
      distinguished effectCalculated
  exact
    ⟨setup.2.1, distinctBodyWitness, distinctResponseWitness,
      setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2, comparisonCalculated, selectedCalculated,
      distinguished, effectCalculated, attributed⟩

/-!
A realized source derivation and the complete applicable route yield the
source-sensitive mechanism directly. The theorem requires explicit body and
response noncollapse witnesses and does not consume an established response
or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_body_dependent_self_gravity_explanation
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.BodyDependentSelfGravityRouteApplicableAt model)
    (distinctBodyWitness : model.comparisonBody ≠ model.selectedBody)
    (distinctResponseWitness :
      model.comparisonResponse ≠ model.selectedResponse) :
    model.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
      sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_nonvacuous_response_realize_source_mechanistic_explanation
      sourceDerivation derivationObtains sourceRealized
        (context
          |>.applicable_route_exhibits_nonvacuous_body_dependent_self_gravity_response
            route distinctBodyWitness distinctResponseWitness)

theorem established_body_dependent_response_iff_selected_and_nonvacuous
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime} :
    context.EstablishedBodyDependentSelfGravityResponseAt model ↔
      context.SelectedBodyDependentSelfGravitySemanticsAt model ∧
        model.NonvacuousBodyDependentSelfGravityResponseAt :=
  Iff.rfl

/--
An established shared result directly exhibits one inhabited self-gravity
response route. Body and response noncollapse are retained outputs rather
than inferred from relation names such as `distinguished` or `common field`.
-/
theorem established_response_exhibits_nonvacuous_body_dependent_response
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    model.NonvacuousBodyDependentSelfGravityResponseAt :=
  established.2

/--
Every established shared response realizes the mechanistic explanation of
its selected paper-local gravitational effect.
-/
theorem established_response_realizes_mechanistic_explanation
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    model.DirectMechanisticBodyDependentSelfGravityExplanationAt :=
  model.nonvacuous_response_realizes_mechanistic_explanation established.2

theorem established_response_exposes_selected_semantics
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    context.SelectedBodyDependentSelfGravitySemanticsAt model :=
  established.1

theorem established_response_exposes_complete_route
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    context.BodyDependentSelfGravityRouteApplicableAt model := by
  rcases established with
    ⟨selected, validity, _bodyDistinct, _responseDistinct,
      comparisonAdmissible, selectedSelfGravitating, sharedSetting,
      internalMassResponse, comparisonCalculated, selectedCalculated,
      responsesDistinguished, effectCalculated, attributed⟩
  let setup : context.CommonFieldSetupAt model :=
    ⟨selected, validity, comparisonAdmissible, selectedSelfGravitating,
      sharedSetting, internalMassResponse⟩
  exact
    ⟨setup,
      (fun _setup =>
        ⟨comparisonCalculated, selectedCalculated, responsesDistinguished⟩),
      (fun _setup _comparison _selected _distinguished => effectCalculated),
      (fun _setup _comparison _selected _distinguished _effect =>
        attributed)⟩

theorem established_response_exposes_complete_setup
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    context.CommonFieldSetupAt model :=
  (context.established_response_exposes_complete_route established).1

theorem established_response_exposes_distinguished_responses
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    model.gravitationalResponseCalculatedAt
        model.comparisonResponse model.comparisonBody
          model.externalField model.regime ∧
      model.gravitationalResponseCalculatedAt
          model.selectedResponse model.selectedBody
            model.externalField model.regime ∧
        model.responseDescriptorsDistinguishedAt
          model.comparisonResponse model.selectedResponse model.regime := by
  rcases established with
    ⟨_selected, _validity, _bodyDistinct, _responseDistinct,
      _comparisonAdmissible, _selectedSelfGravitating, _sharedSetting,
      _internalMassResponse, comparisonCalculated, selectedCalculated,
      responsesDistinguished, _effectCalculated, _attributed⟩
  exact ⟨comparisonCalculated, selectedCalculated, responsesDistinguished⟩

theorem established_response_exposes_effect_and_interpretation
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    model.bodyDependentGravitationalEffectCalculatedAt
        model.effect model.comparisonBody model.selectedBody
          model.externalField model.regime ∧
      model.effectAttributedToResponseDifferenceAt
        model.comparisonResponse model.selectedResponse model.effect
          model.comparisonBody model.selectedBody model.externalField
            model.regime := by
  rcases established with
    ⟨_selected, _validity, _bodyDistinct, _responseDistinct,
      _comparisonAdmissible, _selectedSelfGravitating, _sharedSetting,
      _internalMassResponse, _comparisonCalculated, _selectedCalculated,
      _responsesDistinguished, effectCalculated, attributed⟩
  exact ⟨effectCalculated, attributed⟩

theorem established_response_realizes_every_shared_claim
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have route :=
    context.established_response_exposes_complete_route established
  have responses :=
    context.established_response_exposes_distinguished_responses established
  have effectAndInterpretation :=
    context.established_response_exposes_effect_and_interpretation established
  intro claim
  cases claim with
  | selectedBodyDependentSelfGravitySemantics =>
      exact established.1
  | selectedCommonFieldSetup => exact route.1
  | internalSelfGravityAffectsInertialMass =>
      exact route.1.2.2.2.2.2
  | responseCalculation => exact route.2.1
  | comparisonResponseCalculated => exact responses.1
  | selectedResponseCalculated => exact responses.2.1
  | responsesDistinguished => exact responses.2.2
  | effectCalculation => exact route.2.2.1
  | bodyDependentEffectCalculated => exact effectAndInterpretation.1
  | responseDifferenceInterpretation => exact route.2.2.2
  | routeApplicable => exact route
  | establishedBodyDependentResponse => exact established

theorem established_response_and_grounding_establish_grounded_response
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime}
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (established :
      context.EstablishedBodyDependentSelfGravityResponseAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedBodyDependentSelfGravityResponseAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_response_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime}
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (grounded :
      context.TheoryModelGroundedBodyDependentSelfGravityResponseAt
        interpretation theory world model) :
    context.BodyDependentSelfGravityRouteApplicableAt model :=
  context.established_response_exposes_complete_route grounded.1

theorem grounded_response_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime}
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (grounded :
      context.TheoryModelGroundedBodyDependentSelfGravityResponseAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_response_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BodyDependentSelfGravityInterpretation
        Theory World Body ExternalField Response Effect Regime}
    {theory : Theory}
    {world : World}
    {model :
      BodyDependentSelfGravityModel
        Body ExternalField Response Effect Regime}
    (grounded :
      context.TheoryModelGroundedBodyDependentSelfGravityResponseAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_response_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelClaim grounded.2.2⟩

namespace Countermodels

inductive TestBody where
  | comparison
  | selected
  | other
deriving DecidableEq

inductive TestExternalField where
  | common
  | other
deriving DecidableEq

inductive TestResponse where
  | baseline
  | selfGravitating
  | other
deriving DecidableEq

inductive TestEffect where
  | differentialMotion
  | other
deriving DecidableEq

inductive TestRegime where
  | controlled
  | other
deriving DecidableEq

def setupWithoutResponse :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => True }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => False
  responseDescriptorsDistinguishedAt := fun _ _ _ => False
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => False
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => False

def setupWithoutResponseModel :=
  setupWithoutResponse.selectedModel

theorem common_field_setup_does_not_supply_response_calculation :
    setupWithoutResponse.CommonFieldSetupAt setupWithoutResponseModel ∧
      ¬setupWithoutResponse.ResponseCalculationAt
        setupWithoutResponseModel := by
  have setup :
      setupWithoutResponse.CommonFieldSetupAt setupWithoutResponseModel :=
    ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  refine ⟨setup, ?_⟩
  intro calculation
  exact calculation setup |>.1

def responsesWithoutDistinction :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => True }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => True
  responseDescriptorsDistinguishedAt := fun _ _ _ => False
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => False
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => False

def responsesWithoutDistinctionModel :=
  responsesWithoutDistinction.selectedModel

theorem calculated_responses_need_not_be_distinguished :
    responsesWithoutDistinctionModel.gravitationalResponseCalculatedAt
        .baseline .comparison .common .controlled ∧
      responsesWithoutDistinctionModel.gravitationalResponseCalculatedAt
          .selfGravitating .selected .common .controlled ∧
        ¬responsesWithoutDistinctionModel.responseDescriptorsDistinguishedAt
          .baseline .selfGravitating .controlled :=
  ⟨trivial, trivial, id⟩

def distinguishedWithoutEffect :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => True }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => True
  responseDescriptorsDistinguishedAt := fun _ _ _ => True
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => False
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => False

def distinguishedWithoutEffectModel :=
  distinguishedWithoutEffect.selectedModel

theorem distinguished_responses_do_not_supply_observable_effect :
    distinguishedWithoutEffectModel.responseDescriptorsDistinguishedAt
        .baseline .selfGravitating .controlled ∧
      ¬(distinguishedWithoutEffectModel
        |>.bodyDependentGravitationalEffectCalculatedAt
          .differentialMotion .comparison .selected .common .controlled) :=
  ⟨trivial, id⟩

def effectWithoutInterpretation :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => True }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => True
  responseDescriptorsDistinguishedAt := fun _ _ _ => True
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => True
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => False

def effectWithoutInterpretationModel :=
  effectWithoutInterpretation.selectedModel

theorem calculated_effect_does_not_supply_self_gravity_interpretation :
    (effectWithoutInterpretationModel
      |>.bodyDependentGravitationalEffectCalculatedAt
        .differentialMotion .comparison .selected .common .controlled) ∧
      ¬(effectWithoutInterpretationModel
        |>.effectAttributedToResponseDifferenceAt
          .baseline .selfGravitating .differentialMotion
            .comparison .selected .common .controlled) :=
  ⟨trivial, id⟩

def completedResponse :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => True }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => True
  responseDescriptorsDistinguishedAt := fun _ _ _ => True
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => True
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => True

def completedResponseModel :=
  completedResponse.selectedModel

def completedResponseIsEstablished :
    completedResponse.EstablishedBodyDependentSelfGravityResponseAt
      completedResponseModel := by
  have setup :
      completedResponse.CommonFieldSetupAt completedResponseModel :=
    ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  have response :
      completedResponse.ResponseCalculationAt completedResponseModel := by
    intro _setup
    exact ⟨trivial, trivial, trivial⟩
  have effect :
      completedResponse.EffectCalculationAt completedResponseModel := by
    intro _setup _comparison _selected _distinguished
    trivial
  have interpretation :
      completedResponse.ResponseDifferenceInterpretationAt
        completedResponseModel := by
    intro _setup _comparison _selected _distinguished _effect
    trivial
  exact
    completedResponse
      |>.applicable_route_establishes_body_dependent_self_gravity_response
        ⟨setup, response, effect, interpretation⟩ (by decide) (by decide)

/-!
The complete common route and its ordinary mechanism do not determine whether
Nordtvedt's metric-expansion/bound-system derivation, Eardley's
field-dependent-mass/sensitivity derivation, or another paper-local source
route obtained.
-/
theorem
    completed_response_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    completedResponse.EstablishedBodyDependentSelfGravityResponseAt
        completedResponseModel ∧
      completedResponse.BodyDependentSelfGravityRouteApplicableAt
          completedResponseModel ∧
        completedResponseModel.DirectMechanisticBodyDependentSelfGravityExplanationAt ∧
          ¬completedResponseModel.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
            () (fun _ : Unit => False) := by
  have route :=
    completedResponse.established_response_exposes_complete_route
      completedResponseIsEstablished
  have ordinary :=
    completedResponse.established_response_realizes_mechanistic_explanation
      completedResponseIsEstablished
  refine ⟨completedResponseIsEstablished, route, ordinary, ?_⟩
  intro sourced
  exact
    completedResponseModel
      |>.source_mechanistic_body_dependent_self_gravity_explanation_exposes_derivation
        sourced

/--
The effect and its response-difference attribution can be declared while the
two selected response descriptors collapse and the distinguishing relation is
absent. Output labels therefore do not manufacture response activity.
-/
def effectOutputsWithoutResponseDistinction :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime :=
  { completedResponse with
      selectedResponse := .baseline
      responseDescriptorsDistinguishedAt := fun _ _ _ => False }

def effectOutputsWithoutResponseDistinctionModel :=
  effectOutputsWithoutResponseDistinction.selectedModel

theorem effect_outputs_without_response_distinction_do_not_realize_mechanistic_explanation :
    let model := effectOutputsWithoutResponseDistinctionModel
    let phenomenon := model.selectedBodyDependentGravitationalPhenomenon
    (model.toMechanisticExplanationContext
        |>.organizationProduces .common phenomenon .controlled) ∧
      (model.toMechanisticExplanationContext
        |>.predictsPhenomenon phenomenon .controlled) ∧
        ¬model.DirectMechanisticBodyDependentSelfGravityExplanationAt := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, trivial⟩
  · intro explanation
    obtain
      ⟨⟨_component, _activity, _organization, _componentIn, activityOf,
          _organizedAs, _produces⟩, _prediction⟩ := explanation
    exact activityOf.2.2.2.2.2.2.2

def absentGroundingInterpretation :
    BodyDependentSelfGravityInterpretation
      Unit Unit TestBody TestExternalField TestResponse TestEffect
        TestRegime where
  theoryUsesSelfGravityModel := fun _ _ => False
  selfGravityModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_response_route_does_not_supply_theory_model_grounding :
    completedResponse.EstablishedBodyDependentSelfGravityResponseAt
        completedResponseModel ∧
      ¬completedResponse.TheoryModelGroundingAt
        absentGroundingInterpretation () () completedResponseModel := by
  refine ⟨completedResponseIsEstablished, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def ungroundedResponse :
    BodyDependentSelfGravityContext
      TestBody TestExternalField TestResponse TestEffect TestRegime where
  selectedComparisonBody := .comparison
  selectedBody := .selected
  selectedExternalField := .common
  selectedComparisonResponse := .baseline
  selectedResponse := .selfGravitating
  selectedEffect := .differentialMotion
  selectedRegime := .controlled
  validity := { validAt := fun _ _ => False }
  comparisonBodyAdmissibleAt := fun _ _ => True
  selectedBodySelfGravitatingAt := fun _ _ => True
  bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => True
  internalSelfGravityAffectsInertialMassAt := fun _ _ _ => True
  gravitationalResponseCalculatedAt := fun _ _ _ _ => False
  responseDescriptorsDistinguishedAt := fun _ _ _ => False
  bodyDependentGravitationalEffectCalculatedAt := fun _ _ _ _ _ => False
  effectAttributedToResponseDifferenceAt := fun _ _ _ _ _ _ _ => False

def ungroundedResponseModel :=
  ungroundedResponse.selectedModel

/--
All three implication-valued route components can hold under a false common
field setup, but they do not exhibit a direct inhabited self-gravity response
model.
-/
theorem implication_valued_routes_without_common_field_setup_do_not_exhibit_nonvacuous_response :
    ungroundedResponse.ResponseCalculationAt ungroundedResponseModel ∧
      ungroundedResponse.EffectCalculationAt ungroundedResponseModel ∧
      ungroundedResponse.ResponseDifferenceInterpretationAt
        ungroundedResponseModel ∧
      ¬ungroundedResponseModel.NonvacuousBodyDependentSelfGravityResponseAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro nonvacuous
    exact nonvacuous.1

def declaredClaimsInterpretation :
    BodyDependentSelfGravityInterpretation
      Unit Unit TestBody TestExternalField TestResponse TestEffect
        TestRegime where
  theoryUsesSelfGravityModel := fun _ _ => True
  selfGravityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- A false common-field premise cannot furnish exact-model grounding. -/
theorem absent_common_field_setup_cannot_supply_theory_model_grounding :
    ¬ungroundedResponse.TheoryModelGroundingAt
      declaredClaimsInterpretation () () ungroundedResponseModel := by
  intro grounding
  exact
    (ungroundedResponse
      |>.theory_model_grounding_exposes_selected_common_field_setup
        grounding).1.2.1

def selectedGroundingWithoutResponseRoute :
    setupWithoutResponse.TheoryModelGroundingAt
      declaredClaimsInterpretation () () setupWithoutResponseModel := by
  apply
    setupWithoutResponse.theory_model_inputs_establish_grounding
      declaredClaimsInterpretation
  · exact
      ⟨common_field_setup_does_not_supply_response_calculation.1,
        by decide⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_self_gravity_response_route :
    setupWithoutResponse.TheoryModelGroundingAt
        declaredClaimsInterpretation () () setupWithoutResponseModel ∧
      ¬setupWithoutResponse.BodyDependentSelfGravityRouteApplicableAt
        setupWithoutResponseModel := by
  refine ⟨selectedGroundingWithoutResponseRoute, ?_⟩
  intro route
  exact common_field_setup_does_not_supply_response_calculation.2 route.2.1

theorem all_theory_and_world_claims_do_not_reconstruct_response_route :
    let context := setupWithoutResponse
    let interpretation := declaredClaimsInterpretation
    let model := setupWithoutResponseModel
    let theory := theoryAt () model
    let world := worldAt () model
    (∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails theory claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn world claim ())) ∧
      ¬context.BodyDependentSelfGravityRouteApplicableAt model := by
  dsimp
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact common_field_setup_does_not_supply_response_calculation.2 route.2.1

/--
A finite common-field model with distinct comparison and self-gravitating
bodies, distinct response descriptors, and an attributed body-dependent
effect. It realizes the complete shared route rather than merely making the
sixteen retained fields distinguishable as record components.
-/
def selectedSelfGravitySemanticsContext :
    BodyDependentSelfGravityContext Bool Bool Bool Bool Bool where
  selectedComparisonBody := false
  selectedBody := true
  selectedExternalField := false
  selectedComparisonResponse := false
  selectedResponse := true
  selectedEffect := true
  selectedRegime := false
  validity :=
    { validAt := fun selection regime =>
        selection = (false, true, false) ∧ regime = false }
  comparisonBodyAdmissibleAt := fun body regime =>
    body = false ∧ regime = false
  selectedBodySelfGravitatingAt := fun body regime =>
    body = true ∧ regime = false
  bodiesShareExternalGravitationalSettingAt :=
    fun comparisonBody selectedBody externalField regime =>
      comparisonBody = false ∧ selectedBody = true ∧
        externalField = false ∧ regime = false
  internalSelfGravityAffectsInertialMassAt :=
    fun body externalField regime =>
      body = true ∧ externalField = false ∧ regime = false
  gravitationalResponseCalculatedAt :=
    fun response body externalField regime =>
      ((response = false ∧ body = false) ∨
          (response = true ∧ body = true)) ∧
        externalField = false ∧ regime = false
  responseDescriptorsDistinguishedAt :=
    fun comparisonResponse selectedResponse regime =>
      comparisonResponse = false ∧ selectedResponse = true ∧ regime = false
  bodyDependentGravitationalEffectCalculatedAt :=
    fun effect comparisonBody selectedBody externalField regime =>
      effect = true ∧ comparisonBody = false ∧ selectedBody = true ∧
        externalField = false ∧ regime = false
  effectAttributedToResponseDifferenceAt :=
    fun comparisonResponse selectedResponse effect comparisonBody selectedBody
        externalField regime =>
      comparisonResponse = false ∧ selectedResponse = true ∧ effect = true ∧
        comparisonBody = false ∧ selectedBody = true ∧
          externalField = false ∧ regime = false

def selectedSelfGravitySemanticsModel :=
  selectedSelfGravitySemanticsContext.selectedModel

def changedComparisonBodyModel :=
  { selectedSelfGravitySemanticsModel with comparisonBody := true }

def changedSelectedBodyModel :=
  { selectedSelfGravitySemanticsModel with selectedBody := false }

def changedExternalFieldModel :=
  { selectedSelfGravitySemanticsModel with externalField := true }

def changedComparisonResponseModel :=
  { selectedSelfGravitySemanticsModel with comparisonResponse := true }

def changedSelectedResponseModel :=
  { selectedSelfGravitySemanticsModel with selectedResponse := false }

def changedEffectModel :=
  { selectedSelfGravitySemanticsModel with effect := false }

def changedRegimeModel :=
  { selectedSelfGravitySemanticsModel with regime := true }

def changedValidityModel :=
  { selectedSelfGravitySemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedComparisonAdmissibilityModel :=
  { selectedSelfGravitySemanticsModel with
      comparisonBodyAdmissibleAt := fun _ _ => False }

def changedSelectedSelfGravityModel :=
  { selectedSelfGravitySemanticsModel with
      selectedBodySelfGravitatingAt := fun _ _ => False }

def changedSharedSettingModel :=
  { selectedSelfGravitySemanticsModel with
      bodiesShareExternalGravitationalSettingAt := fun _ _ _ _ => False }

def changedInternalMassResponseModel :=
  { selectedSelfGravitySemanticsModel with
      internalSelfGravityAffectsInertialMassAt := fun _ _ _ => False }

def changedResponseCalculationModel :=
  { selectedSelfGravitySemanticsModel with
      gravitationalResponseCalculatedAt := fun _ _ _ _ => False }

def changedResponseDistinctionModel :=
  { selectedSelfGravitySemanticsModel with
      responseDescriptorsDistinguishedAt := fun _ _ _ => False }

def changedBodyDependentEffectModel :=
  { selectedSelfGravitySemanticsModel with
      bodyDependentGravitationalEffectCalculatedAt :=
        fun _ _ _ _ _ => False }

def changedEffectAttributionModel :=
  { selectedSelfGravitySemanticsModel with
      effectAttributedToResponseDifferenceAt :=
        fun _ _ _ _ _ _ _ => False }

inductive SelectedBodyDependentSelfGravityIndex where
  | comparisonBody
  | selectedBody
  | externalField
  | comparisonResponse
  | selectedResponse
  | effect
  | regime
deriving DecidableEq, Repr

def mutateSelectedBodyDependentSelfGravityIndex :
    SelectedBodyDependentSelfGravityIndex →
      BodyDependentSelfGravityModel Bool Bool Bool Bool Bool
  | .comparisonBody => changedComparisonBodyModel
  | .selectedBody => changedSelectedBodyModel
  | .externalField => changedExternalFieldModel
  | .comparisonResponse => changedComparisonResponseModel
  | .selectedResponse => changedSelectedResponseModel
  | .effect => changedEffectModel
  | .regime => changedRegimeModel

inductive BodyDependentSelfGravityRetainedFamily where
  | validity
  | comparisonBodyAdmissibleAt
  | selectedBodySelfGravitatingAt
  | bodiesShareExternalGravitationalSettingAt
  | internalSelfGravityAffectsInertialMassAt
  | gravitationalResponseCalculatedAt
  | responseDescriptorsDistinguishedAt
  | bodyDependentGravitationalEffectCalculatedAt
  | effectAttributedToResponseDifferenceAt
deriving DecidableEq, Repr

def mutateBodyDependentSelfGravityRetainedFamily :
    BodyDependentSelfGravityRetainedFamily →
      BodyDependentSelfGravityModel Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .comparisonBodyAdmissibleAt => changedComparisonAdmissibilityModel
  | .selectedBodySelfGravitatingAt => changedSelectedSelfGravityModel
  | .bodiesShareExternalGravitationalSettingAt => changedSharedSettingModel
  | .internalSelfGravityAffectsInertialMassAt =>
      changedInternalMassResponseModel
  | .gravitationalResponseCalculatedAt => changedResponseCalculationModel
  | .responseDescriptorsDistinguishedAt => changedResponseDistinctionModel
  | .bodyDependentGravitationalEffectCalculatedAt =>
      changedBodyDependentEffectModel
  | .effectAttributedToResponseDifferenceAt => changedEffectAttributionModel

theorem selected_semantics_model_has_nonvacuous_body_dependent_response_route :
    (selectedSelfGravitySemanticsContext
      |>.EstablishedBodyDependentSelfGravityResponseAt
        selectedSelfGravitySemanticsModel) ∧
      selectedSelfGravitySemanticsModel.comparisonBody ≠
        selectedSelfGravitySemanticsModel.selectedBody ∧
      selectedSelfGravitySemanticsModel.comparisonResponse ≠
        selectedSelfGravitySemanticsModel.selectedResponse := by
  refine ⟨?_, ?_, ?_⟩
  · apply applicable_route_establishes_body_dependent_self_gravity_response
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [CommonFieldSetupAt, selectedSelfGravitySemanticsModel,
          selectedSelfGravitySemanticsContext, selectedModel,
          calculationModelAt,
          SelectedBodyDependentSelfGravitySemanticsAt]
      · intro _setup
        simp [selectedSelfGravitySemanticsModel,
          selectedSelfGravitySemanticsContext, selectedModel,
          calculationModelAt]
      · intro _setup _comparisonCalculated _selectedCalculated _distinguished
        simp [selectedSelfGravitySemanticsModel,
          selectedSelfGravitySemanticsContext, selectedModel,
          calculationModelAt]
      · intro _setup _comparisonCalculated _selectedCalculated _distinguished
          _effectCalculated
        simp [selectedSelfGravitySemanticsModel,
          selectedSelfGravitySemanticsContext, selectedModel,
          calculationModelAt]
    · simp [selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt]
    · simp [selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt]
  · simp [selectedSelfGravitySemanticsModel,
      selectedSelfGravitySemanticsContext, selectedModel, calculationModelAt]
  · simp [selectedSelfGravitySemanticsModel,
      selectedSelfGravitySemanticsContext, selectedModel, calculationModelAt]

theorem direct_model_realizes_nonvacuous_body_dependent_self_gravity_response :
    selectedSelfGravitySemanticsModel
      |>.NonvacuousBodyDependentSelfGravityResponseAt := by
  simp [BodyDependentSelfGravityModel.NonvacuousBodyDependentSelfGravityResponseAt,
    selectedSelfGravitySemanticsModel, selectedSelfGravitySemanticsContext,
    selectedModel, calculationModelAt]

theorem all_seven_selected_self_gravity_indices_change_direct_semantics
    (index : SelectedBodyDependentSelfGravityIndex) :
    (selectedSelfGravitySemanticsModel
        |>.NonvacuousBodyDependentSelfGravityResponseAt) ∧
      ¬(mutateSelectedBodyDependentSelfGravityIndex index
        |>.NonvacuousBodyDependentSelfGravityResponseAt) := by
  refine
    ⟨direct_model_realizes_nonvacuous_body_dependent_self_gravity_response,
      ?_⟩
  cases index <;>
    simp [
      mutateSelectedBodyDependentSelfGravityIndex,
      changedComparisonBodyModel, changedSelectedBodyModel,
      changedExternalFieldModel, changedComparisonResponseModel,
      changedSelectedResponseModel, changedEffectModel,
      changedRegimeModel,
      BodyDependentSelfGravityModel.NonvacuousBodyDependentSelfGravityResponseAt,
      selectedSelfGravitySemanticsModel, selectedSelfGravitySemanticsContext,
      selectedModel, calculationModelAt]

theorem all_nine_self_gravity_relation_families_change_direct_semantics
    (family : BodyDependentSelfGravityRetainedFamily) :
    (selectedSelfGravitySemanticsModel
        |>.NonvacuousBodyDependentSelfGravityResponseAt) ∧
      ¬(mutateBodyDependentSelfGravityRetainedFamily family
        |>.NonvacuousBodyDependentSelfGravityResponseAt) := by
  refine
    ⟨direct_model_realizes_nonvacuous_body_dependent_self_gravity_response,
      ?_⟩
  cases family <;>
    simp [
      mutateBodyDependentSelfGravityRetainedFamily,
      changedValidityModel, changedComparisonAdmissibilityModel,
      changedSelectedSelfGravityModel, changedSharedSettingModel,
      changedInternalMassResponseModel, changedResponseCalculationModel,
      changedResponseDistinctionModel, changedBodyDependentEffectModel,
      changedEffectAttributionModel,
      BodyDependentSelfGravityModel.NonvacuousBodyDependentSelfGravityResponseAt,
      selectedSelfGravitySemanticsModel, selectedSelfGravitySemanticsContext,
      selectedModel, calculationModelAt]

theorem all_seven_selected_self_gravity_indices_are_semantically_active :
    let selected := selectedSelfGravitySemanticsModel
    selected.comparisonBodyAdmissibleAt
        selected.comparisonBody selected.regime ∧
      ¬changedComparisonBodyModel.comparisonBodyAdmissibleAt
        changedComparisonBodyModel.comparisonBody
          changedComparisonBodyModel.regime ∧
      selected.selectedBodySelfGravitatingAt
        selected.selectedBody selected.regime ∧
      ¬changedSelectedBodyModel.selectedBodySelfGravitatingAt
        changedSelectedBodyModel.selectedBody changedSelectedBodyModel.regime ∧
      selected.bodiesShareExternalGravitationalSettingAt
        selected.comparisonBody selected.selectedBody selected.externalField
          selected.regime ∧
      ¬changedExternalFieldModel.bodiesShareExternalGravitationalSettingAt
        changedExternalFieldModel.comparisonBody
          changedExternalFieldModel.selectedBody
            changedExternalFieldModel.externalField
              changedExternalFieldModel.regime ∧
      selected.gravitationalResponseCalculatedAt
        selected.comparisonResponse selected.comparisonBody
          selected.externalField selected.regime ∧
      ¬changedComparisonResponseModel.gravitationalResponseCalculatedAt
        changedComparisonResponseModel.comparisonResponse
          changedComparisonResponseModel.comparisonBody
            changedComparisonResponseModel.externalField
              changedComparisonResponseModel.regime ∧
      selected.gravitationalResponseCalculatedAt
        selected.selectedResponse selected.selectedBody
          selected.externalField selected.regime ∧
      ¬changedSelectedResponseModel.gravitationalResponseCalculatedAt
        changedSelectedResponseModel.selectedResponse
          changedSelectedResponseModel.selectedBody
            changedSelectedResponseModel.externalField
              changedSelectedResponseModel.regime ∧
      selected.bodyDependentGravitationalEffectCalculatedAt
        selected.effect selected.comparisonBody selected.selectedBody
          selected.externalField selected.regime ∧
      ¬changedEffectModel.bodyDependentGravitationalEffectCalculatedAt
        changedEffectModel.effect changedEffectModel.comparisonBody
          changedEffectModel.selectedBody changedEffectModel.externalField
            changedEffectModel.regime ∧
      selected.validity.validAt
        (selected.comparisonBody, selected.selectedBody, selected.externalField)
          selected.regime ∧
      ¬changedRegimeModel.validity.validAt
        (changedRegimeModel.comparisonBody, changedRegimeModel.selectedBody,
          changedRegimeModel.externalField) changedRegimeModel.regime := by
  dsimp
  simp [selectedSelfGravitySemanticsModel, changedComparisonBodyModel,
    changedSelectedBodyModel, changedExternalFieldModel,
    changedComparisonResponseModel, changedSelectedResponseModel,
    changedEffectModel, changedRegimeModel,
    selectedSelfGravitySemanticsContext, selectedModel, calculationModelAt]

theorem all_nine_self_gravity_relation_families_change_selected_route_semantics :
    let selected := selectedSelfGravitySemanticsModel
    selected.validity.validAt (false, true, false) false ∧
      ¬changedValidityModel.validity.validAt (false, true, false) false ∧
      selected.comparisonBodyAdmissibleAt false false ∧
      ¬changedComparisonAdmissibilityModel.comparisonBodyAdmissibleAt
        false false ∧
      selected.selectedBodySelfGravitatingAt true false ∧
      ¬changedSelectedSelfGravityModel.selectedBodySelfGravitatingAt
        true false ∧
      selected.bodiesShareExternalGravitationalSettingAt
        false true false false ∧
      ¬changedSharedSettingModel.bodiesShareExternalGravitationalSettingAt
        false true false false ∧
      selected.internalSelfGravityAffectsInertialMassAt true false false ∧
      ¬changedInternalMassResponseModel.internalSelfGravityAffectsInertialMassAt
        true false false ∧
      selected.gravitationalResponseCalculatedAt false false false false ∧
      ¬changedResponseCalculationModel.gravitationalResponseCalculatedAt
        false false false false ∧
      selected.responseDescriptorsDistinguishedAt false true false ∧
      ¬changedResponseDistinctionModel.responseDescriptorsDistinguishedAt
        false true false ∧
      selected.bodyDependentGravitationalEffectCalculatedAt
        true false true false false ∧
      ¬changedBodyDependentEffectModel.bodyDependentGravitationalEffectCalculatedAt
        true false true false false ∧
      selected.effectAttributedToResponseDifferenceAt
        false true true false true false false ∧
      ¬changedEffectAttributionModel.effectAttributedToResponseDifferenceAt
        false true true false true false false := by
  dsimp
  simp [selectedSelfGravitySemanticsModel, changedValidityModel,
    changedComparisonAdmissibilityModel, changedSelectedSelfGravityModel,
    changedSharedSettingModel, changedInternalMassResponseModel,
    changedResponseCalculationModel, changedResponseDistinctionModel,
    changedBodyDependentEffectModel, changedEffectAttributionModel,
    selectedSelfGravitySemanticsContext, selectedModel, calculationModelAt]

theorem selected_self_gravity_indices_and_relations_are_not_semantically_inert :
    ((selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          selectedSelfGravitySemanticsModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedComparisonBodyModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedSelectedBodyModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedExternalFieldModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedComparisonResponseModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedSelectedResponseModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedEffectModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedRegimeModel)) ∧
    (¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedValidityModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedComparisonAdmissibilityModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedSelectedSelfGravityModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedSharedSettingModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedInternalMassResponseModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedResponseCalculationModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedResponseDistinctionModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedBodyDependentEffectModel) ∧
      ¬(selectedSelfGravitySemanticsContext
        |>.SelectedBodyDependentSelfGravitySemanticsAt
          changedEffectAttributionModel)) := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro retained
      have changed := congrArg (fun model => model.comparisonBody) retained
      simp [changedComparisonBodyModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.selectedBody) retained
      simp [changedSelectedBodyModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.externalField) retained
      simp [changedExternalFieldModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.comparisonResponse) retained
      simp [changedComparisonResponseModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.selectedResponse) retained
      simp [changedSelectedResponseModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.effect) retained
      simp [changedEffectModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.regime) retained
      simp [changedRegimeModel, selectedSelfGravitySemanticsModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt] at changed
  · constructor
    · intro retained
      unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
      have fieldEquality :=
        congrArg
          (fun model =>
            model.validity.validAt (false, true, false) false) retained
      simp [selectedSelfGravitySemanticsModel, changedValidityModel,
        selectedSelfGravitySemanticsContext, selectedModel,
        calculationModelAt]
        at fieldEquality
    · constructor
      · intro retained
        unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
        have fieldEquality :=
          congrArg
            (fun model =>
              model.comparisonBodyAdmissibleAt false false) retained
        simp [selectedSelfGravitySemanticsModel,
          changedComparisonAdmissibilityModel,
          selectedSelfGravitySemanticsContext, selectedModel,
          calculationModelAt]
          at fieldEquality
      · constructor
        · intro retained
          unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
          have fieldEquality :=
            congrArg
              (fun model =>
                model.selectedBodySelfGravitatingAt true false) retained
          simp [selectedSelfGravitySemanticsModel,
            changedSelectedSelfGravityModel,
            selectedSelfGravitySemanticsContext, selectedModel,
            calculationModelAt]
            at fieldEquality
        · constructor
          · intro retained
            unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
            have fieldEquality :=
              congrArg
                (fun model =>
                  model.bodiesShareExternalGravitationalSettingAt
                    false true false false) retained
            simp [selectedSelfGravitySemanticsModel, changedSharedSettingModel,
              selectedSelfGravitySemanticsContext, selectedModel,
              calculationModelAt] at fieldEquality
          · constructor
            · intro retained
              unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
              have fieldEquality :=
                congrArg
                  (fun model =>
                    model.internalSelfGravityAffectsInertialMassAt
                      true false false) retained
              simp [selectedSelfGravitySemanticsModel,
                changedInternalMassResponseModel,
                selectedSelfGravitySemanticsContext, selectedModel,
                calculationModelAt] at fieldEquality
            · constructor
              · intro retained
                unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
                have fieldEquality :=
                  congrArg
                    (fun model =>
                      model.gravitationalResponseCalculatedAt
                        false false false false) retained
                simp [selectedSelfGravitySemanticsModel,
                  changedResponseCalculationModel,
                  selectedSelfGravitySemanticsContext, selectedModel,
                  calculationModelAt] at fieldEquality
              · constructor
                · intro retained
                  unfold SelectedBodyDependentSelfGravitySemanticsAt at retained
                  have fieldEquality :=
                    congrArg
                      (fun model =>
                        model.responseDescriptorsDistinguishedAt
                          false true false) retained
                  simp [selectedSelfGravitySemanticsModel,
                    changedResponseDistinctionModel,
                    selectedSelfGravitySemanticsContext, selectedModel,
                    calculationModelAt] at fieldEquality
                · constructor
                  · intro retained
                    unfold SelectedBodyDependentSelfGravitySemanticsAt
                      at retained
                    have fieldEquality :=
                      congrArg
                        (fun model =>
                          model.bodyDependentGravitationalEffectCalculatedAt
                            true false true false false) retained
                    simp [selectedSelfGravitySemanticsModel,
                      changedBodyDependentEffectModel,
                      selectedSelfGravitySemanticsContext, selectedModel,
                      calculationModelAt] at fieldEquality
                  · intro retained
                    unfold SelectedBodyDependentSelfGravitySemanticsAt
                      at retained
                    have fieldEquality :=
                      congrArg
                        (fun model =>
                          model.effectAttributedToResponseDifferenceAt
                            false true true false true false false) retained
                    simp [selectedSelfGravitySemanticsModel,
                      changedEffectAttributionModel,
                      selectedSelfGravitySemanticsContext, selectedModel,
                      calculationModelAt] at fieldEquality

inductive PhysicalSelfGravitySource where
  | nordtvedt1968StationaryMassiveBody
  | eardley1975CompactScalarBinary
deriving DecidableEq, Repr

inductive PhysicalSelfGravityBody where
  | weaklyGravitatingTestBody
  | stationaryWeakFieldBoundSystem
  | ordinaryBinaryCompanion
  | stronglyBoundNeutronStar
  | scalarDecoupledBlackHole
deriving DecidableEq, Repr

inductive PhysicalSelfGravityField where
  | sharedDistantNewtonianField
  | scalarTensorCompactBinaryField
deriving DecidableEq, Repr

inductive PhysicalSelfGravityResponse where
  | unitTestBodyMassRatio
  | bransDickeSelfEnergyDependentMassRatio
  | ordinaryMatterZeroCompactSensitivity
  | fixedBaryonNumberNeutronStarSensitivity
  | blackHoleUnitSensitivity
deriving DecidableEq, Repr

inductive PhysicalSelfGravityEffect where
  | stationaryBodyDifferentialAcceleration
  | sensitivityDifferenceScalarDipoleOrbitalDecay
  | companionDependentPulsarClockVariation
  | equalSensitivityZeroDipole
deriving DecidableEq, Repr

inductive PhysicalSelfGravityRegime where
  | slowStationaryWeakFieldMetricExpansion
  | quasiStaticCompactObjectsWeakFieldOrbit
deriving DecidableEq, Repr

inductive PhysicalSelfGravitySourceBridge where
  | nordtvedtGeodesicTestMassElements
  | nordtvedtStationaryInternalStructure
  | nordtvedtGravitationalBindingAffectsInertialMass
  | nordtvedtEinsteinMetricTermsCancelExactly
  | nordtvedtBransDickeCombinationMinusReciprocalTwoPlusOmega
  | nordtvedtNonunitMassRatioProducesDifferentialAcceleration
  | eardleyScalarDependentCompactMassAtFixedBaryonNumber
  | eardleySensitivityEqualsTwiceScalarLogMassDerivative
  | eardleySensitivityEqualsMinusTwiceGravityLogMassDerivative
  | eardleyNeutronStarSensitivityUsesFixedGInjectionEnergy
  | eardleyBlackHoleSensitivityEqualsOne
  | eardleyScalarChargeProportionalToOneMinusSensitivity
  | eardleyDipolePowerProportionalToSquaredSensitivityDifference
  | eardleyEqualSensitivityBinaryHasNoScalarDipole
  | eardleyPulsarClockVariationNeedsNonBlackHoleCompanion
deriving DecidableEq, Repr

inductive PhysicalSelfGravityInterpretiveClaim where
  | selectedSourceScopedBodyResponseEstablished
  | testBodyEquivalenceAutomaticallyImpliesStrongEquivalence
  | everyMetricTheoryCancelsMassiveBodySelfEnergy
  | neutronStarSensitivityDeterminedWithoutEquationOfState
  | equalSensitivityBinariesAlwaysEmitScalarDipoleRadiation
  | blackHoleCompanionAlwaysProducesPulsarClockVariation
  | oneBinaryMeasurementDeterminesAllScalarTensorTheories
deriving DecidableEq, Repr

structure PhysicalSelfGravityReadout where
  source : PhysicalSelfGravitySource
  bransDickeOmega : Real
  metricCancellationCombination : Real
  gravitationalBindingEnergyFraction : Real
  testBodyMassRatio : Real
  massiveBodyMassRatio : Real
  externalFieldComponent : Real
  testBodyAcceleration : Real
  massiveBodyAcceleration : Real
  scalarFieldValue : Real
  gravitationalConstantValue : Real
  baryonNumber : Real
  compactBodyMass : Real
  scalarLogMassDerivative : Real
  gravityLogMassDerivative : Real
  fixedGravityInjectionEnergy : Real
  comparisonSensitivity : Real
  selectedSensitivity : Real
  blackHoleSensitivity : Real
  comparisonScalarChargeRatio : Real
  selectedScalarChargeRatio : Real
  dipoleDecayStrength : Real
  clockVariationAmplitude : Real

noncomputable def physicalNordtvedtReadout : PhysicalSelfGravityReadout where
  source := .nordtvedt1968StationaryMassiveBody
  bransDickeOmega := 6
  metricCancellationCombination := -(1 / 8)
  gravitationalBindingEnergyFraction := 1 / 10
  testBodyMassRatio := 1
  massiveBodyMassRatio := 79 / 80
  externalFieldComponent := 2
  testBodyAcceleration := 2
  massiveBodyAcceleration := 79 / 40
  scalarFieldValue := 0
  gravitationalConstantValue := 1
  baryonNumber := 0
  compactBodyMass := 0
  scalarLogMassDerivative := 0
  gravityLogMassDerivative := 0
  fixedGravityInjectionEnergy := 0
  comparisonSensitivity := 0
  selectedSensitivity := 0
  blackHoleSensitivity := 1
  comparisonScalarChargeRatio := 0
  selectedScalarChargeRatio := 0
  dipoleDecayStrength := 0
  clockVariationAmplitude := 0

noncomputable def physicalEardleyReadout : PhysicalSelfGravityReadout where
  source := .eardley1975CompactScalarBinary
  bransDickeOmega := 6
  metricCancellationCombination := 0
  gravitationalBindingEnergyFraction := 1 / 4
  testBodyMassRatio := 1
  massiveBodyMassRatio := 1
  externalFieldComponent := 0
  testBodyAcceleration := 0
  massiveBodyAcceleration := 0
  scalarFieldValue := 1
  gravitationalConstantValue := 1
  baryonNumber := 1
  compactBodyMass := 1
  scalarLogMassDerivative := 1 / 4
  gravityLogMassDerivative := -(1 / 4)
  fixedGravityInjectionEnergy := 5 / 6
  comparisonSensitivity := 0
  selectedSensitivity := 1 / 2
  blackHoleSensitivity := 1
  comparisonScalarChargeRatio := 1 / 16
  selectedScalarChargeRatio := 1 / 32
  dipoleDecayStrength := 1 / 64
  clockVariationAmplitude := 1 / 2

noncomputable def physicalSelfGravityReadoutAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityReadout
  | .nordtvedt1968StationaryMassiveBody => physicalNordtvedtReadout
  | .eardley1975CompactScalarBinary => physicalEardleyReadout

def physicalSelfGravityComparisonBodyAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityBody
  | .nordtvedt1968StationaryMassiveBody => .weaklyGravitatingTestBody
  | .eardley1975CompactScalarBinary => .ordinaryBinaryCompanion

def physicalSelfGravitySelectedBodyAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityBody
  | .nordtvedt1968StationaryMassiveBody => .stationaryWeakFieldBoundSystem
  | .eardley1975CompactScalarBinary => .stronglyBoundNeutronStar

def physicalSelfGravityFieldAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityField
  | .nordtvedt1968StationaryMassiveBody => .sharedDistantNewtonianField
  | .eardley1975CompactScalarBinary => .scalarTensorCompactBinaryField

def physicalSelfGravityComparisonResponseAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityResponse
  | .nordtvedt1968StationaryMassiveBody => .unitTestBodyMassRatio
  | .eardley1975CompactScalarBinary => .ordinaryMatterZeroCompactSensitivity

def physicalSelfGravitySelectedResponseAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityResponse
  | .nordtvedt1968StationaryMassiveBody =>
      .bransDickeSelfEnergyDependentMassRatio
  | .eardley1975CompactScalarBinary =>
      .fixedBaryonNumberNeutronStarSensitivity

def physicalSelfGravityEffectAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityEffect
  | .nordtvedt1968StationaryMassiveBody =>
      .stationaryBodyDifferentialAcceleration
  | .eardley1975CompactScalarBinary =>
      .sensitivityDifferenceScalarDipoleOrbitalDecay

def physicalSelfGravityRegimeAt :
    PhysicalSelfGravitySource → PhysicalSelfGravityRegime
  | .nordtvedt1968StationaryMassiveBody =>
      .slowStationaryWeakFieldMetricExpansion
  | .eardley1975CompactScalarBinary =>
      .quasiStaticCompactObjectsWeakFieldOrbit

def PhysicalNordtvedtMetricResponseAt
    (readout : PhysicalSelfGravityReadout) : Prop :=
  readout.source = .nordtvedt1968StationaryMassiveBody ∧
    2 + readout.bransDickeOmega ≠ 0 ∧
      readout.metricCancellationCombination =
          -(1 / (2 + readout.bransDickeOmega)) ∧
        0 < readout.gravitationalBindingEnergyFraction ∧
          readout.testBodyMassRatio = 1 ∧
            readout.massiveBodyMassRatio =
                1 + readout.metricCancellationCombination *
                  readout.gravitationalBindingEnergyFraction ∧
              readout.externalFieldComponent ≠ 0 ∧
                readout.testBodyAcceleration =
                    readout.testBodyMassRatio * readout.externalFieldComponent ∧
                  readout.massiveBodyAcceleration =
                    readout.massiveBodyMassRatio * readout.externalFieldComponent

def PhysicalEardleyCompactSensitivityAt
    (readout : PhysicalSelfGravityReadout) : Prop :=
  readout.source = .eardley1975CompactScalarBinary ∧
    0 < readout.scalarFieldValue ∧
      0 < readout.gravitationalConstantValue ∧
        0 < readout.baryonNumber ∧
          0 < readout.compactBodyMass ∧
            readout.selectedSensitivity =
                2 * readout.scalarLogMassDerivative ∧
              readout.selectedSensitivity =
                  -2 * readout.gravityLogMassDerivative ∧
                readout.selectedSensitivity =
                    3 * (1 - readout.baryonNumber / readout.compactBodyMass *
                      readout.fixedGravityInjectionEnergy) ∧
                  readout.blackHoleSensitivity = 1 ∧
                    readout.comparisonSensitivity = 0 ∧
                      readout.comparisonScalarChargeRatio =
                          (1 - readout.comparisonSensitivity) /
                            (2 * readout.bransDickeOmega + 4) ∧
                        readout.selectedScalarChargeRatio =
                            (1 - readout.selectedSensitivity) /
                              (2 * readout.bransDickeOmega + 4) ∧
                          readout.dipoleDecayStrength =
                            (readout.selectedSensitivity -
                              readout.comparisonSensitivity) ^ 2 /
                                (2 * readout.bransDickeOmega + 4)

def PhysicalSelfGravitySourceReadoutAt
    (source : PhysicalSelfGravitySource)
    (readout : PhysicalSelfGravityReadout) : Prop :=
  (source = .nordtvedt1968StationaryMassiveBody ∧
      PhysicalNordtvedtMetricResponseAt readout) ∨
    (source = .eardley1975CompactScalarBinary ∧
      PhysicalEardleyCompactSensitivityAt readout)

def physicalSelfGravityValidity (source : PhysicalSelfGravitySource) :
    ValidityContext
      (PhysicalSelfGravityBody × PhysicalSelfGravityBody ×
        PhysicalSelfGravityField) PhysicalSelfGravityRegime where
  validAt := fun comparison regime =>
    comparison.1 = physicalSelfGravityComparisonBodyAt source ∧
      comparison.2.1 = physicalSelfGravitySelectedBodyAt source ∧
        comparison.2.2 = physicalSelfGravityFieldAt source ∧
          regime = physicalSelfGravityRegimeAt source

noncomputable def physicalSelfGravityContextAt
    (source : PhysicalSelfGravitySource) :
    BodyDependentSelfGravityContext
      PhysicalSelfGravityBody PhysicalSelfGravityField
        PhysicalSelfGravityResponse PhysicalSelfGravityEffect
          PhysicalSelfGravityRegime where
  selectedComparisonBody := physicalSelfGravityComparisonBodyAt source
  selectedBody := physicalSelfGravitySelectedBodyAt source
  selectedExternalField := physicalSelfGravityFieldAt source
  selectedComparisonResponse := physicalSelfGravityComparisonResponseAt source
  selectedResponse := physicalSelfGravitySelectedResponseAt source
  selectedEffect := physicalSelfGravityEffectAt source
  selectedRegime := physicalSelfGravityRegimeAt source
  validity := physicalSelfGravityValidity source
  comparisonBodyAdmissibleAt := fun body regime =>
    body = physicalSelfGravityComparisonBodyAt source ∧
      regime = physicalSelfGravityRegimeAt source
  selectedBodySelfGravitatingAt := fun body regime =>
    body = physicalSelfGravitySelectedBodyAt source ∧
      regime = physicalSelfGravityRegimeAt source ∧
        0 < (physicalSelfGravityReadoutAt source).gravitationalBindingEnergyFraction
  bodiesShareExternalGravitationalSettingAt :=
    fun comparison selected field regime =>
      comparison = physicalSelfGravityComparisonBodyAt source ∧
        selected = physicalSelfGravitySelectedBodyAt source ∧
          field = physicalSelfGravityFieldAt source ∧
            regime = physicalSelfGravityRegimeAt source
  internalSelfGravityAffectsInertialMassAt := fun body field regime =>
    body = physicalSelfGravitySelectedBodyAt source ∧
      field = physicalSelfGravityFieldAt source ∧
        regime = physicalSelfGravityRegimeAt source ∧
          0 < (physicalSelfGravityReadoutAt source).gravitationalBindingEnergyFraction
  gravitationalResponseCalculatedAt := fun response body field regime =>
    ((response = physicalSelfGravityComparisonResponseAt source ∧
        body = physicalSelfGravityComparisonBodyAt source) ∨
      (response = physicalSelfGravitySelectedResponseAt source ∧
        body = physicalSelfGravitySelectedBodyAt source)) ∧
        field = physicalSelfGravityFieldAt source ∧
          regime = physicalSelfGravityRegimeAt source ∧
            PhysicalSelfGravitySourceReadoutAt
              source (physicalSelfGravityReadoutAt source)
  responseDescriptorsDistinguishedAt := fun comparison selected regime =>
    comparison = physicalSelfGravityComparisonResponseAt source ∧
      selected = physicalSelfGravitySelectedResponseAt source ∧
        comparison ≠ selected ∧
          regime = physicalSelfGravityRegimeAt source
  bodyDependentGravitationalEffectCalculatedAt :=
    fun effect comparison selected field regime =>
      effect = physicalSelfGravityEffectAt source ∧
        comparison = physicalSelfGravityComparisonBodyAt source ∧
          selected = physicalSelfGravitySelectedBodyAt source ∧
            field = physicalSelfGravityFieldAt source ∧
              regime = physicalSelfGravityRegimeAt source ∧
                PhysicalSelfGravitySourceReadoutAt
                  source (physicalSelfGravityReadoutAt source)
  effectAttributedToResponseDifferenceAt :=
    fun comparisonResponse selectedResponse effect comparison selected
        field regime =>
      comparisonResponse = physicalSelfGravityComparisonResponseAt source ∧
        selectedResponse = physicalSelfGravitySelectedResponseAt source ∧
          effect = physicalSelfGravityEffectAt source ∧
            comparison = physicalSelfGravityComparisonBodyAt source ∧
              selected = physicalSelfGravitySelectedBodyAt source ∧
                field = physicalSelfGravityFieldAt source ∧
                  regime = physicalSelfGravityRegimeAt source ∧
                    PhysicalSelfGravitySourceReadoutAt
                      source (physicalSelfGravityReadoutAt source)

noncomputable def physicalNordtvedtContext :=
  physicalSelfGravityContextAt .nordtvedt1968StationaryMassiveBody

noncomputable def physicalEardleyContext :=
  physicalSelfGravityContextAt .eardley1975CompactScalarBinary

noncomputable def physicalSelfGravityModelAt
    (source : PhysicalSelfGravitySource) :
    BodyDependentSelfGravityModel
      PhysicalSelfGravityBody PhysicalSelfGravityField
        PhysicalSelfGravityResponse PhysicalSelfGravityEffect
          PhysicalSelfGravityRegime :=
  (physicalSelfGravityContextAt source).selectedModel

noncomputable def physicalNordtvedtModel :=
  physicalSelfGravityModelAt .nordtvedt1968StationaryMassiveBody

noncomputable def physicalEardleyModel :=
  physicalSelfGravityModelAt .eardley1975CompactScalarBinary

def PhysicalSourceSelfGravityResponseAt
    (source : PhysicalSelfGravitySource)
    (readout : PhysicalSelfGravityReadout)
    (model : BodyDependentSelfGravityModel
      PhysicalSelfGravityBody PhysicalSelfGravityField
        PhysicalSelfGravityResponse PhysicalSelfGravityEffect
          PhysicalSelfGravityRegime) : Prop :=
  model.comparisonBody = physicalSelfGravityComparisonBodyAt source ∧
    model.selectedBody = physicalSelfGravitySelectedBodyAt source ∧
      model.externalField = physicalSelfGravityFieldAt source ∧
        model.comparisonResponse =
            physicalSelfGravityComparisonResponseAt source ∧
          model.selectedResponse =
              physicalSelfGravitySelectedResponseAt source ∧
            model.effect = physicalSelfGravityEffectAt source ∧
              PhysicalSelfGravitySourceReadoutAt source readout ∧
                model.NonvacuousBodyDependentSelfGravityResponseAt

def physicalSelfGravitySourceBridges :
    PhysicalSelfGravitySource → List PhysicalSelfGravitySourceBridge
  | .nordtvedt1968StationaryMassiveBody =>
      [.nordtvedtGeodesicTestMassElements,
        .nordtvedtStationaryInternalStructure,
        .nordtvedtGravitationalBindingAffectsInertialMass,
        .nordtvedtEinsteinMetricTermsCancelExactly,
        .nordtvedtBransDickeCombinationMinusReciprocalTwoPlusOmega,
        .nordtvedtNonunitMassRatioProducesDifferentialAcceleration]
  | .eardley1975CompactScalarBinary =>
      [.eardleyScalarDependentCompactMassAtFixedBaryonNumber,
        .eardleySensitivityEqualsTwiceScalarLogMassDerivative,
        .eardleySensitivityEqualsMinusTwiceGravityLogMassDerivative,
        .eardleyNeutronStarSensitivityUsesFixedGInjectionEnergy,
        .eardleyBlackHoleSensitivityEqualsOne,
        .eardleyScalarChargeProportionalToOneMinusSensitivity,
        .eardleyDipolePowerProportionalToSquaredSensitivityDifference,
        .eardleyEqualSensitivityBinaryHasNoScalarDipole,
        .eardleyPulsarClockVariationNeedsNonBlackHoleCompanion]

def physicalSelfGravitySourceBridgeAt
    (source : PhysicalSelfGravitySource)
    (bridge : PhysicalSelfGravitySourceBridge) : Prop :=
  bridge ∈ physicalSelfGravitySourceBridges source

def physicalSelfGravityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalSelfGravityInterpretiveClaim PhysicalSelfGravitySource where
  consideredPossibleAt := fun claim source =>
    (claim = .testBodyEquivalenceAutomaticallyImpliesStrongEquivalence ∧
        source = .nordtvedt1968StationaryMassiveBody) ∨
      (claim = .everyMetricTheoryCancelsMassiveBodySelfEnergy ∧
          source = .nordtvedt1968StationaryMassiveBody) ∨
        (claim = .neutronStarSensitivityDeterminedWithoutEquationOfState ∧
            source = .eardley1975CompactScalarBinary) ∨
          (claim = .equalSensitivityBinariesAlwaysEmitScalarDipoleRadiation ∧
              source = .eardley1975CompactScalarBinary) ∨
            (claim = .blackHoleCompanionAlwaysProducesPulsarClockVariation ∧
                source = .eardley1975CompactScalarBinary) ∨
              (claim = .oneBinaryMeasurementDeterminesAllScalarTensorTheories ∧
                  source = .eardley1975CompactScalarBinary)

def physicalSelfGravityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSelfGravityInterpretiveClaim PhysicalSelfGravitySource where
  establishedAt := fun claim _source =>
    claim = .selectedSourceScopedBodyResponseEstablished

theorem physical_nordtvedt_metric_self_energy_response_is_nonvacuous :
    PhysicalSourceSelfGravityResponseAt
      .nordtvedt1968StationaryMassiveBody
        physicalNordtvedtReadout physicalNordtvedtModel := by
  norm_num [PhysicalSourceSelfGravityResponseAt,
    BodyDependentSelfGravityModel.NonvacuousBodyDependentSelfGravityResponseAt,
    physicalNordtvedtModel, physicalSelfGravityModelAt, selectedModel,
    calculationModelAt, physicalSelfGravityContextAt,
    physicalSelfGravityValidity, physicalSelfGravityReadoutAt,
    physicalSelfGravityComparisonBodyAt, physicalSelfGravitySelectedBodyAt,
    physicalSelfGravityFieldAt, physicalSelfGravityComparisonResponseAt,
    physicalSelfGravitySelectedResponseAt, physicalSelfGravityEffectAt,
    physicalSelfGravityRegimeAt, PhysicalSelfGravitySourceReadoutAt,
    PhysicalNordtvedtMetricResponseAt, physicalNordtvedtReadout]
  exact ⟨by decide, by decide⟩

theorem physical_eardley_compact_sensitivity_dipole_response_is_nonvacuous :
    PhysicalSourceSelfGravityResponseAt
      .eardley1975CompactScalarBinary
        physicalEardleyReadout physicalEardleyModel := by
  norm_num [PhysicalSourceSelfGravityResponseAt,
    BodyDependentSelfGravityModel.NonvacuousBodyDependentSelfGravityResponseAt,
    physicalEardleyModel, physicalSelfGravityModelAt, selectedModel,
    calculationModelAt, physicalSelfGravityContextAt,
    physicalSelfGravityValidity, physicalSelfGravityReadoutAt,
    physicalSelfGravityComparisonBodyAt, physicalSelfGravitySelectedBodyAt,
    physicalSelfGravityFieldAt, physicalSelfGravityComparisonResponseAt,
    physicalSelfGravitySelectedResponseAt, physicalSelfGravityEffectAt,
    physicalSelfGravityRegimeAt, PhysicalSelfGravitySourceReadoutAt,
    PhysicalEardleyCompactSensitivityAt, physicalEardleyReadout]
  exact ⟨by decide, by decide⟩

noncomputable def physicalNordtvedtEinsteinCancellation :=
  { physicalNordtvedtReadout with
      metricCancellationCombination := 0
      massiveBodyMassRatio := 1
      massiveBodyAcceleration := 2 }

noncomputable def physicalNordtvedtZeroExternalField :=
  { physicalNordtvedtReadout with externalFieldComponent := 0 }

noncomputable def physicalNordtvedtNoBindingEnergy :=
  { physicalNordtvedtReadout with gravitationalBindingEnergyFraction := 0 }

noncomputable def physicalEardleyWrongFixedBaryonDerivative :=
  { physicalEardleyReadout with fixedGravityInjectionEnergy := 1 }

noncomputable def physicalEardleyWrongScalarCharge :=
  { physicalEardleyReadout with selectedScalarChargeRatio := 1 / 16 }

noncomputable def physicalEardleyEqualSensitivityBinary :=
  { physicalEardleyReadout with
      comparisonSensitivity := 1 / 2
      comparisonScalarChargeRatio := 1 / 32
      dipoleDecayStrength := 0 }

noncomputable def physicalEardleyBlackHoleCompanion :=
  { physicalEardleyReadout with
      comparisonSensitivity := 1
      comparisonScalarChargeRatio := 0
      clockVariationAmplitude := 0
      dipoleDecayStrength := 1 / 64 }

theorem test_body_equivalence_does_not_force_massive_body_equivalence :
    PhysicalNordtvedtMetricResponseAt physicalNordtvedtReadout ∧
      physicalNordtvedtReadout.testBodyMassRatio = 1 ∧
        physicalNordtvedtReadout.massiveBodyMassRatio ≠ 1 ∧
          physicalNordtvedtReadout.testBodyAcceleration ≠
              physicalNordtvedtReadout.massiveBodyAcceleration ∧
            ¬PhysicalNordtvedtMetricResponseAt
                physicalNordtvedtEinsteinCancellation ∧
              ¬PhysicalNordtvedtMetricResponseAt
                  physicalNordtvedtZeroExternalField ∧
                ¬PhysicalNordtvedtMetricResponseAt
                    physicalNordtvedtNoBindingEnergy := by
  norm_num [PhysicalNordtvedtMetricResponseAt,
    physicalNordtvedtReadout, physicalNordtvedtEinsteinCancellation,
    physicalNordtvedtZeroExternalField, physicalNordtvedtNoBindingEnergy]

theorem compact_sensitivity_requires_fixed_baryon_structure_and_nonuniversal_scalar_charge :
    PhysicalEardleyCompactSensitivityAt physicalEardleyReadout ∧
      physicalEardleyReadout.selectedSensitivity = 1 / 2 ∧
        physicalEardleyReadout.blackHoleSensitivity = 1 ∧
          physicalEardleyReadout.selectedScalarChargeRatio ≠
              physicalEardleyReadout.comparisonScalarChargeRatio ∧
            0 < physicalEardleyReadout.dipoleDecayStrength ∧
              ¬PhysicalEardleyCompactSensitivityAt
                  physicalEardleyWrongFixedBaryonDerivative ∧
                ¬PhysicalEardleyCompactSensitivityAt
                    physicalEardleyWrongScalarCharge := by
  norm_num [PhysicalEardleyCompactSensitivityAt,
    physicalEardleyReadout, physicalEardleyWrongFixedBaryonDerivative,
    physicalEardleyWrongScalarCharge]

theorem equal_sensitivities_remove_dipoles_but_black_hole_companions_remove_clock_variation :
    physicalEardleyEqualSensitivityBinary.selectedSensitivity =
        physicalEardleyEqualSensitivityBinary.comparisonSensitivity ∧
      physicalEardleyEqualSensitivityBinary.dipoleDecayStrength = 0 ∧
        physicalEardleyBlackHoleCompanion.comparisonSensitivity = 1 ∧
          physicalEardleyBlackHoleCompanion.comparisonScalarChargeRatio = 0 ∧
            physicalEardleyBlackHoleCompanion.clockVariationAmplitude = 0 ∧
              0 < physicalEardleyBlackHoleCompanion.dipoleDecayStrength := by
  norm_num [physicalEardleyEqualSensitivityBinary,
    physicalEardleyBlackHoleCompanion, physicalEardleyReadout]

theorem self_gravity_source_overclaims_remain_epistemically_open :
    physicalSelfGravityInterpretationPossibility.TentativeAt
          physicalSelfGravityInterpretationEstablishment
            .testBodyEquivalenceAutomaticallyImpliesStrongEquivalence
              .nordtvedt1968StationaryMassiveBody ∧
      physicalSelfGravityInterpretationPossibility.TentativeAt
          physicalSelfGravityInterpretationEstablishment
            .everyMetricTheoryCancelsMassiveBodySelfEnergy
              .nordtvedt1968StationaryMassiveBody ∧
        physicalSelfGravityInterpretationPossibility.TentativeAt
            physicalSelfGravityInterpretationEstablishment
              .neutronStarSensitivityDeterminedWithoutEquationOfState
                .eardley1975CompactScalarBinary ∧
          physicalSelfGravityInterpretationPossibility.TentativeAt
              physicalSelfGravityInterpretationEstablishment
                .equalSensitivityBinariesAlwaysEmitScalarDipoleRadiation
                  .eardley1975CompactScalarBinary ∧
            physicalSelfGravityInterpretationPossibility.TentativeAt
                physicalSelfGravityInterpretationEstablishment
                  .blackHoleCompanionAlwaysProducesPulsarClockVariation
                    .eardley1975CompactScalarBinary ∧
              physicalSelfGravityInterpretationPossibility.TentativeAt
                  physicalSelfGravityInterpretationEstablishment
                    .oneBinaryMeasurementDeterminesAllScalarTensorTheories
                      .eardley1975CompactScalarBinary := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSelfGravityInterpretationPossibility,
    physicalSelfGravityInterpretationEstablishment]

theorem self_gravity_distinguishes_test_bodies_metric_binding_compact_sensitivities_dipoles_and_strong_equivalence :
    PhysicalSourceSelfGravityResponseAt
        .nordtvedt1968StationaryMassiveBody
          physicalNordtvedtReadout physicalNordtvedtModel ∧
      PhysicalSourceSelfGravityResponseAt
          .eardley1975CompactScalarBinary
            physicalEardleyReadout physicalEardleyModel ∧
        physicalNordtvedtModel.selectedBody ≠
            physicalEardleyModel.selectedBody ∧
          physicalNordtvedtModel.effect ≠ physicalEardleyModel.effect ∧
            physicalNordtvedtReadout.testBodyMassRatio = 1 ∧
              physicalNordtvedtReadout.massiveBodyMassRatio ≠ 1 ∧
                physicalEardleyReadout.selectedSensitivity = 1 / 2 ∧
                  physicalEardleyReadout.blackHoleSensitivity = 1 ∧
                    0 < physicalEardleyReadout.dipoleDecayStrength ∧
                      physicalSelfGravitySourceBridgeAt
                          .nordtvedt1968StationaryMassiveBody
                            .nordtvedtEinsteinMetricTermsCancelExactly ∧
                        ¬physicalSelfGravitySourceBridgeAt
                            .nordtvedt1968StationaryMassiveBody
                              .eardleyBlackHoleSensitivityEqualsOne ∧
                          physicalSelfGravitySourceBridgeAt
                              .eardley1975CompactScalarBinary
                                .eardleyDipolePowerProportionalToSquaredSensitivityDifference ∧
                            ¬PhysicalNordtvedtMetricResponseAt
                                physicalNordtvedtEinsteinCancellation ∧
                              ¬PhysicalEardleyCompactSensitivityAt
                                  physicalEardleyWrongFixedBaryonDerivative ∧
                                physicalEardleyEqualSensitivityBinary.dipoleDecayStrength = 0 ∧
                                  physicalEardleyBlackHoleCompanion.clockVariationAmplitude = 0 := by
  refine ⟨physical_nordtvedt_metric_self_energy_response_is_nonvacuous,
    physical_eardley_compact_sensitivity_dipole_response_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · norm_num [physicalNordtvedtReadout]
  · norm_num [physicalEardleyReadout]
  · rfl
  · norm_num [physicalEardleyReadout]
  · simp [physicalSelfGravitySourceBridgeAt, physicalSelfGravitySourceBridges]
  · simp [physicalSelfGravitySourceBridgeAt, physicalSelfGravitySourceBridges]
  · simp [physicalSelfGravitySourceBridgeAt, physicalSelfGravitySourceBridges]
  · exact test_body_equivalence_does_not_force_massive_body_equivalence.2.2.2.2.1
  · exact compact_sensitivity_requires_fixed_baryon_structure_and_nonuniversal_scalar_charge.2.2.2.2.2.1
  · rfl
  · rfl

end Countermodels

end BodyDependentSelfGravityContext

end PhysicsLogic.Framework
