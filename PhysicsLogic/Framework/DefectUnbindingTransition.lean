import PhysicsLogic.Framework.LogarithmicDefectThermodynamics
import PhysicsLogic.Framework.NeutralDefectConfiguration
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Defect-Unbinding Transitions

Halperin-Nelson 1978 and Young 1979 independently use the same narrow
first-transition logic. In a selected long-distance description, an ordered
phase has bound topological-defect pairs, suppressed defect fugacity, and
nonzero rigidity. A paper-local recursion calculation gives growing fugacity
and vanishing stiffness in a higher-temperature regime. A separate physical
bridge interprets that flow as defect unbinding, occurrence of the new phase,
and loss of long-distance rigidity.

The proof-free model below retains all eight selected physical indices and all
eight relation families used by that inference. Exact model retention is
required before route applicability or theory/world grounding. Source-qualified
physical readouts additionally distinguish scalar vortices from vector Burgers
charges, crystal and hexatic correlations, angular elastic screening, the
separate disclination transition, substrate sensitivity, and source-specific
approximation boundaries without identifying the original calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uPhase uRegime uDefect uCoupling uTheory uWorld uDerivation
  uNeutralDefect uThermodynamicDefect

/-- Bound defect pairs in the selected ordered phase. -/
structure BoundDefectPairComponent
    (Phase : Type uPhase) (Regime : Type uRegime)
    (Defect : Type uDefect) where
  defect : Defect
  orderedPhase : Phase
  orderedRegime : Regime

/-- The selected fugacity-growth and stiffness-loss flow activity. -/
structure DefectUnbindingFlowActivity
    (Regime : Type uRegime) (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  defect : Defect
  fugacity : Coupling
  stiffness : Coupling
  orderedRegime : Regime
  unboundRegime : Regime

/-!
The source-sensitive activity retains the selected unbinding flow together
with one typed paper-local derivation and an independent proposition saying
whether that derivation obtains. It stores no proof of flow, unbinding, phase
occurrence, or rigidity loss.
-/
structure DefectUnbindingDerivationSourceActivity
    (Regime : Type uRegime) (Defect : Type uDefect)
    (Coupling : Type uCoupling) (Derivation : Type uDerivation) where
  flowActivity : DefectUnbindingFlowActivity Regime Defect Coupling
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The ordered and unbound phases organized by one description. -/
structure DefectPhaseOrganization
    (Description : Type uDescription) (Phase : Type uPhase)
    (Regime : Type uRegime) where
  description : Description
  orderedPhase : Phase
  unboundPhase : Phase
  orderedRegime : Regime
  unboundRegime : Regime

/-- Defect unbinding into a phase with lost long-distance rigidity. -/
structure DefectUnbindingRigidityLossPhenomenon
    (Phase : Type uPhase) (Regime : Type uRegime)
    (Defect : Type uDefect) where
  defect : Defect
  unboundPhase : Phase
  unboundRegime : Regime

structure DefectUnbindingTransitionContext
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  selectedDescription : Description
  selectedOrderedPhase : Phase
  selectedUnboundPhase : Phase
  selectedOrderedRegime : Regime
  selectedUnboundRegime : Regime
  selectedDefect : Defect
  selectedFugacity : Coupling
  selectedStiffness : Coupling
  validity : ValidityContext Description Regime
  phaseOccursIn : Phase -> Regime -> Prop
  defectPairsBound : Defect -> Phase -> Regime -> Prop
  couplingFlowsToZero : Coupling -> Regime -> Prop
  couplingFlowsLarge : Coupling -> Regime -> Prop
  defectPairsUnbind : Defect -> Regime -> Prop
  longDistanceRigidityPresent : Phase -> Regime -> Prop
  longDistanceRigidityLost : Phase -> Regime -> Prop

/-!
The selected calculation model contains physical data and proposition-valued
relations, but no proofs. Every relation used by the shared route is retained
inside the model so that changing the paper-local meaning changes the model.
-/
structure DefectUnbindingCalculationModel
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  description : Description
  orderedPhase : Phase
  unboundPhase : Phase
  orderedRegime : Regime
  unboundRegime : Regime
  defect : Defect
  fugacity : Coupling
  stiffness : Coupling
  validity : ValidityContext Description Regime
  phaseOccursIn : Phase -> Regime -> Prop
  defectPairsBound : Defect -> Phase -> Regime -> Prop
  couplingFlowsToZero : Coupling -> Regime -> Prop
  couplingFlowsLarge : Coupling -> Regime -> Prop
  defectPairsUnbind : Defect -> Regime -> Prop
  longDistanceRigidityPresent : Phase -> Regime -> Prop
  longDistanceRigidityLost : Phase -> Regime -> Prop

namespace DefectUnbindingCalculationModel

variable
  {Description : Type uDescription}
  {Phase : Type uPhase}
  {Regime : Type uRegime}
  {Defect : Type uDefect}
  {Coupling : Type uCoupling}

def selectedBoundDefectPairComponent
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    BoundDefectPairComponent Phase Regime Defect where
  defect := model.defect
  orderedPhase := model.orderedPhase
  orderedRegime := model.orderedRegime

def selectedDefectUnbindingFlowActivity
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectUnbindingFlowActivity Regime Defect Coupling where
  defect := model.defect
  fugacity := model.fugacity
  stiffness := model.stiffness
  orderedRegime := model.orderedRegime
  unboundRegime := model.unboundRegime

/-- The selected flow activity together with one paper-local derivation. -/
def selectedDefectUnbindingDerivationSourceActivity
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    DefectUnbindingDerivationSourceActivity
      Regime Defect Coupling Derivation where
  flowActivity := model.selectedDefectUnbindingFlowActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedDefectPhaseOrganization
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectPhaseOrganization Description Phase Regime where
  description := model.description
  orderedPhase := model.orderedPhase
  unboundPhase := model.unboundPhase
  orderedRegime := model.orderedRegime
  unboundRegime := model.unboundRegime

def selectedDefectUnbindingRigidityLossPhenomenon
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectUnbindingRigidityLossPhenomenon Phase Regime Defect where
  defect := model.defect
  unboundPhase := model.unboundPhase
  unboundRegime := model.unboundRegime

/--
The direct stopping point of the shared first-transition route.  The ordered
bound rigid phase, both unbound-regime flow outputs, defect unbinding,
occurrence of the new phase, and lost long-distance rigidity all hold at one
model rather than only behind an implication-valued interpretation bridge.
-/
def NonvacuousDefectUnbindingTransitionAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model.validity.validAt model.description model.orderedRegime ∧
    model.phaseOccursIn model.orderedPhase model.orderedRegime ∧
      model.defectPairsBound
          model.defect model.orderedPhase model.orderedRegime ∧
        model.couplingFlowsToZero model.fugacity model.orderedRegime ∧
          model.longDistanceRigidityPresent
              model.orderedPhase model.orderedRegime ∧
            model.couplingFlowsLarge model.fugacity model.unboundRegime ∧
              model.couplingFlowsToZero
                  model.stiffness model.unboundRegime ∧
                model.defectPairsUnbind model.defect model.unboundRegime ∧
                  model.phaseOccursIn
                      model.unboundPhase model.unboundRegime ∧
                    model.longDistanceRigidityLost
                      model.unboundPhase model.unboundRegime

/-!
The mechanistic projection retains only the repeated first-transition roles.
The bound defect pair is the component, fugacity growth with stiffness loss
is the activity, the ordered-to-unbound phase data provide the organization,
and defect unbinding with lost rigidity is the phenomenon. Elastic formulas,
vector Coulomb gases, recursion equations, correlations, and disclinations
remain paper-local.
-/
def toMechanisticExplanationContext
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    MechanisticExplanationContext
      (BoundDefectPairComponent Phase Regime Defect)
      (DefectUnbindingFlowActivity Regime Defect Coupling)
      (DefectPhaseOrganization Description Phase Regime)
      (DefectUnbindingRigidityLossPhenomenon Phase Regime Defect)
      Regime where
  componentIn := fun component organization regime =>
    component = model.selectedBoundDefectPairComponent ∧
      organization = model.selectedDefectPhaseOrganization ∧
        regime = model.unboundRegime ∧
          component.orderedPhase = organization.orderedPhase ∧
            component.orderedRegime = organization.orderedRegime
  activityOf := fun activity component regime =>
    activity = model.selectedDefectUnbindingFlowActivity ∧
      component = model.selectedBoundDefectPairComponent ∧
        regime = model.unboundRegime ∧
          activity.defect = component.defect ∧
            activity.orderedRegime = component.orderedRegime ∧
              activity.unboundRegime = regime ∧
                model.couplingFlowsLarge
                    activity.fugacity activity.unboundRegime ∧
                  model.couplingFlowsToZero
                    activity.stiffness activity.unboundRegime
  organizedAs := fun organization regime =>
    organization = model.selectedDefectPhaseOrganization ∧
      regime = model.unboundRegime ∧
        model.validity.validAt
            organization.description organization.orderedRegime ∧
          model.phaseOccursIn
              organization.orderedPhase organization.orderedRegime ∧
            model.defectPairsBound
                model.defect organization.orderedPhase
                  organization.orderedRegime ∧
              model.couplingFlowsToZero
                  model.fugacity organization.orderedRegime ∧
                model.longDistanceRigidityPresent
                  organization.orderedPhase organization.orderedRegime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedDefectPhaseOrganization ∧
      phenomenon =
        model.selectedDefectUnbindingRigidityLossPhenomenon ∧
        regime = model.unboundRegime ∧
          phenomenon.unboundPhase = organization.unboundPhase ∧
            phenomenon.unboundRegime = organization.unboundRegime ∧
              model.defectPairsUnbind
                  phenomenon.defect phenomenon.unboundRegime ∧
                model.phaseOccursIn
                  phenomenon.unboundPhase phenomenon.unboundRegime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedDefectUnbindingRigidityLossPhenomenon ∧
      regime = model.unboundRegime ∧
        model.longDistanceRigidityLost
          phenomenon.unboundPhase phenomenon.unboundRegime

/-!
Source-sensitive mechanistic semantics. The bound pair, phase organization,
flow variables, unbinding phenomenon, and rigidity loss agree with the
ordinary projection. Activity realization additionally requires an
independently realized paper-local derivation, so a common unbinding endpoint
does not identify Halperin-Nelson's quadratic-fugacity elastic recursion with
Young's self-consistent vector-Coulomb-gas derivation.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (BoundDefectPairComponent Phase Regime Defect)
      (DefectUnbindingDerivationSourceActivity
        Regime Defect Coupling Derivation)
      (DefectPhaseOrganization Description Phase Regime)
      (DefectUnbindingRigidityLossPhenomenon Phase Regime Defect)
      Regime where
  componentIn := fun component organization regime =>
    component = model.selectedBoundDefectPairComponent ∧
      organization = model.selectedDefectPhaseOrganization ∧
        regime = model.unboundRegime ∧
          component.orderedPhase = organization.orderedPhase ∧
            component.orderedRegime = organization.orderedRegime
  activityOf := fun activity component regime =>
    activity =
        model.selectedDefectUnbindingDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      component = model.selectedBoundDefectPairComponent ∧
        regime = model.unboundRegime ∧
          derivationObtains sourceDerivation ∧
            activity.flowActivity.defect = component.defect ∧
              activity.flowActivity.orderedRegime =
                  component.orderedRegime ∧
                activity.flowActivity.unboundRegime = regime ∧
                  model.couplingFlowsLarge
                      activity.flowActivity.fugacity
                        activity.flowActivity.unboundRegime ∧
                    model.couplingFlowsToZero
                      activity.flowActivity.stiffness
                        activity.flowActivity.unboundRegime
  organizedAs := fun organization regime =>
    organization = model.selectedDefectPhaseOrganization ∧
      regime = model.unboundRegime ∧
        model.validity.validAt
            organization.description organization.orderedRegime ∧
          model.phaseOccursIn
              organization.orderedPhase organization.orderedRegime ∧
            model.defectPairsBound
                model.defect organization.orderedPhase
                  organization.orderedRegime ∧
              model.couplingFlowsToZero
                  model.fugacity organization.orderedRegime ∧
                model.longDistanceRigidityPresent
                  organization.orderedPhase organization.orderedRegime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedDefectPhaseOrganization ∧
      phenomenon =
        model.selectedDefectUnbindingRigidityLossPhenomenon ∧
        regime = model.unboundRegime ∧
          phenomenon.unboundPhase = organization.unboundPhase ∧
            phenomenon.unboundRegime = organization.unboundRegime ∧
              model.defectPairsUnbind
                  phenomenon.defect phenomenon.unboundRegime ∧
                model.phaseOccursIn
                  phenomenon.unboundPhase phenomenon.unboundRegime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedDefectUnbindingRigidityLossPhenomenon ∧
      regime = model.unboundRegime ∧
        model.longDistanceRigidityLost
          phenomenon.unboundPhase phenomenon.unboundRegime

/-- The complete first-transition route mechanistically explains unbinding. -/
def DirectMechanisticDefectUnbindingExplanationAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedDefectUnbindingRigidityLossPhenomenon model.unboundRegime

/-- A source-sensitive explanation of the selected defect-unbinding transition. -/
def DirectSourceMechanisticDefectUnbindingExplanationAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedDefectUnbindingRigidityLossPhenomenon model.unboundRegime

theorem nonvacuous_transition_realizes_mechanistic_explanation
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    (transition : model.NonvacuousDefectUnbindingTransitionAt) :
    model.DirectMechanisticDefectUnbindingExplanationAt := by
  rcases transition with
    ⟨valid, orderedPhase, boundPairs, orderedFugacity, orderedRigidity,
      unboundFugacity, unboundStiffness, unbinds, unboundPhase,
        rigidityLost⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedBoundDefectPairComponent,
        model.selectedDefectUnbindingFlowActivity,
        model.selectedDefectPhaseOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, unboundFugacity,
          unboundStiffness⟩
    · exact
        ⟨rfl, rfl, valid, orderedPhase, boundPairs, orderedFugacity,
          orderedRigidity⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, unbinds, unboundPhase⟩
  · exact ⟨rfl, rfl, rigidityLost⟩

/-!
A realized paper-local derivation and inhabited shared transition realize the
source-sensitive mechanism without consuming an ordinary mechanistic
explanation or an established framework result.
-/
theorem
    source_derivation_and_nonvacuous_transition_realize_source_mechanistic_explanation
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (transition : model.NonvacuousDefectUnbindingTransitionAt) :
    model.DirectSourceMechanisticDefectUnbindingExplanationAt
      sourceDerivation derivationObtains := by
  rcases transition with
    ⟨valid, orderedPhase, boundPairs, orderedFugacity, orderedRigidity,
      unboundFugacity, unboundStiffness, unbinds, unboundPhase,
        rigidityLost⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedBoundDefectPairComponent,
        model.selectedDefectUnbindingDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.selectedDefectPhaseOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl,
          unboundFugacity, unboundStiffness⟩
    · exact
        ⟨rfl, rfl, valid, orderedPhase, boundPairs, orderedFugacity,
          orderedRigidity⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, unbinds, unboundPhase⟩
  · exact ⟨rfl, rfl, rigidityLost⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_mechanistic_defect_unbinding_explanation_exposes_derivation
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticDefectUnbindingExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary defect-
unbinding mechanism. The bound pair, flow activity, phase organization,
unbinding production, and rigidity-loss prediction remain fixed; only the
independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_defect_unbinding_explanation_entails_ordinary_explanation
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticDefectUnbindingExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticDefectUnbindingExplanationAt := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, componentEq, regimeEq, _sourceRealized, defectEq,
      orderedRegimeEq, unboundRegimeEq, fugacityFlowsLarge,
      stiffnessFlowsToZero⟩
  exact
    ⟨⟨component, model.selectedDefectUnbindingFlowActivity, organization,
      componentIn,
      ⟨rfl, componentEq, regimeEq, defectEq, orderedRegimeEq,
        unboundRegimeEq, fugacityFlowsLarge, stiffnessFlowsToZero⟩,
      organizedAs, produces⟩, prediction⟩

end DefectUnbindingCalculationModel

/--
Proof-free handoff from an inhabited neutral defect gas through actual
logarithmic energy-entropy competition to a selected unbinding route. Scalar
vortex-gas labels, thermodynamic defect species, and vector-dislocation labels
may have different types. Their compatibility and the source-specific
screening/flow calculation are independent physical relations, not stored
proofs or silently identified defect labels.
-/
structure NeutralLogarithmicDefectUnbindingHandoff
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (NeutralDefect : Type uNeutralDefect)
    (ThermodynamicDefect : Type uThermodynamicDefect)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  neutralConfiguration :
    NeutralDefectConfigurationContext Description Regime NeutralDefect
  thermodynamics :
    LogarithmicDefectThermodynamicsContext
      Description Regime ThermodynamicDefect
  transitionModel :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling
  neutralDefectMatchesThermodynamicSpeciesAt :
    NeutralDefect -> ThermodynamicDefect -> Prop
  thermodynamicSpeciesMatchesUnbindingDefectAt :
    ThermodynamicDefect -> Defect -> Prop
  neutralLogarithmicUnbindingCalculationAt :
    NeutralDefectConfigurationContext Description Regime NeutralDefect ->
      LogarithmicDefectThermodynamicsContext
        Description Regime ThermodynamicDefect ->
          DefectUnbindingCalculationModel
            Description Phase Regime Defect Coupling -> Prop

namespace NeutralLogarithmicDefectUnbindingHandoff

variable
  {Description : Type uDescription}
  {Phase : Type uPhase}
  {Regime : Type uRegime}
  {NeutralDefect : Type uNeutralDefect}
  {ThermodynamicDefect : Type uThermodynamicDefect}
  {Defect : Type uDefect}
  {Coupling : Type uCoupling}

/-- All three descriptions concern the same selected low-temperature system. -/
def SelectedNeutralThermodynamicDefectAlignmentAt
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling) : Prop :=
  handoff.neutralConfiguration.selectedDescription =
      handoff.thermodynamics.selectedDescription ∧
    handoff.neutralConfiguration.selectedRegime =
        handoff.thermodynamics.selectedRegime ∧
      handoff.thermodynamics.selectedDescription =
          handoff.transitionModel.description ∧
        handoff.thermodynamics.selectedRegime =
            handoff.transitionModel.orderedRegime ∧
          handoff.neutralDefectMatchesThermodynamicSpeciesAt
              handoff.neutralConfiguration.selectedDefect
                handoff.thermodynamics.selectedDefect ∧
            handoff.thermodynamicSpeciesMatchesUnbindingDefectAt
              handoff.thermodynamics.selectedDefect
                handoff.transitionModel.defect

/-- The physical screening/flow link is additional to selected-defect agreement. -/
def SelectedNeutralLogarithmicUnbindingHandoffAt
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling) : Prop :=
  handoff.SelectedNeutralThermodynamicDefectAlignmentAt ∧
    handoff.neutralLogarithmicUnbindingCalculationAt
      handoff.neutralConfiguration handoff.thermodynamics
        handoff.transitionModel

/--
The composed physical endpoint retains both genuine upstream outputs, the
separate source-local calculation, and the actual unbinding/rigidity-loss
result. Neither neutrality nor a logarithmic free-energy estimate alone is
allowed to replace the paper's independent unbinding calculation.
-/
def NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling) : Prop :=
  handoff.neutralConfiguration.NonvacuousNeutralDefectConfigurationAt ∧
    handoff.thermodynamics.NonvacuousLogarithmicDefectThermodynamicsAt ∧
      handoff.SelectedNeutralLogarithmicUnbindingHandoffAt ∧
        handoff.transitionModel.NonvacuousDefectUnbindingTransitionAt

/--
The source-sensitive composed endpoint retains the ordinary physical
composition, the three independently source-sensitive child explanations,
and a fourth typed derivation for the paper-local cross-stage handoff itself.
The handoff derivation is not inferred from completed neutral,
thermodynamic, or transition endpoints.
-/
def SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    (neutralSourceDerivation : NeutralDerivation)
    (neutralDerivationObtains : NeutralDerivation -> Prop)
    (thermodynamicSourceDerivation : ThermodynamicDerivation)
    (thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop)
    (transitionSourceDerivation : TransitionDerivation)
    (transitionDerivationObtains : TransitionDerivation -> Prop)
    (compositionSourceDerivation : CompositionDerivation)
    (compositionDerivationObtains : CompositionDerivation -> Prop) : Prop :=
  handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt ∧
    (handoff.neutralConfiguration
      |>.SourceStructuralNeutralDefectConfigurationExplanationAt
        neutralSourceDerivation neutralDerivationObtains) ∧
      (handoff.thermodynamics
        |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
          thermodynamicSourceDerivation thermodynamicDerivationObtains) ∧
        (handoff.transitionModel
          |>.DirectSourceMechanisticDefectUnbindingExplanationAt
            transitionSourceDerivation transitionDerivationObtains) ∧
          compositionDerivationObtains compositionSourceDerivation

theorem
    neutral_thermodynamics_handoff_and_unbinding_transition_realize_composition
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    (neutral :
      handoff.neutralConfiguration.NonvacuousNeutralDefectConfigurationAt)
    (thermodynamics :
      handoff.thermodynamics.NonvacuousLogarithmicDefectThermodynamicsAt)
    (calculationHandoff :
      handoff.SelectedNeutralLogarithmicUnbindingHandoffAt)
    (transition :
      handoff.transitionModel.NonvacuousDefectUnbindingTransitionAt) :
    handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt :=
  ⟨neutral, thermodynamics, calculationHandoff, transition⟩

/--
Source-sensitive child explanations and one independently realized
paper-local handoff derivation realize the source-sensitive composed route.
This constructor does not identify the neutral, thermodynamic, transition, or
cross-stage source derivations.
-/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_composition
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    (neutralSourceDerivation : NeutralDerivation)
    (neutralDerivationObtains : NeutralDerivation -> Prop)
    (thermodynamicSourceDerivation : ThermodynamicDerivation)
    (thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop)
    (transitionSourceDerivation : TransitionDerivation)
    (transitionDerivationObtains : TransitionDerivation -> Prop)
    (compositionSourceDerivation : CompositionDerivation)
    (compositionDerivationObtains : CompositionDerivation -> Prop)
    (composed :
      handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt)
    (neutralExplanation :
      handoff.neutralConfiguration
        |>.SourceStructuralNeutralDefectConfigurationExplanationAt
          neutralSourceDerivation neutralDerivationObtains)
    (thermodynamicsExplanation :
      handoff.thermodynamics
        |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
          thermodynamicSourceDerivation thermodynamicDerivationObtains)
    (transitionExplanation :
      handoff.transitionModel
        |>.DirectSourceMechanisticDefectUnbindingExplanationAt
          transitionSourceDerivation transitionDerivationObtains)
    (compositionSourceRealized :
      compositionDerivationObtains compositionSourceDerivation) :
    handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
      neutralSourceDerivation neutralDerivationObtains
        thermodynamicSourceDerivation thermodynamicDerivationObtains
          transitionSourceDerivation transitionDerivationObtains
            compositionSourceDerivation compositionDerivationObtains :=
  ⟨composed, neutralExplanation, thermodynamicsExplanation,
    transitionExplanation, compositionSourceRealized⟩

/-- Forgetting all source provenance retains the ordinary physical composition. -/
theorem source_sensitive_composition_entails_ordinary_composition
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    {neutralSourceDerivation : NeutralDerivation}
    {neutralDerivationObtains : NeutralDerivation -> Prop}
    {thermodynamicSourceDerivation : ThermodynamicDerivation}
    {thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop}
    {transitionSourceDerivation : TransitionDerivation}
    {transitionDerivationObtains : TransitionDerivation -> Prop}
    {compositionSourceDerivation : CompositionDerivation}
    {compositionDerivationObtains : CompositionDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        neutralSourceDerivation neutralDerivationObtains
          thermodynamicSourceDerivation thermodynamicDerivationObtains
            transitionSourceDerivation transitionDerivationObtains
              compositionSourceDerivation compositionDerivationObtains) :
    handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt :=
  sourceSensitive.1

/-- The source-sensitive composition exposes the neutral-route derivation. -/
theorem source_sensitive_composition_exposes_neutral_derivation
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    {neutralSourceDerivation : NeutralDerivation}
    {neutralDerivationObtains : NeutralDerivation -> Prop}
    {thermodynamicSourceDerivation : ThermodynamicDerivation}
    {thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop}
    {transitionSourceDerivation : TransitionDerivation}
    {transitionDerivationObtains : TransitionDerivation -> Prop}
    {compositionSourceDerivation : CompositionDerivation}
    {compositionDerivationObtains : CompositionDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        neutralSourceDerivation neutralDerivationObtains
          thermodynamicSourceDerivation thermodynamicDerivationObtains
            transitionSourceDerivation transitionDerivationObtains
              compositionSourceDerivation compositionDerivationObtains) :
    neutralDerivationObtains neutralSourceDerivation :=
  handoff.neutralConfiguration
    |>.source_structural_neutral_configuration_explanation_exposes_derivation
      sourceSensitive.2.1

/-- The source-sensitive composition exposes the thermodynamic derivation. -/
theorem source_sensitive_composition_exposes_thermodynamic_derivation
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    {neutralSourceDerivation : NeutralDerivation}
    {neutralDerivationObtains : NeutralDerivation -> Prop}
    {thermodynamicSourceDerivation : ThermodynamicDerivation}
    {thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop}
    {transitionSourceDerivation : TransitionDerivation}
    {transitionDerivationObtains : TransitionDerivation -> Prop}
    {compositionSourceDerivation : CompositionDerivation}
    {compositionDerivationObtains : CompositionDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        neutralSourceDerivation neutralDerivationObtains
          thermodynamicSourceDerivation thermodynamicDerivationObtains
            transitionSourceDerivation transitionDerivationObtains
              compositionSourceDerivation compositionDerivationObtains) :
    thermodynamicDerivationObtains thermodynamicSourceDerivation :=
  handoff.thermodynamics
    |>.source_structural_logarithmic_thermodynamics_explanation_exposes_derivation
      sourceSensitive.2.2.1

/-- The source-sensitive composition exposes the transition-route derivation. -/
theorem source_sensitive_composition_exposes_transition_derivation
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    {neutralSourceDerivation : NeutralDerivation}
    {neutralDerivationObtains : NeutralDerivation -> Prop}
    {thermodynamicSourceDerivation : ThermodynamicDerivation}
    {thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop}
    {transitionSourceDerivation : TransitionDerivation}
    {transitionDerivationObtains : TransitionDerivation -> Prop}
    {compositionSourceDerivation : CompositionDerivation}
    {compositionDerivationObtains : CompositionDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        neutralSourceDerivation neutralDerivationObtains
          thermodynamicSourceDerivation thermodynamicDerivationObtains
            transitionSourceDerivation transitionDerivationObtains
              compositionSourceDerivation compositionDerivationObtains) :
    transitionDerivationObtains transitionSourceDerivation :=
  handoff.transitionModel
    |>.source_mechanistic_defect_unbinding_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- The source-sensitive composition exposes its cross-stage derivation. -/
theorem source_sensitive_composition_exposes_handoff_derivation
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    {NeutralDerivation ThermodynamicDerivation TransitionDerivation
      CompositionDerivation : Type uDerivation}
    {neutralSourceDerivation : NeutralDerivation}
    {neutralDerivationObtains : NeutralDerivation -> Prop}
    {thermodynamicSourceDerivation : ThermodynamicDerivation}
    {thermodynamicDerivationObtains : ThermodynamicDerivation -> Prop}
    {transitionSourceDerivation : TransitionDerivation}
    {transitionDerivationObtains : TransitionDerivation -> Prop}
    {compositionSourceDerivation : CompositionDerivation}
    {compositionDerivationObtains : CompositionDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        neutralSourceDerivation neutralDerivationObtains
          thermodynamicSourceDerivation thermodynamicDerivationObtains
            transitionSourceDerivation transitionDerivationObtains
              compositionSourceDerivation compositionDerivationObtains) :
    compositionDerivationObtains compositionSourceDerivation :=
  sourceSensitive.2.2.2.2

theorem composed_unbinding_retains_nonvacuous_neutral_configuration
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    (composed :
      handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) :
    handoff.neutralConfiguration.NonvacuousNeutralDefectConfigurationAt :=
  composed.1

theorem composed_unbinding_retains_nonvacuous_logarithmic_thermodynamics
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    (composed :
      handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) :
    handoff.thermodynamics.NonvacuousLogarithmicDefectThermodynamicsAt :=
  composed.2.1

theorem composed_unbinding_retains_selected_defects_and_flow_handoff
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    (composed :
      handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) :
    handoff.SelectedNeutralLogarithmicUnbindingHandoffAt :=
  composed.2.2.1

theorem composed_unbinding_retains_nonvacuous_transition
    (handoff :
      NeutralLogarithmicDefectUnbindingHandoff
        Description Phase Regime NeutralDefect ThermodynamicDefect Defect
          Coupling)
    (composed :
      handoff.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) :
    handoff.transitionModel.NonvacuousDefectUnbindingTransitionAt :=
  composed.2.2.2

end NeutralLogarithmicDefectUnbindingHandoff

structure DefectUnbindingTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  theory : Theory
  model :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling

structure DefectUnbindingWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  world : World
  model :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling

inductive DefectUnbindingClaim where
  | selectedDefectUnbindingSemantics
  | selectedBoundDefectPhase
  | orderedDescriptionValid
  | orderedPhaseOccurs
  | selectedDefectPairsBound
  | orderedFugacityFlowsToZero
  | orderedRigidityPresent
  | unbindingFlowCalculation
  | unboundFugacityFlowsLarge
  | unboundStiffnessFlowsToZero
  | unbindingInterpretationBridge
  | defectUnbindingRouteApplicable
  | defectPairsUnbind
  | unboundPhaseOccurs
  | longDistanceRigidityLost
  | nonvacuousDefectUnbindingTransition
  | establishedDefectUnbindingTransition
deriving DecidableEq, Repr

structure DefectUnbindingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Coupling : Type uCoupling) where
  theoryUsesDefectUnbindingModel :
    Theory ->
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling ->
      Prop
  defectUnbindingModelRepresentsWorld :
    DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling ->
      World -> Prop
  theoryClaim :
    Theory ->
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling ->
      DefectUnbindingClaim -> Prop
  physicalClaim :
    World ->
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling ->
      DefectUnbindingClaim -> Prop

def defectUnbindingTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    {Defect : Type uDefect}
    {Coupling : Type uCoupling}
    (theory : Theory)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectUnbindingTheory
      Theory Description Phase Regime Defect Coupling :=
  ⟨theory, model⟩

def defectUnbindingWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    {Defect : Type uDefect}
    {Coupling : Type uCoupling}
    (world : World)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectUnbindingWorld
      World Description Phase Regime Defect Coupling :=
  ⟨world, model⟩

namespace DefectUnbindingTransitionContext

variable
  {Description : Type uDescription}
  {Phase : Type uPhase}
  {Regime : Type uRegime}
  {Defect : Type uDefect}
  {Coupling : Type uCoupling}
  (context :
    DefectUnbindingTransitionContext
      Description Phase Regime Defect Coupling)

def calculationModelAt
    (description : Description)
    (orderedPhase unboundPhase : Phase)
    (orderedRegime unboundRegime : Regime)
    (defect : Defect)
    (fugacity stiffness : Coupling) :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling where
  description := description
  orderedPhase := orderedPhase
  unboundPhase := unboundPhase
  orderedRegime := orderedRegime
  unboundRegime := unboundRegime
  defect := defect
  fugacity := fugacity
  stiffness := stiffness
  validity := context.validity
  phaseOccursIn := context.phaseOccursIn
  defectPairsBound := context.defectPairsBound
  couplingFlowsToZero := context.couplingFlowsToZero
  couplingFlowsLarge := context.couplingFlowsLarge
  defectPairsUnbind := context.defectPairsUnbind
  longDistanceRigidityPresent := context.longDistanceRigidityPresent
  longDistanceRigidityLost := context.longDistanceRigidityLost

def modelAt
    (description : Description)
    (orderedPhase unboundPhase : Phase)
    (orderedRegime unboundRegime : Regime)
    (defect : Defect)
    (fugacity stiffness : Coupling) :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling :=
  context.calculationModelAt
    description orderedPhase unboundPhase orderedRegime unboundRegime
      defect fugacity stiffness

/-- The unique model fixed by the context's eight selected physical objects. -/
def selectedModel :
    DefectUnbindingCalculationModel
      Description Phase Regime Defect Coupling :=
  context.calculationModelAt context.selectedDescription
    context.selectedOrderedPhase context.selectedUnboundPhase
      context.selectedOrderedRegime context.selectedUnboundRegime
        context.selectedDefect context.selectedFugacity
          context.selectedStiffness

def SelectedDefectUnbindingSemanticsAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model = context.selectedModel

def BoundDefectDataAt
    (_context :
      DefectUnbindingTransitionContext
        Description Phase Regime Defect Coupling)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model.validity.validAt model.description model.orderedRegime ∧
    model.phaseOccursIn model.orderedPhase model.orderedRegime ∧
      model.defectPairsBound
          model.defect model.orderedPhase model.orderedRegime ∧
        model.couplingFlowsToZero model.fugacity model.orderedRegime ∧
          model.longDistanceRigidityPresent
            model.orderedPhase model.orderedRegime

/-- Context-indexed compatibility proposition for paper-local setup proofs. -/
def BoundDefectPhaseAt
    (description : Description)
    (phase : Phase)
    (regime : Regime)
    (defect : Defect)
    (fugacity : Coupling) : Prop :=
  context.validity.validAt description regime ∧
    context.phaseOccursIn phase regime ∧
      context.defectPairsBound defect phase regime ∧
        context.couplingFlowsToZero fugacity regime ∧
          context.longDistanceRigidityPresent phase regime

def SelectedBoundDefectPhaseAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  context.SelectedDefectUnbindingSemanticsAt model ∧
    context.BoundDefectDataAt model

theorem selected_semantics_and_context_bound_phase_establish_model_bound_phase
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (selected : context.SelectedDefectUnbindingSemanticsAt model)
    (bound :
      context.BoundDefectPhaseAt
        model.description model.orderedPhase model.orderedRegime
          model.defect model.fugacity) :
    context.SelectedBoundDefectPhaseAt model := by
  refine ⟨selected, ?_⟩
  rw [selected] at bound ⊢
  simpa [BoundDefectDataAt, BoundDefectPhaseAt, selectedModel,
    calculationModelAt]
    using bound

theorem selected_model_bound_phase_exposes_context_bound_phase
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (bound : context.SelectedBoundDefectPhaseAt model) :
    context.BoundDefectPhaseAt
      model.description model.orderedPhase model.orderedRegime
        model.defect model.fugacity := by
  rcases bound with ⟨selected, data⟩
  rw [selected] at data ⊢
  simpa [BoundDefectDataAt, BoundDefectPhaseAt, selectedModel,
    calculationModelAt]
    using data

def UnbindingFlowCalculationAt
    (_context :
      DefectUnbindingTransitionContext
        Description Phase Regime Defect Coupling)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model.couplingFlowsLarge model.fugacity model.unboundRegime ∧
    model.couplingFlowsToZero model.stiffness model.unboundRegime

def UnbindingInterpretationBridgeAt
    (_context :
      DefectUnbindingTransitionContext
        Description Phase Regime Defect Coupling)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  model.couplingFlowsLarge model.fugacity model.unboundRegime ->
    model.couplingFlowsToZero model.stiffness model.unboundRegime ->
      model.defectPairsUnbind model.defect model.unboundRegime ∧
        model.phaseOccursIn model.unboundPhase model.unboundRegime ∧
          model.longDistanceRigidityLost
            model.unboundPhase model.unboundRegime

def DefectUnbindingRouteApplicableAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  context.SelectedBoundDefectPhaseAt model ∧
    context.UnbindingFlowCalculationAt model ∧
      context.UnbindingInterpretationBridgeAt model

def EstablishedDefectUnbindingTransitionAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  context.SelectedDefectUnbindingSemanticsAt model ∧
    model.NonvacuousDefectUnbindingTransitionAt

theorem established_transition_iff_selected_nonvacuous_semantics
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    context.EstablishedDefectUnbindingTransitionAt model ↔
      context.SelectedDefectUnbindingSemanticsAt model ∧
        model.NonvacuousDefectUnbindingTransitionAt :=
  Iff.rfl

def claimHoldsAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) :
    DefectUnbindingClaim -> Prop
  | .selectedDefectUnbindingSemantics =>
      context.SelectedDefectUnbindingSemanticsAt model
  | .selectedBoundDefectPhase =>
      context.SelectedBoundDefectPhaseAt model
  | .orderedDescriptionValid =>
      model.validity.validAt model.description model.orderedRegime
  | .orderedPhaseOccurs =>
      model.phaseOccursIn model.orderedPhase model.orderedRegime
  | .selectedDefectPairsBound =>
      model.defectPairsBound
        model.defect model.orderedPhase model.orderedRegime
  | .orderedFugacityFlowsToZero =>
      model.couplingFlowsToZero model.fugacity model.orderedRegime
  | .orderedRigidityPresent =>
      model.longDistanceRigidityPresent
        model.orderedPhase model.orderedRegime
  | .unbindingFlowCalculation =>
      context.UnbindingFlowCalculationAt model
  | .unboundFugacityFlowsLarge =>
      model.couplingFlowsLarge model.fugacity model.unboundRegime
  | .unboundStiffnessFlowsToZero =>
      model.couplingFlowsToZero model.stiffness model.unboundRegime
  | .unbindingInterpretationBridge =>
      context.UnbindingInterpretationBridgeAt model
  | .defectUnbindingRouteApplicable =>
      context.DefectUnbindingRouteApplicableAt model
  | .defectPairsUnbind =>
      model.defectPairsUnbind model.defect model.unboundRegime
  | .unboundPhaseOccurs =>
      model.phaseOccursIn model.unboundPhase model.unboundRegime
  | .longDistanceRigidityLost =>
      model.longDistanceRigidityLost model.unboundPhase model.unboundRegime
  | .nonvacuousDefectUnbindingTransition =>
      model.NonvacuousDefectUnbindingTransitionAt
  | .establishedDefectUnbindingTransition =>
      context.EstablishedDefectUnbindingTransitionAt model

/-- Compatibility name retained for paper adapters and policy audits. -/
def DefectUnbindingClaimHoldsAt
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    (claim : DefectUnbindingClaim) : Prop :=
  context.claimHoldsAt model claim

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling) :
    TheoryModelContext
      (DefectUnbindingWorld
        World Description Phase Regime Defect Coupling)
      (DefectUnbindingTheory
        Theory Description Phase Regime Defect Coupling)
      (DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
      DefectUnbindingClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedBoundDefectPhaseAt model ∧
        interpretation.theoryUsesDefectUnbindingModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedBoundDefectPhaseAt model ∧
        interpretation.defectUnbindingModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesDefectUnbindingModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.defectUnbindingModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling)
    (theory : Theory)
    (world : World)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (defectUnbindingTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (defectUnbindingWorldAt world model) ()

/-!
Ground the exact selected model with an inhabited ordered bound-defect phase,
before assuming an unbinding flow, interpretation bridge, or transition
conclusion.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling)
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (selectedSetup : context.SelectedBoundDefectPhaseAt model)
    (theoryUse :
      interpretation.theoryUsesDefectUnbindingModel theory model)
    (worldRepresentation :
      interpretation.defectUnbindingModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (defectUnbindingTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (defectUnbindingWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_bound_phase
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling}
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedBoundDefectPhaseAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedDefectUnbindingTransitionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling)
    (theory : Theory)
    (world : World)
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling) : Prop :=
  context.EstablishedDefectUnbindingTransitionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridge_make_unbinding_route_applicable
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (setup : context.SelectedBoundDefectPhaseAt model)
    (calculation : context.UnbindingFlowCalculationAt model)
    (bridge : context.UnbindingInterpretationBridgeAt model) :
    context.DefectUnbindingRouteApplicableAt model :=
  ⟨setup, calculation, bridge⟩

theorem applicable_route_establishes_defect_unbinding_transition
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (applicable : context.DefectUnbindingRouteApplicableAt model) :
    context.EstablishedDefectUnbindingTransitionAt model := by
  rcases applicable with ⟨⟨selected, bound⟩, flow, bridge⟩
  have unbound := bridge flow.1 flow.2
  exact
    ⟨selected, bound.1, bound.2.1, bound.2.2.1, bound.2.2.2.1,
      bound.2.2.2.2, flow.1, flow.2, unbound.1, unbound.2.1,
      unbound.2.2⟩

/-- Execute an applicable route directly into its inhabited physical output. -/
theorem applicable_route_exhibits_nonvacuous_defect_unbinding_transition
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (applicable : context.DefectUnbindingRouteApplicableAt model) :
    model.NonvacuousDefectUnbindingTransitionAt := by
  rcases applicable with ⟨⟨_selected, bound⟩, flow, bridge⟩
  have unbound := bridge flow.1 flow.2
  exact
    ⟨bound.1, bound.2.1, bound.2.2.1, bound.2.2.2.1,
      bound.2.2.2.2, flow.1, flow.2, unbound.1, unbound.2.1,
      unbound.2.2⟩

/-!
A realized source derivation and the complete applicable route yield the
source-sensitive mechanism directly, without consuming an established
transition or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_defect_unbinding_explanation
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.DefectUnbindingRouteApplicableAt model) :
    model.DirectSourceMechanisticDefectUnbindingExplanationAt
      sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_nonvacuous_transition_realize_source_mechanistic_explanation
      sourceDerivation derivationObtains sourceRealized
        (context
          |>.applicable_route_exhibits_nonvacuous_defect_unbinding_transition
            route)

/--
An established first-transition route exposes the realized bound-to-unbound
physics directly, rather than only an interpretation implication whose flow
premises might be absent.
-/
theorem established_transition_exhibits_nonvacuous_defect_unbinding_transition
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    model.NonvacuousDefectUnbindingTransitionAt :=
  established.2

/-- An established first-transition route realizes its defect mechanism. -/
theorem established_transition_realizes_mechanistic_explanation
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    model.DirectMechanisticDefectUnbindingExplanationAt :=
  model.nonvacuous_transition_realizes_mechanistic_explanation established.2

theorem established_transition_and_grounding_establish_grounded_transition
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling)
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedDefectUnbindingTransitionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_transition_exposes_selected_semantics
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    context.SelectedDefectUnbindingSemanticsAt model :=
  established.1

theorem established_transition_exposes_complete_setup
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    context.SelectedBoundDefectPhaseAt model := by
  rcases established.2 with
    ⟨valid, orderedPhase, bound, orderedZero, rigid, _large, _zero,
      _unbound, _unboundPhase, _lost⟩
  exact ⟨established.1, valid, orderedPhase, bound, orderedZero, rigid⟩

theorem established_transition_exposes_unbinding_flow
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    context.UnbindingFlowCalculationAt model := by
  rcases established.2 with
    ⟨_valid, _orderedPhase, _bound, _orderedZero, _rigid, large, zero,
      _unbound, _unboundPhase, _lost⟩
  exact ⟨large, zero⟩

theorem established_transition_exposes_unbinding_interpretation
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    context.UnbindingInterpretationBridgeAt model := by
  rcases established.2 with
    ⟨_valid, _orderedPhase, _bound, _orderedZero, _rigid, _large, _zero,
      unbound, unboundPhase, lost⟩
  exact fun _growth _loss => ⟨unbound, unboundPhase, lost⟩

theorem established_transition_exposes_bound_rigid_phase
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    model.defectPairsBound
        model.defect model.orderedPhase model.orderedRegime ∧
      model.couplingFlowsToZero model.fugacity model.orderedRegime ∧
        model.longDistanceRigidityPresent
          model.orderedPhase model.orderedRegime := by
  rcases established.2 with
    ⟨_valid, _orderedPhase, bound, orderedZero, rigid, _large, _zero,
      _unbound, _unboundPhase, _lost⟩
  exact ⟨bound, orderedZero, rigid⟩

theorem established_transition_exposes_unbound_nonrigid_phase
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    model.defectPairsUnbind model.defect model.unboundRegime ∧
      model.phaseOccursIn model.unboundPhase model.unboundRegime ∧
        model.longDistanceRigidityLost
          model.unboundPhase model.unboundRegime := by
  rcases established.2 with
    ⟨_valid, _orderedPhase, _bound, _orderedZero, _rigid, _large, _zero,
      unbound, unboundPhase, lost⟩
  exact ⟨unbound, unboundPhase, lost⟩

theorem established_transition_exposes_complete_route
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    context.DefectUnbindingRouteApplicableAt model :=
  ⟨context.established_transition_exposes_complete_setup established,
    context.established_transition_exposes_unbinding_flow established,
    context.established_transition_exposes_unbinding_interpretation established⟩

theorem established_transition_realizes_every_shared_claim
    (model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling)
    (established : context.EstablishedDefectUnbindingTransitionAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have setup :=
    context.established_transition_exposes_complete_setup established
  have data := setup.2
  have flow :=
    context.established_transition_exposes_unbinding_flow established
  have bridge :=
    context.established_transition_exposes_unbinding_interpretation established
  have route :=
    context.established_transition_exposes_complete_route established
  have unbound :=
    context.established_transition_exposes_unbound_nonrigid_phase established
  intro claim
  cases claim with
  | selectedDefectUnbindingSemantics => exact setup.1
  | selectedBoundDefectPhase => exact setup
  | orderedDescriptionValid => exact data.1
  | orderedPhaseOccurs => exact data.2.1
  | selectedDefectPairsBound => exact data.2.2.1
  | orderedFugacityFlowsToZero => exact data.2.2.2.1
  | orderedRigidityPresent => exact data.2.2.2.2
  | unbindingFlowCalculation => exact flow
  | unboundFugacityFlowsLarge => exact flow.1
  | unboundStiffnessFlowsToZero => exact flow.2
  | unbindingInterpretationBridge => exact bridge
  | defectUnbindingRouteApplicable => exact route
  | defectPairsUnbind => exact unbound.1
  | unboundPhaseOccurs => exact unbound.2.1
  | longDistanceRigidityLost => exact unbound.2.2
  | nonvacuousDefectUnbindingTransition =>
      exact
        context
          |>.established_transition_exhibits_nonvacuous_defect_unbinding_transition
            established
  | establishedDefectUnbindingTransition => exact established

theorem grounded_transition_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling}
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (grounded :
      context.TheoryModelGroundedDefectUnbindingTransitionAt
        interpretation theory world model) :
    context.DefectUnbindingRouteApplicableAt model :=
  context.established_transition_exposes_complete_route grounded.1

theorem grounded_transition_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling}
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (grounded :
      context.TheoryModelGroundedDefectUnbindingTransitionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_transition_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DefectUnbindingInterpretation
        Theory World Description Phase Regime Defect Coupling)
    {theory : Theory}
    {world : World}
    {model :
      DefectUnbindingCalculationModel
        Description Phase Regime Defect Coupling}
    (grounded :
      context.TheoryModelGroundedDefectUnbindingTransitionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (defectUnbindingTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (defectUnbindingWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_transition_realizes_every_shared_claim
      model grounded.1 claim
  exact ⟨grounded.2.1.2 claim modelClaim, grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

inductive TestRegime where
  | low
  | high
  | outside
deriving DecidableEq, Repr

def boundWithoutFlow :
    DefectUnbindingTransitionContext
      Unit Unit TestRegime Unit Bool where
  selectedDescription := ()
  selectedOrderedPhase := ()
  selectedUnboundPhase := ()
  selectedOrderedRegime := .low
  selectedUnboundRegime := .high
  selectedDefect := ()
  selectedFugacity := false
  selectedStiffness := false
  validity := { validAt := fun _ regime => regime = .low }
  phaseOccursIn := fun _ regime => regime = .low
  defectPairsBound := fun _ _ regime => regime = .low
  couplingFlowsToZero := fun coupling regime =>
    coupling = false ∧ regime = .low
  couplingFlowsLarge := fun _ _ => False
  defectPairsUnbind := fun _ _ => False
  longDistanceRigidityPresent := fun _ regime => regime = .low
  longDistanceRigidityLost := fun _ _ => False

def boundWithoutFlowModel :=
  boundWithoutFlow.selectedModel

theorem bound_pairs_do_not_supply_unbinding_flow_calculation :
    boundWithoutFlow.SelectedBoundDefectPhaseAt boundWithoutFlowModel ∧
      ¬boundWithoutFlow.UnbindingFlowCalculationAt
        boundWithoutFlowModel := by
  constructor
  · refine ⟨rfl, ?_⟩
    simp [BoundDefectDataAt, boundWithoutFlowModel, selectedModel,
      calculationModelAt, boundWithoutFlow]
  · simp [UnbindingFlowCalculationAt, boundWithoutFlowModel, selectedModel,
      calculationModelAt, boundWithoutFlow]

theorem implication_valued_unbinding_bridge_without_flow_is_not_applicable :
    boundWithoutFlow.UnbindingInterpretationBridgeAt
        boundWithoutFlowModel ∧
      ¬boundWithoutFlow.UnbindingFlowCalculationAt boundWithoutFlowModel ∧
      ¬boundWithoutFlow.DefectUnbindingRouteApplicableAt
        boundWithoutFlowModel := by
  refine ⟨?_, bound_pairs_do_not_supply_unbinding_flow_calculation.2, ?_⟩
  · intro growth
    exact False.elim growth
  · intro route
    exact bound_pairs_do_not_supply_unbinding_flow_calculation.2 route.2.1

theorem implication_valued_unbinding_bridge_without_flow_is_not_directly_nonvacuous :
    boundWithoutFlow.UnbindingInterpretationBridgeAt
        boundWithoutFlowModel ∧
      ¬boundWithoutFlowModel.NonvacuousDefectUnbindingTransitionAt := by
  constructor
  · exact implication_valued_unbinding_bridge_without_flow_is_not_applicable.1
  · intro direct
    rcases direct with
      ⟨_valid, _orderedPhase, _bound, _orderedZero, _rigid,
        large, zero, _unbind, _unboundPhase, _lost⟩
    exact
      implication_valued_unbinding_bridge_without_flow_is_not_applicable.2.1
        ⟨large, zero⟩

def flowWithoutBridge :
    DefectUnbindingTransitionContext
      Unit Unit TestRegime Unit Bool where
  selectedDescription := ()
  selectedOrderedPhase := ()
  selectedUnboundPhase := ()
  selectedOrderedRegime := .low
  selectedUnboundRegime := .high
  selectedDefect := ()
  selectedFugacity := true
  selectedStiffness := false
  validity := { validAt := fun _ regime => regime = .low }
  phaseOccursIn := fun _ regime => regime = .low
  defectPairsBound := fun _ _ regime => regime = .low
  couplingFlowsToZero := fun coupling regime =>
    coupling = false ∨ regime = .low
  couplingFlowsLarge := fun coupling regime =>
    coupling = true ∧ regime = .high
  defectPairsUnbind := fun _ _ => False
  longDistanceRigidityPresent := fun _ regime => regime = .low
  longDistanceRigidityLost := fun _ _ => False

def flowWithoutBridgeModel :=
  flowWithoutBridge.selectedModel

theorem fugacity_growth_and_stiffness_loss_need_an_unbinding_bridge :
    flowWithoutBridge.UnbindingFlowCalculationAt flowWithoutBridgeModel ∧
      ¬flowWithoutBridge.UnbindingInterpretationBridgeAt
        flowWithoutBridgeModel := by
  constructor
  · simp [UnbindingFlowCalculationAt, flowWithoutBridgeModel, selectedModel,
      calculationModelAt, flowWithoutBridge]
  · simp [UnbindingInterpretationBridgeAt, flowWithoutBridgeModel,
      selectedModel,
      calculationModelAt, flowWithoutBridge]

def unbindingWithoutOrderedPhase :
    DefectUnbindingTransitionContext
      Unit Unit TestRegime Unit Bool where
  selectedDescription := ()
  selectedOrderedPhase := ()
  selectedUnboundPhase := ()
  selectedOrderedRegime := .low
  selectedUnboundRegime := .high
  selectedDefect := ()
  selectedFugacity := true
  selectedStiffness := false
  validity := { validAt := fun _ regime => regime = .high }
  phaseOccursIn := fun _ regime => regime = .high
  defectPairsBound := fun _ _ _ => False
  couplingFlowsToZero := fun coupling _ => coupling = false
  couplingFlowsLarge := fun coupling _ => coupling = true
  defectPairsUnbind := fun _ regime => regime = .high
  longDistanceRigidityPresent := fun _ _ => False
  longDistanceRigidityLost := fun _ regime => regime = .high

def unbindingWithoutOrderedPhaseModel :=
  unbindingWithoutOrderedPhase.selectedModel

theorem an_unbound_phase_does_not_reconstruct_the_bound_phase :
    unbindingWithoutOrderedPhaseModel.defectPairsUnbind
        unbindingWithoutOrderedPhaseModel.defect
        unbindingWithoutOrderedPhaseModel.unboundRegime ∧
      ¬unbindingWithoutOrderedPhase.SelectedBoundDefectPhaseAt
        unbindingWithoutOrderedPhaseModel := by
  constructor
  · rfl
  · intro bound
    have invalid := bound.2.1
    simp [unbindingWithoutOrderedPhaseModel, selectedModel, calculationModelAt,
      unbindingWithoutOrderedPhase] at invalid

/--
The selected flow activity, unbinding, high-temperature phase, and rigidity
loss all obtain, but there is no ordered bound-defect organization. Terminal
outputs therefore do not manufacture the mechanism.
-/
theorem
    unbinding_flow_and_outputs_without_ordered_organization_do_not_realize_mechanistic_explanation :
    let model := unbindingWithoutOrderedPhaseModel
    let mechanism := model.toMechanisticExplanationContext
    mechanism.activityOf model.selectedDefectUnbindingFlowActivity
        model.selectedBoundDefectPairComponent model.unboundRegime ∧
      mechanism.organizationProduces model.selectedDefectPhaseOrganization
          model.selectedDefectUnbindingRigidityLossPhenomenon
            model.unboundRegime ∧
        mechanism.predictsPhenomenon
            model.selectedDefectUnbindingRigidityLossPhenomenon
              model.unboundRegime ∧
          ¬model.DirectMechanisticDefectUnbindingExplanationAt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, _organization, _componentIn, _activityOf,
        organized, _produces⟩
    have invalid :
        unbindingWithoutOrderedPhaseModel.validity.validAt
          unbindingWithoutOrderedPhaseModel.description
            unbindingWithoutOrderedPhaseModel.orderedRegime := by
      simpa [organized.1] using organized.2.2.1
    simp [unbindingWithoutOrderedPhaseModel, selectedModel, calculationModelAt,
      unbindingWithoutOrderedPhase] at invalid

def oneDefectOnly :
    DefectUnbindingTransitionContext
      Unit Unit TestRegime Bool Bool where
  selectedDescription := ()
  selectedOrderedPhase := ()
  selectedUnboundPhase := ()
  selectedOrderedRegime := .low
  selectedUnboundRegime := .high
  selectedDefect := true
  selectedFugacity := true
  selectedStiffness := false
  validity := { validAt := fun _ _ => True }
  phaseOccursIn := fun _ _ => True
  defectPairsBound := fun defect _ _ => defect = true
  couplingFlowsToZero := fun coupling _ => coupling = false
  couplingFlowsLarge := fun coupling _ => coupling = true
  defectPairsUnbind := fun defect regime =>
    defect = true ∧ regime = .high
  longDistanceRigidityPresent := fun _ regime => regime = .low
  longDistanceRigidityLost := fun _ regime => regime = .high

theorem one_defect_unbinding_does_not_establish_another_defect_transition :
    oneDefectOnly.defectPairsUnbind true .high ∧
      ¬oneDefectOnly.defectPairsUnbind false .high := by
  simp [oneDefectOnly]

def completedTechnicalContext :
    DefectUnbindingTransitionContext
      Unit Unit TestRegime Unit Bool where
  selectedDescription := ()
  selectedOrderedPhase := ()
  selectedUnboundPhase := ()
  selectedOrderedRegime := .low
  selectedUnboundRegime := .high
  selectedDefect := ()
  selectedFugacity := true
  selectedStiffness := false
  validity :=
    { validAt := fun _ regime => regime = .low ∨ regime = .high }
  phaseOccursIn := fun _ regime => regime = .low ∨ regime = .high
  defectPairsBound := fun _ _ regime => regime = .low
  couplingFlowsToZero := fun coupling regime =>
    regime = .low ∨ coupling = false
  couplingFlowsLarge := fun coupling regime =>
    coupling = true ∧ regime = .high
  defectPairsUnbind := fun _ regime => regime = .high
  longDistanceRigidityPresent := fun _ regime => regime = .low
  longDistanceRigidityLost := fun _ regime => regime = .high

def completedTechnicalModel :=
  completedTechnicalContext.selectedModel

theorem completedTechnicalResult :
    completedTechnicalContext.EstablishedDefectUnbindingTransitionAt
      completedTechnicalModel := by
  apply
    completedTechnicalContext
      |>.applicable_route_establishes_defect_unbinding_transition
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · simp [BoundDefectDataAt, completedTechnicalModel, selectedModel,
      calculationModelAt, completedTechnicalContext]
  · simp [UnbindingFlowCalculationAt, completedTechnicalModel, selectedModel,
      calculationModelAt, completedTechnicalContext]
  · intro _growth _loss
    simp [completedTechnicalModel, selectedModel, calculationModelAt,
      completedTechnicalContext]

/-!
The complete common route and its ordinary mechanism do not determine whether
Halperin-Nelson's quadratic-fugacity elastic recursion, Young's self-consistent
vector-gas derivation, or another paper-local source route obtained.
-/
theorem
    completed_defect_unbinding_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    completedTechnicalContext.EstablishedDefectUnbindingTransitionAt
        completedTechnicalModel ∧
      completedTechnicalContext.DefectUnbindingRouteApplicableAt
          completedTechnicalModel ∧
        completedTechnicalModel.DirectMechanisticDefectUnbindingExplanationAt ∧
          ¬completedTechnicalModel.DirectSourceMechanisticDefectUnbindingExplanationAt
            () (fun _ : Unit => False) := by
  have route :=
    completedTechnicalContext.established_transition_exposes_complete_route
      completedTechnicalResult
  have ordinary :=
    completedTechnicalContext.established_transition_realizes_mechanistic_explanation
      completedTechnicalResult
  refine ⟨completedTechnicalResult, route, ordinary, ?_⟩
  intro sourced
  exact
    completedTechnicalModel
      |>.source_mechanistic_defect_unbinding_explanation_exposes_derivation
        sourced

theorem established_selected_regimes_do_not_make_description_globally_valid :
    completedTechnicalContext.EstablishedDefectUnbindingTransitionAt
        completedTechnicalModel ∧
      ¬completedTechnicalModel.validity.GloballyValid
        completedTechnicalModel.description := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro global
  have outside := global TestRegime.outside
  simp [completedTechnicalModel, selectedModel, calculationModelAt,
    completedTechnicalContext] at outside

inductive TestTheory where
  | selected
deriving DecidableEq, Repr

inductive TestWorld where
  | selected
deriving DecidableEq, Repr

def theoryRejectsEstablishedTransition :
    DefectUnbindingInterpretation
      TestTheory TestWorld Unit Unit TestRegime Unit Bool where
  theoryUsesDefectUnbindingModel := fun _ _ => True
  defectUnbindingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedDefectUnbindingTransition
  physicalClaim := fun _ _ _ => True

theorem completed_transition_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedDefectUnbindingTransitionAt
        completedTechnicalModel ∧
      ¬completedTechnicalContext.TheoryModelGroundingAt
        theoryRejectsEstablishedTransition
        .selected .selected completedTechnicalModel := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      DefectUnbindingClaim.establishedDefectUnbindingTransition
      completedTechnicalResult
  exact transferred.2 rfl

def allDefectUnbindingClaimsDeclaredTrue :
    DefectUnbindingInterpretation
      TestTheory TestWorld Unit Unit TestRegime Unit Bool where
  theoryUsesDefectUnbindingModel := fun _ _ => True
  defectUnbindingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutUnbindingRoute :
    boundWithoutFlow.TheoryModelGroundingAt
      allDefectUnbindingClaimsDeclaredTrue
      .selected .selected boundWithoutFlowModel := by
  apply boundWithoutFlow.theory_model_inputs_establish_grounding
    allDefectUnbindingClaimsDeclaredTrue
  · exact bound_pairs_do_not_supply_unbinding_flow_calculation.1
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_unbinding_route :
    boundWithoutFlow.TheoryModelGroundingAt
        allDefectUnbindingClaimsDeclaredTrue
        .selected .selected boundWithoutFlowModel ∧
      ¬boundWithoutFlow.DefectUnbindingRouteApplicableAt
        boundWithoutFlowModel :=
  ⟨selectedModelGroundingWithoutUnbindingRoute,
    fun route =>
      bound_pairs_do_not_supply_unbinding_flow_calculation.2 route.2.1⟩

theorem exact_selection_without_bound_defect_phase_cannot_ground_model :
    unbindingWithoutOrderedPhase.SelectedDefectUnbindingSemanticsAt
        unbindingWithoutOrderedPhaseModel ∧
      ¬unbindingWithoutOrderedPhase.SelectedBoundDefectPhaseAt
        unbindingWithoutOrderedPhaseModel ∧
      ¬unbindingWithoutOrderedPhase.TheoryModelGroundingAt
        allDefectUnbindingClaimsDeclaredTrue
        .selected .selected unbindingWithoutOrderedPhaseModel := by
  refine ⟨rfl, an_unbound_phase_does_not_reconstruct_the_bound_phase.2, ?_⟩
  intro grounding
  exact
    an_unbound_phase_does_not_reconstruct_the_bound_phase.2
      (unbindingWithoutOrderedPhase
        |>.theory_model_grounding_exposes_selected_bound_phase grounding)

theorem inhabited_bound_phase_can_ground_without_unbinding_outputs :
    boundWithoutFlow.TheoryModelGroundingAt
        allDefectUnbindingClaimsDeclaredTrue
        .selected .selected boundWithoutFlowModel ∧
      ¬boundWithoutFlowModel.NonvacuousDefectUnbindingTransitionAt :=
  ⟨selectedModelGroundingWithoutUnbindingRoute,
    implication_valued_unbinding_bridge_without_flow_is_not_directly_nonvacuous.2⟩

theorem theory_and_world_transition_claims_do_not_reconstruct_technical_route :
    (∀ claim,
      (boundWithoutFlow.toTheoryModelContext
        allDefectUnbindingClaimsDeclaredTrue).theoryEntails
          (defectUnbindingTheoryAt TestTheory.selected boundWithoutFlowModel)
          claim () ∧
        (boundWithoutFlow.toTheoryModelContext
          allDefectUnbindingClaimsDeclaredTrue).trueIn
            (defectUnbindingWorldAt TestWorld.selected boundWithoutFlowModel)
            claim ()) ∧
      ¬boundWithoutFlow.EstablishedDefectUnbindingTransitionAt
        boundWithoutFlowModel := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact
      bound_pairs_do_not_supply_unbinding_flow_calculation.2
        (boundWithoutFlow
          |>.established_transition_exposes_unbinding_flow established)

/-! Exhaustive sensitivity audit for all eight indices and eight families. -/
def selectedDefectUnbindingSemanticsContext :
    DefectUnbindingTransitionContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedOrderedPhase := false
  selectedUnboundPhase := false
  selectedOrderedRegime := false
  selectedUnboundRegime := false
  selectedDefect := false
  selectedFugacity := false
  selectedStiffness := false
  validity := { validAt := fun _ _ => False }
  phaseOccursIn := fun _ _ => False
  defectPairsBound := fun _ _ _ => False
  couplingFlowsToZero := fun _ _ => False
  couplingFlowsLarge := fun _ _ => False
  defectPairsUnbind := fun _ _ => False
  longDistanceRigidityPresent := fun _ _ => False
  longDistanceRigidityLost := fun _ _ => False

def selectedDefectUnbindingSemanticsModel :=
  selectedDefectUnbindingSemanticsContext.selectedModel

def changedDescriptionModel :=
  { selectedDefectUnbindingSemanticsModel with description := true }

def changedOrderedPhaseModel :=
  { selectedDefectUnbindingSemanticsModel with orderedPhase := true }

def changedUnboundPhaseModel :=
  { selectedDefectUnbindingSemanticsModel with unboundPhase := true }

def changedOrderedRegimeModel :=
  { selectedDefectUnbindingSemanticsModel with orderedRegime := true }

def changedUnboundRegimeModel :=
  { selectedDefectUnbindingSemanticsModel with unboundRegime := true }

def changedDefectModel :=
  { selectedDefectUnbindingSemanticsModel with defect := true }

def changedFugacityModel :=
  { selectedDefectUnbindingSemanticsModel with fugacity := true }

def changedStiffnessModel :=
  { selectedDefectUnbindingSemanticsModel with stiffness := true }

def changedValidityModel :=
  { selectedDefectUnbindingSemanticsModel with
      validity := { validAt := fun _ _ => True } }

def changedPhaseOccurrenceModel :=
  { selectedDefectUnbindingSemanticsModel with
      phaseOccursIn := fun _ _ => True }

def changedBoundPairsModel :=
  { selectedDefectUnbindingSemanticsModel with
      defectPairsBound := fun _ _ _ => True }

def changedZeroFlowModel :=
  { selectedDefectUnbindingSemanticsModel with
      couplingFlowsToZero := fun _ _ => True }

def changedLargeFlowModel :=
  { selectedDefectUnbindingSemanticsModel with
      couplingFlowsLarge := fun _ _ => True }

def changedUnbindingModel :=
  { selectedDefectUnbindingSemanticsModel with
      defectPairsUnbind := fun _ _ => True }

def changedRigidityPresentModel :=
  { selectedDefectUnbindingSemanticsModel with
      longDistanceRigidityPresent := fun _ _ => True }

def changedRigidityLostModel :=
  { selectedDefectUnbindingSemanticsModel with
      longDistanceRigidityLost := fun _ _ => True }

theorem selected_defect_unbinding_indices_and_relations_are_not_semantically_inert :
    ((selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt
          selectedDefectUnbindingSemanticsModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedDescriptionModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedOrderedPhaseModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedUnboundPhaseModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedOrderedRegimeModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedUnboundRegimeModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedDefectModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedFugacityModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedStiffnessModel)) ∧
    (¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedValidityModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedPhaseOccurrenceModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedBoundPairsModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedZeroFlowModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedLargeFlowModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt changedUnbindingModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt
          changedRigidityPresentModel) ∧
      ¬(selectedDefectUnbindingSemanticsContext
        |>.SelectedDefectUnbindingSemanticsAt
          changedRigidityLostModel)) := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro retained
      have changed := congrArg (fun model => model.description) retained
      simp [changedDescriptionModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.orderedPhase) retained
      simp [changedOrderedPhaseModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.unboundPhase) retained
      simp [changedUnboundPhaseModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.orderedRegime) retained
      simp [changedOrderedRegimeModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.unboundRegime) retained
      simp [changedUnboundRegimeModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.defect) retained
      simp [changedDefectModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.fugacity) retained
      simp [changedFugacityModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.stiffness) retained
      simp [changedStiffnessModel, selectedDefectUnbindingSemanticsModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at changed
  · constructor
    · intro retained
      have h := congrArg
        (fun model => model.validity.validAt false false) retained
      simp [selectedDefectUnbindingSemanticsModel, changedValidityModel,
        selectedDefectUnbindingSemanticsContext, selectedModel,
        calculationModelAt] at h
    · constructor
      · intro retained
        have h := congrArg
          (fun model => model.phaseOccursIn false false) retained
        simp [selectedDefectUnbindingSemanticsModel,
          changedPhaseOccurrenceModel,
          selectedDefectUnbindingSemanticsContext, selectedModel,
          calculationModelAt] at h
      · constructor
        · intro retained
          have h := congrArg
            (fun model => model.defectPairsBound false false false) retained
          simp [selectedDefectUnbindingSemanticsModel, changedBoundPairsModel,
            selectedDefectUnbindingSemanticsContext, selectedModel,
            calculationModelAt] at h
        · constructor
          · intro retained
            have h := congrArg
              (fun model => model.couplingFlowsToZero false false) retained
            simp [selectedDefectUnbindingSemanticsModel, changedZeroFlowModel,
              selectedDefectUnbindingSemanticsContext, selectedModel,
              calculationModelAt] at h
          · constructor
            · intro retained
              have h := congrArg
                (fun model => model.couplingFlowsLarge false false) retained
              simp [selectedDefectUnbindingSemanticsModel,
                changedLargeFlowModel,
                selectedDefectUnbindingSemanticsContext, selectedModel,
                calculationModelAt] at h
            · constructor
              · intro retained
                have h := congrArg
                  (fun model => model.defectPairsUnbind false false) retained
                simp [selectedDefectUnbindingSemanticsModel,
                  changedUnbindingModel,
                  selectedDefectUnbindingSemanticsContext, selectedModel,
                  calculationModelAt] at h
              · constructor
                · intro retained
                  have h := congrArg
                    (fun model =>
                      model.longDistanceRigidityPresent false false) retained
                  simp [selectedDefectUnbindingSemanticsModel,
                    changedRigidityPresentModel,
                    selectedDefectUnbindingSemanticsContext, selectedModel,
                    calculationModelAt] at h
                · intro retained
                  have h := congrArg
                    (fun model =>
                      model.longDistanceRigidityLost false false) retained
                  simp [selectedDefectUnbindingSemanticsModel,
                    changedRigidityLostModel,
                    selectedDefectUnbindingSemanticsContext, selectedModel,
                    calculationModelAt] at h

def directDefectUnbindingContext :
    DefectUnbindingTransitionContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedOrderedPhase := false
  selectedUnboundPhase := false
  selectedOrderedRegime := false
  selectedUnboundRegime := false
  selectedDefect := false
  selectedFugacity := false
  selectedStiffness := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  phaseOccursIn := fun phase regime =>
    phase = false ∧ regime = false
  defectPairsBound := fun defect phase regime =>
    defect = false ∧ phase = false ∧ regime = false
  couplingFlowsToZero := fun coupling regime =>
    coupling = false ∧ regime = false
  couplingFlowsLarge := fun coupling regime =>
    coupling = false ∧ regime = false
  defectPairsUnbind := fun defect regime =>
    defect = false ∧ regime = false
  longDistanceRigidityPresent := fun phase regime =>
    phase = false ∧ regime = false
  longDistanceRigidityLost := fun phase regime =>
    phase = false ∧ regime = false

def directDefectUnbindingModel :
    DefectUnbindingCalculationModel Bool Bool Bool Bool Bool :=
  directDefectUnbindingContext.selectedModel

inductive DirectDefectUnbindingIndex where
  | description
  | orderedPhase
  | unboundPhase
  | orderedRegime
  | unboundRegime
  | defect
  | fugacity
  | stiffness
deriving DecidableEq, Repr

def modelWithChangedDirectDefectUnbindingIndex
    (index : DirectDefectUnbindingIndex) :
    DefectUnbindingCalculationModel Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directDefectUnbindingModel with description := true }
  | .orderedPhase => { directDefectUnbindingModel with orderedPhase := true }
  | .unboundPhase => { directDefectUnbindingModel with unboundPhase := true }
  | .orderedRegime =>
      { directDefectUnbindingModel with orderedRegime := true }
  | .unboundRegime =>
      { directDefectUnbindingModel with unboundRegime := true }
  | .defect => { directDefectUnbindingModel with defect := true }
  | .fugacity => { directDefectUnbindingModel with fugacity := true }
  | .stiffness => { directDefectUnbindingModel with stiffness := true }

inductive DirectDefectUnbindingRelation where
  | validity
  | phaseOccurrence
  | boundPairs
  | zeroFlow
  | largeFlow
  | unbinding
  | rigidityPresent
  | rigidityLost
deriving DecidableEq, Repr

def modelWithChangedDirectDefectUnbindingRelation
    (relation : DirectDefectUnbindingRelation) :
    DefectUnbindingCalculationModel Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directDefectUnbindingModel with
          validity := { validAt := fun _ _ => False } }
  | .phaseOccurrence =>
      { directDefectUnbindingModel with
          phaseOccursIn := fun _ _ => False }
  | .boundPairs =>
      { directDefectUnbindingModel with
          defectPairsBound := fun _ _ _ => False }
  | .zeroFlow =>
      { directDefectUnbindingModel with
          couplingFlowsToZero := fun _ _ => False }
  | .largeFlow =>
      { directDefectUnbindingModel with
          couplingFlowsLarge := fun _ _ => False }
  | .unbinding =>
      { directDefectUnbindingModel with
          defectPairsUnbind := fun _ _ => False }
  | .rigidityPresent =>
      { directDefectUnbindingModel with
          longDistanceRigidityPresent := fun _ _ => False }
  | .rigidityLost =>
      { directDefectUnbindingModel with
          longDistanceRigidityLost := fun _ _ => False }

theorem direct_defect_unbinding_model_exhibits_nonvacuous_transition :
    directDefectUnbindingModel.NonvacuousDefectUnbindingTransitionAt := by
  simp [
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    directDefectUnbindingModel, directDefectUnbindingContext, selectedModel,
    calculationModelAt]

theorem every_selected_defect_unbinding_index_directly_changes_nonvacuous_transition :
    ∀ index : DirectDefectUnbindingIndex,
      directDefectUnbindingModel.NonvacuousDefectUnbindingTransitionAt ∧
        ¬(modelWithChangedDirectDefectUnbindingIndex index
          |>.NonvacuousDefectUnbindingTransitionAt) := by
  intro index
  constructor
  · exact direct_defect_unbinding_model_exhibits_nonvacuous_transition
  · cases index <;>
      simp [
        DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
        modelWithChangedDirectDefectUnbindingIndex,
        directDefectUnbindingModel, directDefectUnbindingContext,
        selectedModel, calculationModelAt]

theorem every_defect_unbinding_relation_directly_changes_nonvacuous_transition :
    ∀ relation : DirectDefectUnbindingRelation,
      directDefectUnbindingModel.NonvacuousDefectUnbindingTransitionAt ∧
        ¬(modelWithChangedDirectDefectUnbindingRelation relation
          |>.NonvacuousDefectUnbindingTransitionAt) := by
  intro relation
  constructor
  · exact direct_defect_unbinding_model_exhibits_nonvacuous_transition
  · cases relation <;>
      simp [
        DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
        modelWithChangedDirectDefectUnbindingRelation,
        directDefectUnbindingModel, directDefectUnbindingContext,
        selectedModel, calculationModelAt]

theorem all_sixteen_defect_unbinding_components_directly_change_nonvacuous_transition :
    directDefectUnbindingModel.NonvacuousDefectUnbindingTransitionAt ∧
      (∀ index : DirectDefectUnbindingIndex,
        ¬(modelWithChangedDirectDefectUnbindingIndex index
          |>.NonvacuousDefectUnbindingTransitionAt)) ∧
        ∀ relation : DirectDefectUnbindingRelation,
          ¬(modelWithChangedDirectDefectUnbindingRelation relation
            |>.NonvacuousDefectUnbindingTransitionAt) := by
  constructor
  · exact direct_defect_unbinding_model_exhibits_nonvacuous_transition
  constructor
  · intro index
    exact
      (every_selected_defect_unbinding_index_directly_changes_nonvacuous_transition
        index).2
  · intro relation
    exact
      (every_defect_unbinding_relation_directly_changes_nonvacuous_transition
        relation).2

inductive PhysicalUnbindingDescription where
  | vortexFilm
  | crystalSheet
deriving DecidableEq, Repr

inductive PhysicalUnbindingPhase where
  | boundVortexPhase
  | freeVortexPhase
  | crystallineSolid
  | hexaticFluid
deriving DecidableEq, Repr

inductive PhysicalUnbindingRegime where
  | vortexLowTemperature
  | vortexHighTemperature
  | crystalLowTemperature
  | crystalHighTemperature
deriving DecidableEq, Repr

inductive PhysicalUnbindingDefect where
  | vortexAntivortexPair
  | dislocationPair
deriving DecidableEq, Repr

inductive PhysicalUnbindingCoupling where
  | vortexFugacity
  | vortexStiffness
  | dislocationFugacity
  | elasticStiffness
deriving DecidableEq, Repr

def physicalVortexUnbindingContext :
    DefectUnbindingTransitionContext
      PhysicalUnbindingDescription PhysicalUnbindingPhase
        PhysicalUnbindingRegime PhysicalUnbindingDefect
          PhysicalUnbindingCoupling where
  selectedDescription := .vortexFilm
  selectedOrderedPhase := .boundVortexPhase
  selectedUnboundPhase := .freeVortexPhase
  selectedOrderedRegime := .vortexLowTemperature
  selectedUnboundRegime := .vortexHighTemperature
  selectedDefect := .vortexAntivortexPair
  selectedFugacity := .vortexFugacity
  selectedStiffness := .vortexStiffness
  validity.validAt
    | .vortexFilm, .vortexLowTemperature => True
    | .vortexFilm, .vortexHighTemperature => True
    | .crystalSheet, .crystalLowTemperature => True
    | .crystalSheet, .crystalHighTemperature => True
    | _, _ => False
  phaseOccursIn
    | .boundVortexPhase, .vortexLowTemperature => True
    | .freeVortexPhase, .vortexHighTemperature => True
    | .crystallineSolid, .crystalLowTemperature => True
    | .hexaticFluid, .crystalHighTemperature => True
    | _, _ => False
  defectPairsBound
    | .vortexAntivortexPair, .boundVortexPhase,
        .vortexLowTemperature => True
    | .dislocationPair, .crystallineSolid,
        .crystalLowTemperature => True
    | _, _, _ => False
  couplingFlowsToZero
    | .vortexFugacity, .vortexLowTemperature => True
    | .vortexStiffness, .vortexHighTemperature => True
    | .dislocationFugacity, .crystalLowTemperature => True
    | .elasticStiffness, .crystalHighTemperature => True
    | _, _ => False
  couplingFlowsLarge
    | .vortexFugacity, .vortexHighTemperature => True
    | .dislocationFugacity, .crystalHighTemperature => True
    | _, _ => False
  defectPairsUnbind
    | .vortexAntivortexPair, .vortexHighTemperature => True
    | .dislocationPair, .crystalHighTemperature => True
    | _, _ => False
  longDistanceRigidityPresent
    | .boundVortexPhase, .vortexLowTemperature => True
    | .crystallineSolid, .crystalLowTemperature => True
    | _, _ => False
  longDistanceRigidityLost
    | .freeVortexPhase, .vortexHighTemperature => True
    | .hexaticFluid, .crystalHighTemperature => True
    | _, _ => False

def physicalVortexUnbindingModel := physicalVortexUnbindingContext.selectedModel

def physicalFugacityWithoutStiffnessFlowContext :
    DefectUnbindingTransitionContext
      PhysicalUnbindingDescription PhysicalUnbindingPhase
        PhysicalUnbindingRegime PhysicalUnbindingDefect
          PhysicalUnbindingCoupling :=
  { physicalVortexUnbindingContext with
      couplingFlowsToZero
        | .vortexFugacity, .vortexLowTemperature => True
        | .dislocationFugacity, .crystalLowTemperature => True
        | .elasticStiffness, .crystalHighTemperature => True
        | _, _ => False }

def physicalFugacityWithoutStiffnessFlowModel :=
  physicalFugacityWithoutStiffnessFlowContext.selectedModel

def physicalFlowWithoutUnbindingContext :
    DefectUnbindingTransitionContext
      PhysicalUnbindingDescription PhysicalUnbindingPhase
        PhysicalUnbindingRegime PhysicalUnbindingDefect
          PhysicalUnbindingCoupling :=
  { physicalVortexUnbindingContext with
      defectPairsUnbind
        | .dislocationPair, .crystalHighTemperature => True
        | _, _ => False }

def physicalFlowWithoutUnbindingModel :=
  physicalFlowWithoutUnbindingContext.selectedModel

def crystalDislocationUnbindingControlContext :
    DefectUnbindingTransitionContext
      PhysicalUnbindingDescription PhysicalUnbindingPhase
        PhysicalUnbindingRegime PhysicalUnbindingDefect
          PhysicalUnbindingCoupling :=
  { physicalVortexUnbindingContext with
      selectedDescription := .crystalSheet
      selectedOrderedPhase := .crystallineSolid
      selectedUnboundPhase := .hexaticFluid
      selectedOrderedRegime := .crystalLowTemperature
      selectedUnboundRegime := .crystalHighTemperature
      selectedDefect := .dislocationPair
      selectedFugacity := .dislocationFugacity
      selectedStiffness := .elasticStiffness }

def crystalDislocationUnbindingControlModel :=
  crystalDislocationUnbindingControlContext.selectedModel

theorem
    defect_unbinding_distinguishes_phases_defects_couplings_regimes_and_controls :
    physicalVortexUnbindingModel.orderedPhase ≠
        physicalVortexUnbindingModel.unboundPhase ∧
      physicalVortexUnbindingModel.orderedRegime ≠
          physicalVortexUnbindingModel.unboundRegime ∧
        physicalVortexUnbindingModel.defect ≠
            crystalDislocationUnbindingControlModel.defect ∧
          physicalVortexUnbindingModel.fugacity ≠
              physicalVortexUnbindingModel.stiffness ∧
            physicalFugacityWithoutStiffnessFlowModel.couplingFlowsLarge
                .vortexFugacity .vortexHighTemperature ∧
              ¬physicalFugacityWithoutStiffnessFlowModel.couplingFlowsToZero
                  .vortexStiffness .vortexHighTemperature ∧
                ¬physicalFugacityWithoutStiffnessFlowContext.UnbindingFlowCalculationAt
                    physicalFugacityWithoutStiffnessFlowModel ∧
                  physicalFlowWithoutUnbindingModel.couplingFlowsLarge
                      .vortexFugacity .vortexHighTemperature ∧
                    ¬physicalFlowWithoutUnbindingModel.defectPairsUnbind
                        .vortexAntivortexPair .vortexHighTemperature ∧
                      physicalVortexUnbindingContext.EstablishedDefectUnbindingTransitionAt
                          physicalVortexUnbindingModel ∧
                        crystalDislocationUnbindingControlContext.EstablishedDefectUnbindingTransitionAt
                            crystalDislocationUnbindingControlModel := by
  simp [physicalVortexUnbindingContext, physicalVortexUnbindingModel,
    physicalFugacityWithoutStiffnessFlowContext,
    physicalFugacityWithoutStiffnessFlowModel,
    physicalFlowWithoutUnbindingContext, physicalFlowWithoutUnbindingModel,
    crystalDislocationUnbindingControlContext,
    crystalDislocationUnbindingControlModel, UnbindingFlowCalculationAt,
    EstablishedDefectUnbindingTransitionAt, SelectedDefectUnbindingSemanticsAt,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalDefectUnbindingSource where
  | kosterlitzThouless1973ScalarVortex
  | halperinNelson1978TriangularMelting
  | young1979VectorCoulombGas
deriving DecidableEq, Repr

inductive PhysicalDefectChargeKind where
  | scalarIntegerVorticity
  | vectorBurgersCharge
  | orientationalDisclination
deriving DecidableEq, Repr

inductive PhysicalDefectPhaseRole where
  | boundVortexQuasiOrdered
  | freeVortexDisordered
  | triangularElasticSolid
  | intermediateHexatic
  | isotropicFluid
deriving DecidableEq, Repr

inductive PhysicalDefectCorrelationKind where
  | scalarPhaseAlgebraic
  | scalarPhaseExponential
  | translationalAlgebraic
  | translationalExponential
  | sixfoldOrientationalLongRange
  | sixfoldOrientationalAlgebraic
  | orientationalExponential
deriving DecidableEq, Repr

inductive PhysicalDefectGeometry where
  | neutralTwoDimensionalXY
  | smoothTriangularCrystal
  | triangularCrystalOnPeriodicSubstrate
  | generalizedVectorCoulombGas
  | chargedSuperconductingFilm
  | unsupportedSquareLattice
deriving DecidableEq, Repr

inductive PhysicalDefectScopeClaim where
  | scalarNeutralVortexDissociation
  | triangularDislocationHexaticTransition
  | triangularDisclinationIsotropicTransition
  | vectorBurgersDislocationScreening
  | periodicSubstrateChangesMeltingAlternatives
  | scalarAndVectorRecursionsIdentical
  | universalKosterlitzJumpAlreadyDerivedIn1973
  | everyTwoDimensionalCrystalMeltsContinuously
  | squareLatticeHasTriangularElasticRecursion
  | dislocationFlowAloneProvesDisclinationTransition
  | chargedSuperconductorHasNeutralLogarithmicBarrier
  | exactUniversalVectorCorrelationExponent
  | vacanciesAndInterstitialBulkContributionCalculated
deriving DecidableEq, Repr

structure PhysicalSourceDefectUnbindingReadout where
  source : PhysicalDefectUnbindingSource
  geometry : PhysicalDefectGeometry
  chargeKind : PhysicalDefectChargeKind
  comparisonChargeKind : PhysicalDefectChargeKind
  model :
    DefectUnbindingCalculationModel
      PhysicalUnbindingDescription PhysicalUnbindingPhase
        PhysicalUnbindingRegime PhysicalUnbindingDefect
          PhysicalUnbindingCoupling
  lowPhase : PhysicalDefectPhaseRole
  intermediatePhase : PhysicalDefectPhaseRole
  highPhase : PhysicalDefectPhaseRole
  lowPrimaryCorrelation : PhysicalDefectCorrelationKind
  lowOrientationalCorrelation : PhysicalDefectCorrelationKind
  intermediatePrimaryCorrelation : PhysicalDefectCorrelationKind
  intermediateOrientationalCorrelation : PhysicalDefectCorrelationKind
  highOrientationalCorrelation : PhysicalDefectCorrelationKind
  spatialDimension : Nat
  elementaryPositiveCharge : Int
  elementaryNegativeCharge : Int
  totalScalarCharge : Int
  vectorChargeX : Int
  vectorChargeY : Int
  opposingVectorChargeX : Int
  opposingVectorChargeY : Int
  triangularBurgersOrientationCount : Nat
  squareLatticeIndependentElasticConstantCount : Nat
  angularInteractionWeight : Real
  radialInteractionWeight : Real
  initialFugacityValue : Real
  comparisonFugacityValue : Real
  coreRadiusValue : Real
  coreEnergyValue : Real
  lowTemperatureValue : Real
  firstTransitionTemperatureValue : Real
  secondTransitionTemperatureValue : Real
  highTemperatureValue : Real
  bareStiffnessValue : Real
  screenedStiffnessValue : Real
  highTemperatureStiffnessValue : Real
  longitudinalElasticCouplingValue : Real
  transverseElasticCouplingValue : Real
  screenedLongitudinalElasticCouplingValue : Real
  screenedTransverseElasticCouplingValue : Real
  shearModulusValue : Real
  screenedShearModulusValue : Real
  bareBulkModulusValue : Real
  screenedBulkModulusValue : Real
  latticeOrientationalFold : Nat
  hexaticOrientationalExponentNumerator : Real
  criticalElasticCouplingValue : Real
  correlationExponentValue : Real
  scalarComparisonCorrelationExponentValue : Real
  normalizedLinearFugacityContributionValue : Real
  normalizedQuadraticVectorFusionContributionValue : Real
  normalizedFugacityDerivativeValue : Real
  vectorFusionQuadraticPrefactorValue : Real
  pairNeutralityRetained : Bool
  coreCutoffRetained : Bool
  dilutePairApproximationRetained : Bool
  dielectricScreeningIterationRetained : Bool
  scalarVortexRecursionSubstituted : Bool
  laterUniversalStiffnessJumpClaimed : Bool
  triangularLatticeRetained : Bool
  fullVectorBurgersOrientationRetained : Bool
  angularDislocationInteractionRetained : Bool
  dislocationPairsBoundInitially : Bool
  dislocationPairsUnbindAtFirstTransition : Bool
  freeDislocationScreeningRetained : Bool
  hexaticIntermediatePhaseRetained : Bool
  translationalOrderDestroyedAtFirstTransition : Bool
  sixfoldOrientationalOrderSurvivesFirstTransition : Bool
  disclinationPairsBoundInHexatic : Bool
  disclinationPairsUnbindAtSecondTransition : Bool
  separateDisclinationInterpretationRetained : Bool
  dislocationCalculationAloneDerivesDisclinationTransition : Bool
  orientationalOrderDestroyedAtSecondTransition : Bool
  longitudinalAndTransverseCouplingsIndependent : Bool
  vectorChargeFusionQuadraticTermRetained : Bool
  substrateBiasIncluded : Bool
  substrateDoesNotAffectPhaseDiagram : Bool
  vacancyInterstitialBulkContributionResolved : Bool
  firstOrderAlternativeExcluded : Bool
  exactUniversalCriticalExponentEstablished : Bool

noncomputable section

def physicalKosterlitzThouless1973ScalarVortexReadout :
    PhysicalSourceDefectUnbindingReadout where
  source := .kosterlitzThouless1973ScalarVortex
  geometry := .neutralTwoDimensionalXY
  chargeKind := .scalarIntegerVorticity
  comparisonChargeKind := .vectorBurgersCharge
  model := physicalVortexUnbindingModel
  lowPhase := .boundVortexQuasiOrdered
  intermediatePhase := .freeVortexDisordered
  highPhase := .freeVortexDisordered
  lowPrimaryCorrelation := .scalarPhaseAlgebraic
  lowOrientationalCorrelation := .scalarPhaseAlgebraic
  intermediatePrimaryCorrelation := .scalarPhaseExponential
  intermediateOrientationalCorrelation := .scalarPhaseExponential
  highOrientationalCorrelation := .scalarPhaseExponential
  spatialDimension := 2
  elementaryPositiveCharge := 1
  elementaryNegativeCharge := -1
  totalScalarCharge := 0
  vectorChargeX := 0
  vectorChargeY := 0
  opposingVectorChargeX := 0
  opposingVectorChargeY := 0
  triangularBurgersOrientationCount := 0
  squareLatticeIndependentElasticConstantCount := 0
  angularInteractionWeight := 0
  radialInteractionWeight := 1
  initialFugacityValue := (1 / 10 : Real)
  comparisonFugacityValue := (1 / 5 : Real)
  coreRadiusValue := 1
  coreEnergyValue := 2
  lowTemperatureValue := 1
  firstTransitionTemperatureValue := 2
  secondTransitionTemperatureValue := 0
  highTemperatureValue := 3
  bareStiffnessValue := 4
  screenedStiffnessValue := 2
  highTemperatureStiffnessValue := 0
  longitudinalElasticCouplingValue := 0
  transverseElasticCouplingValue := 0
  screenedLongitudinalElasticCouplingValue := 0
  screenedTransverseElasticCouplingValue := 0
  shearModulusValue := 0
  screenedShearModulusValue := 0
  bareBulkModulusValue := 0
  screenedBulkModulusValue := 0
  latticeOrientationalFold := 0
  hexaticOrientationalExponentNumerator := 0
  criticalElasticCouplingValue := 0
  correlationExponentValue := (1 / 2 : Real)
  scalarComparisonCorrelationExponentValue := (1 / 2 : Real)
  normalizedLinearFugacityContributionValue := (1 / 10 : Real)
  normalizedQuadraticVectorFusionContributionValue := 0
  normalizedFugacityDerivativeValue := (1 / 10 : Real)
  vectorFusionQuadraticPrefactorValue := 0
  pairNeutralityRetained := true
  coreCutoffRetained := true
  dilutePairApproximationRetained := true
  dielectricScreeningIterationRetained := true
  scalarVortexRecursionSubstituted := false
  laterUniversalStiffnessJumpClaimed := false
  triangularLatticeRetained := false
  fullVectorBurgersOrientationRetained := false
  angularDislocationInteractionRetained := false
  dislocationPairsBoundInitially := false
  dislocationPairsUnbindAtFirstTransition := false
  freeDislocationScreeningRetained := false
  hexaticIntermediatePhaseRetained := false
  translationalOrderDestroyedAtFirstTransition := false
  sixfoldOrientationalOrderSurvivesFirstTransition := false
  disclinationPairsBoundInHexatic := false
  disclinationPairsUnbindAtSecondTransition := false
  separateDisclinationInterpretationRetained := false
  dislocationCalculationAloneDerivesDisclinationTransition := false
  orientationalOrderDestroyedAtSecondTransition := false
  longitudinalAndTransverseCouplingsIndependent := false
  vectorChargeFusionQuadraticTermRetained := false
  substrateBiasIncluded := false
  substrateDoesNotAffectPhaseDiagram := false
  vacancyInterstitialBulkContributionResolved := false
  firstOrderAlternativeExcluded := false
  exactUniversalCriticalExponentEstablished := false

def physicalHalperinNelson1978TriangularMeltingReadout :
    PhysicalSourceDefectUnbindingReadout :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      source := .halperinNelson1978TriangularMelting
      geometry := .smoothTriangularCrystal
      chargeKind := .vectorBurgersCharge
      comparisonChargeKind := .orientationalDisclination
      model := crystalDislocationUnbindingControlModel
      lowPhase := .triangularElasticSolid
      intermediatePhase := .intermediateHexatic
      highPhase := .isotropicFluid
      lowPrimaryCorrelation := .translationalAlgebraic
      lowOrientationalCorrelation := .sixfoldOrientationalLongRange
      intermediatePrimaryCorrelation := .translationalExponential
      intermediateOrientationalCorrelation := .sixfoldOrientationalAlgebraic
      highOrientationalCorrelation := .orientationalExponential
      vectorChargeX := 1
      vectorChargeY := 0
      opposingVectorChargeX := -1
      opposingVectorChargeY := 0
      triangularBurgersOrientationCount := 6
      squareLatticeIndependentElasticConstantCount := 3
      angularInteractionWeight := 1
      radialInteractionWeight := 1
      secondTransitionTemperatureValue := 3
      highTemperatureValue := 4
      bareStiffnessValue := 3
      screenedStiffnessValue := 2
      longitudinalElasticCouplingValue := 3
      transverseElasticCouplingValue := 2
      screenedLongitudinalElasticCouplingValue := 2
      screenedTransverseElasticCouplingValue := 1
      shearModulusValue := 3
      screenedShearModulusValue := 0
      bareBulkModulusValue := 4
      screenedBulkModulusValue := 0
      latticeOrientationalFold := 6
      hexaticOrientationalExponentNumerator := 18
      criticalElasticCouplingValue := 16 * Real.pi
      correlationExponentValue := (44817 / 100000 : Real)
      normalizedQuadraticVectorFusionContributionValue := (1 / 20 : Real)
      normalizedFugacityDerivativeValue := (3 / 20 : Real)
      vectorFusionQuadraticPrefactorValue := 2 * Real.pi
      dielectricScreeningIterationRetained := false
      triangularLatticeRetained := true
      fullVectorBurgersOrientationRetained := true
      angularDislocationInteractionRetained := true
      dislocationPairsBoundInitially := true
      dislocationPairsUnbindAtFirstTransition := true
      freeDislocationScreeningRetained := true
      hexaticIntermediatePhaseRetained := true
      translationalOrderDestroyedAtFirstTransition := true
      sixfoldOrientationalOrderSurvivesFirstTransition := true
      disclinationPairsBoundInHexatic := true
      disclinationPairsUnbindAtSecondTransition := true
      separateDisclinationInterpretationRetained := true
      orientationalOrderDestroyedAtSecondTransition := true
      longitudinalAndTransverseCouplingsIndependent := true
      vectorChargeFusionQuadraticTermRetained := true }

def physicalYoung1979VectorCoulombGasReadout :
    PhysicalSourceDefectUnbindingReadout :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      source := .young1979VectorCoulombGas
      geometry := .generalizedVectorCoulombGas
      criticalElasticCouplingValue := 2 / Real.pi
      correlationExponentValue := (3696 / 10000 : Real)
      secondTransitionTemperatureValue := 0
      highTemperatureValue := 3
      screenedShearModulusValue := 2
      screenedBulkModulusValue := 3
      disclinationPairsBoundInHexatic := false
      disclinationPairsUnbindAtSecondTransition := false
      separateDisclinationInterpretationRetained := false
      orientationalOrderDestroyedAtSecondTransition := false }

def PhysicalKTScalarVortexDielectricAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  readout.source = .kosterlitzThouless1973ScalarVortex ∧
    readout.geometry = .neutralTwoDimensionalXY ∧
      readout.chargeKind = .scalarIntegerVorticity ∧
        readout.comparisonChargeKind = .vectorBurgersCharge ∧
          readout.model.NonvacuousDefectUnbindingTransitionAt ∧
            readout.model.defect = .vortexAntivortexPair ∧
              readout.lowPhase = .boundVortexQuasiOrdered ∧
                readout.highPhase = .freeVortexDisordered ∧
                  readout.lowPrimaryCorrelation = .scalarPhaseAlgebraic ∧
                    readout.intermediatePrimaryCorrelation =
                        .scalarPhaseExponential ∧
                      readout.spatialDimension = 2 ∧
                        readout.elementaryPositiveCharge = 1 ∧
                          readout.elementaryNegativeCharge = -1 ∧
                            readout.totalScalarCharge =
                                readout.elementaryPositiveCharge +
                                  readout.elementaryNegativeCharge ∧
                              0 < readout.coreRadiusValue ∧
                                0 < readout.coreEnergyValue ∧
                                  0 < readout.initialFugacityValue ∧
                                    readout.initialFugacityValue <
                                        readout.comparisonFugacityValue ∧
                                      readout.lowTemperatureValue <
                                          readout.firstTransitionTemperatureValue ∧
                                        0 < readout.screenedStiffnessValue ∧
                                          readout.screenedStiffnessValue <
                                              readout.bareStiffnessValue ∧
                                            readout.highTemperatureStiffnessValue = 0 ∧
                                              readout.pairNeutralityRetained = true ∧
                                                readout.coreCutoffRetained = true ∧
                                                  readout.dilutePairApproximationRetained = true ∧
                                                    readout.dielectricScreeningIterationRetained = true ∧
                                                      readout.scalarVortexRecursionSubstituted = false ∧
                                                        readout.laterUniversalStiffnessJumpClaimed = false

def PhysicalHNTriangularDislocationHexaticAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  readout.source = .halperinNelson1978TriangularMelting ∧
    readout.geometry = .smoothTriangularCrystal ∧
      readout.chargeKind = .vectorBurgersCharge ∧
        readout.model.NonvacuousDefectUnbindingTransitionAt ∧
          readout.model.defect = .dislocationPair ∧
            readout.lowPhase = .triangularElasticSolid ∧
              readout.intermediatePhase = .intermediateHexatic ∧
                readout.lowPrimaryCorrelation = .translationalAlgebraic ∧
                  readout.lowOrientationalCorrelation =
                      .sixfoldOrientationalLongRange ∧
                    readout.intermediatePrimaryCorrelation =
                        .translationalExponential ∧
                      readout.intermediateOrientationalCorrelation =
                          .sixfoldOrientationalAlgebraic ∧
                        readout.spatialDimension = 2 ∧
                          readout.triangularBurgersOrientationCount = 6 ∧
                            readout.vectorChargeX +
                                readout.opposingVectorChargeX = 0 ∧
                              readout.vectorChargeY +
                                  readout.opposingVectorChargeY = 0 ∧
                                0 < readout.angularInteractionWeight ∧
                                  readout.angularInteractionWeight =
                                      readout.radialInteractionWeight ∧
                                    readout.lowTemperatureValue <
                                        readout.firstTransitionTemperatureValue ∧
                                      readout.latticeOrientationalFold = 6 ∧
                                        readout.hexaticOrientationalExponentNumerator = 18 ∧
                                          readout.criticalElasticCouplingValue =
                                              16 * Real.pi ∧
                                            readout.correlationExponentValue =
                                                (44817 / 100000 : Real) ∧
                                              readout.pairNeutralityRetained = true ∧
                                                readout.coreCutoffRetained = true ∧
                                                  readout.dilutePairApproximationRetained = true ∧
                                                    readout.triangularLatticeRetained = true ∧
                                                      readout.fullVectorBurgersOrientationRetained = true ∧
                                                        readout.angularDislocationInteractionRetained = true ∧
                                                          readout.dislocationPairsBoundInitially = true ∧
                                                            readout.dislocationPairsUnbindAtFirstTransition = true ∧
                                                              readout.freeDislocationScreeningRetained = true ∧
                                                                readout.hexaticIntermediatePhaseRetained = true ∧
                                                                  readout.translationalOrderDestroyedAtFirstTransition = true ∧
                                                                    readout.sixfoldOrientationalOrderSurvivesFirstTransition = true ∧
                                                                      readout.screenedShearModulusValue = 0 ∧
                                                                        readout.firstOrderAlternativeExcluded = false

def PhysicalHNDisclinationIsotropicAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  PhysicalHNTriangularDislocationHexaticAt readout ∧
    readout.comparisonChargeKind = .orientationalDisclination ∧
      readout.highPhase = .isotropicFluid ∧
        readout.highOrientationalCorrelation = .orientationalExponential ∧
          readout.firstTransitionTemperatureValue <
              readout.secondTransitionTemperatureValue ∧
            readout.secondTransitionTemperatureValue <
                readout.highTemperatureValue ∧
              readout.disclinationPairsBoundInHexatic = true ∧
                readout.disclinationPairsUnbindAtSecondTransition = true ∧
                  readout.separateDisclinationInterpretationRetained = true ∧
                    readout.dislocationCalculationAloneDerivesDisclinationTransition = false ∧
                      readout.orientationalOrderDestroyedAtSecondTransition = true

def PhysicalHNPeriodicSubstrateQualificationAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  readout.source = .halperinNelson1978TriangularMelting ∧
    readout.geometry = .triangularCrystalOnPeriodicSubstrate ∧
      readout.model.NonvacuousDefectUnbindingTransitionAt ∧
        readout.triangularLatticeRetained = true ∧
          readout.substrateBiasIncluded = true ∧
            readout.substrateDoesNotAffectPhaseDiagram = false ∧
              readout.firstOrderAlternativeExcluded = false

def PhysicalYoungVectorCoulombScreeningAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  readout.source = .young1979VectorCoulombGas ∧
    readout.geometry = .generalizedVectorCoulombGas ∧
      readout.chargeKind = .vectorBurgersCharge ∧
        readout.model.NonvacuousDefectUnbindingTransitionAt ∧
          readout.model.defect = .dislocationPair ∧
            readout.lowPhase = .triangularElasticSolid ∧
              readout.intermediatePhase = .intermediateHexatic ∧
                readout.spatialDimension = 2 ∧
                  readout.triangularBurgersOrientationCount = 6 ∧
                    readout.squareLatticeIndependentElasticConstantCount = 3 ∧
                      readout.vectorChargeX +
                          readout.opposingVectorChargeX = 0 ∧
                        readout.vectorChargeY +
                            readout.opposingVectorChargeY = 0 ∧
                          0 < readout.angularInteractionWeight ∧
                            readout.angularInteractionWeight =
                                readout.radialInteractionWeight ∧
                              0 < readout.screenedLongitudinalElasticCouplingValue ∧
                                readout.screenedLongitudinalElasticCouplingValue <
                                    readout.longitudinalElasticCouplingValue ∧
                                  0 < readout.screenedTransverseElasticCouplingValue ∧
                                    readout.screenedTransverseElasticCouplingValue <
                                        readout.transverseElasticCouplingValue ∧
                                      0 < readout.screenedShearModulusValue ∧
                                        readout.screenedShearModulusValue <
                                            readout.shearModulusValue ∧
                                          0 < readout.screenedBulkModulusValue ∧
                                            readout.screenedBulkModulusValue <
                                                readout.bareBulkModulusValue ∧
                                              readout.criticalElasticCouplingValue =
                                                  2 / Real.pi ∧
                                                readout.correlationExponentValue =
                                                    (3696 / 10000 : Real) ∧
                                                  readout.scalarComparisonCorrelationExponentValue =
                                                      (1 / 2 : Real) ∧
                                                    readout.pairNeutralityRetained = true ∧
                                                      readout.coreCutoffRetained = true ∧
                                                        readout.dilutePairApproximationRetained = true ∧
                                                          readout.triangularLatticeRetained = true ∧
                                                            readout.fullVectorBurgersOrientationRetained = true ∧
                                                              readout.angularDislocationInteractionRetained = true ∧
                                                                readout.longitudinalAndTransverseCouplingsIndependent = true ∧
                                                                  readout.vacancyInterstitialBulkContributionResolved = false ∧
                                                                    readout.dislocationCalculationAloneDerivesDisclinationTransition = false ∧
                                                                      readout.exactUniversalCriticalExponentEstablished = false

def PhysicalYoungVectorChargeFusionAt
    (readout : PhysicalSourceDefectUnbindingReadout) : Prop :=
  PhysicalYoungVectorCoulombScreeningAt readout ∧
    0 < readout.normalizedLinearFugacityContributionValue ∧
      0 < readout.normalizedQuadraticVectorFusionContributionValue ∧
        readout.normalizedFugacityDerivativeValue =
          readout.normalizedLinearFugacityContributionValue +
            readout.normalizedQuadraticVectorFusionContributionValue ∧
          readout.vectorFusionQuadraticPrefactorValue = 2 * Real.pi ∧
            readout.vectorChargeFusionQuadraticTermRetained = true ∧
              readout.scalarVortexRecursionSubstituted = false

def physicalKTScalarChargeNeutralityErasedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      totalScalarCharge := 1 }

def physicalKTCoreCutoffErasedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      coreCutoffRetained := false }

def physicalKTDilutePairApproximationErasedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      dilutePairApproximationRetained := false }

def physicalKTDielectricIterationErasedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      dielectricScreeningIterationRetained := false }

def physicalKTLaterUniversalJumpClaimedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      laterUniversalStiffnessJumpClaimed := true }

def physicalKTChargedSuperconductorConflatedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      geometry := .chargedSuperconductingFilm }

def physicalKTVectorBurgersChargeConflatedControl :=
  { physicalKosterlitzThouless1973ScalarVortexReadout with
      chargeKind := .vectorBurgersCharge }

def physicalHNSquareLatticeSubstitutedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      geometry := .unsupportedSquareLattice }

def physicalHNVectorBurgersOrientationsCollapsedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      triangularBurgersOrientationCount := 2 }

def physicalHNAngularElasticInteractionErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      angularInteractionWeight := 0 }

def physicalHNHexaticPhaseErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      intermediatePhase := .isotropicFluid
      hexaticIntermediatePhaseRetained := false }

def physicalHNTranslationalDecayErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      intermediatePrimaryCorrelation := .translationalAlgebraic }

def physicalHNOrientationalOrderDestroyedEarlyControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      intermediateOrientationalCorrelation := .orientationalExponential }

def physicalHNShearRigidityRetainedAfterMeltingControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      screenedShearModulusValue := 1 }

def physicalHNCriticalElasticNormalizationErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      criticalElasticCouplingValue := 2 * Real.pi }

def physicalHNDisclinationTransitionErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      disclinationPairsUnbindAtSecondTransition := false }

def physicalHNDisclinationBridgeErasedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      separateDisclinationInterpretationRetained := false }

def physicalHNDislocationAndDisclinationConflatedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      secondTransitionTemperatureValue := 2 }

def physicalHNFirstOrderAlternativeExcludedControl :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      firstOrderAlternativeExcluded := true }

def physicalHNPeriodicSubstrateReadout :=
  { physicalHalperinNelson1978TriangularMeltingReadout with
      geometry := .triangularCrystalOnPeriodicSubstrate
      substrateBiasIncluded := true }

def physicalHNPeriodicSubstrateIgnoredControl :=
  { physicalHNPeriodicSubstrateReadout with
      substrateDoesNotAffectPhaseDiagram := true }

def physicalYoungVectorChargesCollapsedToScalarsControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      chargeKind := .scalarIntegerVorticity }

def physicalYoungSixBurgersOrientationsErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      triangularBurgersOrientationCount := 2 }

def physicalYoungAngularInteractionErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      angularInteractionWeight := 0 }

def physicalYoungLongitudinalScreeningErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      screenedLongitudinalElasticCouplingValue := 3 }

def physicalYoungTransverseScreeningErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      screenedTransverseElasticCouplingValue := 2 }

def physicalYoungBulkScreeningErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      screenedBulkModulusValue := 4 }

def physicalYoungVectorFusionErasedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      normalizedQuadraticVectorFusionContributionValue := 0
      vectorChargeFusionQuadraticTermRetained := false }

def physicalYoungScalarRecursionSubstitutedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      scalarVortexRecursionSubstituted := true }

def physicalYoungScalarExponentSubstitutedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      correlationExponentValue := (1 / 2 : Real) }

def physicalYoungExactUniversalExponentClaimedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      exactUniversalCriticalExponentEstablished := true }

def physicalYoungVacancyBulkCalculationClaimedControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      vacancyInterstitialBulkContributionResolved := true }

def physicalYoungDisclinationDerivedFromDislocationsControl :=
  { physicalYoung1979VectorCoulombGasReadout with
      dislocationCalculationAloneDerivesDisclinationTransition := true }

def physicalDefectUnbindingPossibility :
    PossibilityStatusContext
      PhysicalDefectScopeClaim PhysicalDefectUnbindingSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .universalKosterlitzJumpAlreadyDerivedIn1973,
        .kosterlitzThouless1973ScalarVortex => True
    | .everyTwoDimensionalCrystalMeltsContinuously,
        .halperinNelson1978TriangularMelting => True
    | .squareLatticeHasTriangularElasticRecursion,
        .young1979VectorCoulombGas => True
    | .triangularDisclinationIsotropicTransition,
        .young1979VectorCoulombGas => True
    | .vacanciesAndInterstitialBulkContributionCalculated,
        .young1979VectorCoulombGas => True
    | .exactUniversalVectorCorrelationExponent,
        .young1979VectorCoulombGas => True
    | _, _ => False

def physicalDefectUnbindingEstablishment :
    EstablishmentStatusContext
      PhysicalDefectScopeClaim PhysicalDefectUnbindingSource where
  establishedAt claim source :=
    match claim, source with
    | .scalarNeutralVortexDissociation,
        .kosterlitzThouless1973ScalarVortex => True
    | .triangularDislocationHexaticTransition,
        .halperinNelson1978TriangularMelting => True
    | .triangularDisclinationIsotropicTransition,
        .halperinNelson1978TriangularMelting => True
    | .vectorBurgersDislocationScreening,
        .halperinNelson1978TriangularMelting => True
    | .vectorBurgersDislocationScreening,
        .young1979VectorCoulombGas => True
    | .periodicSubstrateChangesMeltingAlternatives,
        .halperinNelson1978TriangularMelting => True
    | _, _ => False

theorem physical_kt_scalar_vortex_dielectric_route_is_nonvacuous :
    PhysicalKTScalarVortexDielectricAt
        physicalKosterlitzThouless1973ScalarVortexReadout ∧
      physicalKosterlitzThouless1973ScalarVortexReadout.totalScalarCharge = 0 := by
  norm_num [PhysicalKTScalarVortexDielectricAt,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    physicalVortexUnbindingModel, physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem physical_hn_triangular_dislocation_hexatic_route_is_nonvacuous :
    PhysicalHNTriangularDislocationHexaticAt
        physicalHalperinNelson1978TriangularMeltingReadout ∧
      physicalHalperinNelson1978TriangularMeltingReadout.triangularBurgersOrientationCount =
        6 := by
  norm_num [PhysicalHNTriangularDislocationHexaticAt,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem physical_hn_independent_disclination_transition_is_nonvacuous :
    PhysicalHNDisclinationIsotropicAt
        physicalHalperinNelson1978TriangularMeltingReadout ∧
      physicalHalperinNelson1978TriangularMeltingReadout.secondTransitionTemperatureValue =
        3 := by
  norm_num [PhysicalHNDisclinationIsotropicAt,
    PhysicalHNTriangularDislocationHexaticAt,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem physical_young_vector_coulomb_screening_is_nonvacuous :
    PhysicalYoungVectorCoulombScreeningAt
        physicalYoung1979VectorCoulombGasReadout ∧
      physicalYoung1979VectorCoulombGasReadout.correlationExponentValue =
        (3696 / 10000 : Real) := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem physical_young_vector_charge_fusion_is_nonvacuous :
    PhysicalYoungVectorChargeFusionAt
        physicalYoung1979VectorCoulombGasReadout ∧
      physicalYoung1979VectorCoulombGasReadout.normalizedQuadraticVectorFusionContributionValue =
          (1 / 20 : Real) := by
  norm_num [PhysicalYoungVectorChargeFusionAt,
    PhysicalYoungVectorCoulombScreeningAt,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem kt_scalar_neutrality_core_cutoff_and_dilute_pairs_are_independent :
    physicalKosterlitzThouless1973ScalarVortexReadout.elementaryPositiveCharge = 1 ∧
      physicalKosterlitzThouless1973ScalarVortexReadout.elementaryNegativeCharge = -1 ∧
        ¬PhysicalKTScalarVortexDielectricAt
            physicalKTScalarChargeNeutralityErasedControl ∧
          ¬PhysicalKTScalarVortexDielectricAt physicalKTCoreCutoffErasedControl ∧
            ¬PhysicalKTScalarVortexDielectricAt
              physicalKTDilutePairApproximationErasedControl := by
  norm_num [PhysicalKTScalarVortexDielectricAt,
    physicalKTScalarChargeNeutralityErasedControl,
    physicalKTCoreCutoffErasedControl,
    physicalKTDilutePairApproximationErasedControl,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem kt_iterated_dielectric_screening_does_not_derive_later_universal_jump :
    physicalKosterlitzThouless1973ScalarVortexReadout.dielectricScreeningIterationRetained =
        true ∧
      physicalKosterlitzThouless1973ScalarVortexReadout.laterUniversalStiffnessJumpClaimed =
          false ∧
        ¬PhysicalKTScalarVortexDielectricAt
            physicalKTDielectricIterationErasedControl ∧
          ¬PhysicalKTScalarVortexDielectricAt
            physicalKTLaterUniversalJumpClaimedControl := by
  norm_num [PhysicalKTScalarVortexDielectricAt,
    physicalKTDielectricIterationErasedControl,
    physicalKTLaterUniversalJumpClaimedControl,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem kt_neutral_vortices_are_not_charged_films_or_burgers_vectors :
    ¬PhysicalKTScalarVortexDielectricAt
        physicalKTChargedSuperconductorConflatedControl ∧
      ¬PhysicalKTScalarVortexDielectricAt
        physicalKTVectorBurgersChargeConflatedControl := by
  simp [PhysicalKTScalarVortexDielectricAt,
    physicalKTChargedSuperconductorConflatedControl,
    physicalKTVectorBurgersChargeConflatedControl,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem hn_triangular_dislocations_keep_six_vector_orientations_and_angular_force :
    physicalHalperinNelson1978TriangularMeltingReadout.triangularBurgersOrientationCount =
        6 ∧
      physicalHalperinNelson1978TriangularMeltingReadout.angularInteractionWeight =
        physicalHalperinNelson1978TriangularMeltingReadout.radialInteractionWeight ∧
        ¬PhysicalHNTriangularDislocationHexaticAt
            physicalHNSquareLatticeSubstitutedControl ∧
          ¬PhysicalHNTriangularDislocationHexaticAt
              physicalHNVectorBurgersOrientationsCollapsedControl ∧
            ¬PhysicalHNTriangularDislocationHexaticAt
              physicalHNAngularElasticInteractionErasedControl := by
  norm_num [PhysicalHNTriangularDislocationHexaticAt,
    physicalHNSquareLatticeSubstitutedControl,
    physicalHNVectorBurgersOrientationsCollapsedControl,
    physicalHNAngularElasticInteractionErasedControl,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]
  simp

theorem hn_hexatic_loses_translation_while_sixfold_orientation_survives :
    physicalHalperinNelson1978TriangularMeltingReadout.intermediatePrimaryCorrelation =
        .translationalExponential ∧
      physicalHalperinNelson1978TriangularMeltingReadout.intermediateOrientationalCorrelation =
        .sixfoldOrientationalAlgebraic ∧
        ¬PhysicalHNTriangularDislocationHexaticAt
            physicalHNHexaticPhaseErasedControl ∧
          ¬PhysicalHNTriangularDislocationHexaticAt
              physicalHNTranslationalDecayErasedControl ∧
            ¬PhysicalHNTriangularDislocationHexaticAt
              physicalHNOrientationalOrderDestroyedEarlyControl := by
  norm_num [PhysicalHNTriangularDislocationHexaticAt,
    physicalHNHexaticPhaseErasedControl,
    physicalHNTranslationalDecayErasedControl,
    physicalHNOrientationalOrderDestroyedEarlyControl,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]
  simp

theorem hn_melting_loses_shear_and_retains_original_sixteen_pi_threshold :
    physicalHalperinNelson1978TriangularMeltingReadout.screenedShearModulusValue =
        0 ∧
      physicalHalperinNelson1978TriangularMeltingReadout.criticalElasticCouplingValue =
          16 * Real.pi ∧
        ¬PhysicalHNTriangularDislocationHexaticAt
            physicalHNShearRigidityRetainedAfterMeltingControl ∧
          ¬PhysicalHNTriangularDislocationHexaticAt
            physicalHNCriticalElasticNormalizationErasedControl := by
  norm_num [PhysicalHNTriangularDislocationHexaticAt,
    physicalHNShearRigidityRetainedAfterMeltingControl,
    physicalHNCriticalElasticNormalizationErasedControl,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    Real.pi_ne_zero]

theorem hn_dislocation_transition_does_not_supply_separate_disclination_bridge :
    PhysicalHNTriangularDislocationHexaticAt
        physicalHNDisclinationBridgeErasedControl ∧
      ¬PhysicalHNDisclinationIsotropicAt
          physicalHNDisclinationBridgeErasedControl ∧
        ¬PhysicalHNDisclinationIsotropicAt
            physicalHNDisclinationTransitionErasedControl ∧
          ¬PhysicalHNDisclinationIsotropicAt
            physicalHNDislocationAndDisclinationConflatedControl := by
  norm_num [PhysicalHNDisclinationIsotropicAt,
    PhysicalHNTriangularDislocationHexaticAt,
    physicalHNDisclinationBridgeErasedControl,
    physicalHNDisclinationTransitionErasedControl,
    physicalHNDislocationAndDisclinationConflatedControl,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]

theorem hn_periodic_substrate_and_first_order_alternative_remain_distinct :
    PhysicalHNPeriodicSubstrateQualificationAt physicalHNPeriodicSubstrateReadout ∧
      ¬PhysicalHNTriangularDislocationHexaticAt
          physicalHNPeriodicSubstrateReadout ∧
        ¬PhysicalHNPeriodicSubstrateQualificationAt
            physicalHNPeriodicSubstrateIgnoredControl ∧
          ¬PhysicalHNTriangularDislocationHexaticAt
            physicalHNFirstOrderAlternativeExcludedControl := by
  norm_num [PhysicalHNPeriodicSubstrateQualificationAt,
    PhysicalHNTriangularDislocationHexaticAt,
    physicalHNPeriodicSubstrateReadout,
    physicalHNPeriodicSubstrateIgnoredControl,
    physicalHNFirstOrderAlternativeExcludedControl,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext,
    DefectUnbindingCalculationModel.NonvacuousDefectUnbindingTransitionAt,
    selectedModel, calculationModelAt]
  simp

theorem young_vector_charge_and_full_triangular_orientations_are_independent :
    physicalYoung1979VectorCoulombGasReadout.triangularBurgersOrientationCount = 6 ∧
      physicalYoung1979VectorCoulombGasReadout.squareLatticeIndependentElasticConstantCount =
          3 ∧
        ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungVectorChargesCollapsedToScalarsControl ∧
          ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungSixBurgersOrientationsErasedControl := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungVectorChargesCollapsedToScalarsControl,
    physicalYoungSixBurgersOrientationsErasedControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]
  simp

theorem young_radial_angular_longitudinal_and_transverse_screening_are_distinct :
    physicalYoung1979VectorCoulombGasReadout.angularInteractionWeight =
        physicalYoung1979VectorCoulombGasReadout.radialInteractionWeight ∧
      physicalYoung1979VectorCoulombGasReadout.screenedLongitudinalElasticCouplingValue <
        physicalYoung1979VectorCoulombGasReadout.longitudinalElasticCouplingValue ∧
        physicalYoung1979VectorCoulombGasReadout.screenedTransverseElasticCouplingValue <
          physicalYoung1979VectorCoulombGasReadout.transverseElasticCouplingValue ∧
          ¬PhysicalYoungVectorCoulombScreeningAt
              physicalYoungAngularInteractionErasedControl ∧
            ¬PhysicalYoungVectorCoulombScreeningAt
                physicalYoungLongitudinalScreeningErasedControl ∧
              ¬PhysicalYoungVectorCoulombScreeningAt
                physicalYoungTransverseScreeningErasedControl := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungAngularInteractionErasedControl,
    physicalYoungLongitudinalScreeningErasedControl,
    physicalYoungTransverseScreeningErasedControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem young_vector_fusion_adds_a_quadratic_fugacity_term :
    physicalYoung1979VectorCoulombGasReadout.normalizedLinearFugacityContributionValue =
        (1 / 10 : Real) ∧
      physicalYoung1979VectorCoulombGasReadout.normalizedQuadraticVectorFusionContributionValue =
        (1 / 20 : Real) ∧
        physicalYoung1979VectorCoulombGasReadout.normalizedFugacityDerivativeValue =
            (3 / 20 : Real) ∧
          ¬PhysicalYoungVectorChargeFusionAt
              physicalYoungVectorFusionErasedControl ∧
            ¬PhysicalYoungVectorChargeFusionAt
              physicalYoungScalarRecursionSubstitutedControl := by
  norm_num [PhysicalYoungVectorChargeFusionAt,
    PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungVectorFusionErasedControl,
    physicalYoungScalarRecursionSubstitutedControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem young_physical_exponent_is_not_scalar_half_or_exact_universal_number :
    physicalYoung1979VectorCoulombGasReadout.correlationExponentValue =
        (3696 / 10000 : Real) ∧
      physicalYoung1979VectorCoulombGasReadout.correlationExponentValue ≠
        physicalYoung1979VectorCoulombGasReadout.scalarComparisonCorrelationExponentValue ∧
        ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungScalarExponentSubstitutedControl ∧
          ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungExactUniversalExponentClaimedControl := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungScalarExponentSubstitutedControl,
    physicalYoungExactUniversalExponentClaimedControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem young_elastic_bulk_screening_does_not_compute_vacancy_contribution :
    physicalYoung1979VectorCoulombGasReadout.screenedBulkModulusValue <
        physicalYoung1979VectorCoulombGasReadout.bareBulkModulusValue ∧
      physicalYoung1979VectorCoulombGasReadout.vacancyInterstitialBulkContributionResolved =
          false ∧
        ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungBulkScreeningErasedControl ∧
          ¬PhysicalYoungVectorCoulombScreeningAt
            physicalYoungVacancyBulkCalculationClaimedControl := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungBulkScreeningErasedControl,
    physicalYoungVacancyBulkCalculationClaimedControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem young_dislocation_screening_does_not_derive_disclination_transition :
    physicalYoung1979VectorCoulombGasReadout.disclinationPairsUnbindAtSecondTransition =
        false ∧
      physicalYoung1979VectorCoulombGasReadout.dislocationCalculationAloneDerivesDisclinationTransition =
          false ∧
        ¬PhysicalYoungVectorCoulombScreeningAt
          physicalYoungDisclinationDerivedFromDislocationsControl := by
  norm_num [PhysicalYoungVectorCoulombScreeningAt,
    physicalYoungDisclinationDerivedFromDislocationsControl,
    physicalYoung1979VectorCoulombGasReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalKosterlitzThouless1973ScalarVortexReadout]

theorem scalar_vortex_triangular_hexatic_and_vector_gas_are_distinct_routes :
    physicalKosterlitzThouless1973ScalarVortexReadout.source ≠
        physicalHalperinNelson1978TriangularMeltingReadout.source ∧
      physicalHalperinNelson1978TriangularMeltingReadout.source ≠
          physicalYoung1979VectorCoulombGasReadout.source ∧
        physicalKosterlitzThouless1973ScalarVortexReadout.chargeKind ≠
            physicalYoung1979VectorCoulombGasReadout.chargeKind ∧
          physicalKosterlitzThouless1973ScalarVortexReadout.model.defect ≠
            physicalYoung1979VectorCoulombGasReadout.model.defect := by
  simp [physicalKosterlitzThouless1973ScalarVortexReadout,
    physicalHalperinNelson1978TriangularMeltingReadout,
    physicalYoung1979VectorCoulombGasReadout,
    physicalVortexUnbindingModel,
    crystalDislocationUnbindingControlModel,
    crystalDislocationUnbindingControlContext,
    physicalVortexUnbindingContext, selectedModel, calculationModelAt]

theorem defect_unbinding_source_overclaims_remain_epistemically_open :
    physicalDefectUnbindingPossibility.TentativeAt
        physicalDefectUnbindingEstablishment
        .universalKosterlitzJumpAlreadyDerivedIn1973
          .kosterlitzThouless1973ScalarVortex ∧
      physicalDefectUnbindingPossibility.TentativeAt
          physicalDefectUnbindingEstablishment
          .everyTwoDimensionalCrystalMeltsContinuously
            .halperinNelson1978TriangularMelting ∧
        physicalDefectUnbindingPossibility.TentativeAt
            physicalDefectUnbindingEstablishment
            .squareLatticeHasTriangularElasticRecursion
              .young1979VectorCoulombGas ∧
          physicalDefectUnbindingPossibility.TentativeAt
              physicalDefectUnbindingEstablishment
              .triangularDisclinationIsotropicTransition
                .young1979VectorCoulombGas ∧
            physicalDefectUnbindingPossibility.TentativeAt
                physicalDefectUnbindingEstablishment
                .vacanciesAndInterstitialBulkContributionCalculated
                  .young1979VectorCoulombGas ∧
              ¬physicalDefectUnbindingEstablishment.establishedAt
                  .scalarAndVectorRecursionsIdentical
                    .young1979VectorCoulombGas := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalDefectUnbindingPossibility,
    physicalDefectUnbindingEstablishment]

theorem defect_unbinding_distinguishes_vortices_burgers_hexatics_disclinations_and_source_scope :
    PhysicalKTScalarVortexDielectricAt
        physicalKosterlitzThouless1973ScalarVortexReadout ∧
      PhysicalHNTriangularDislocationHexaticAt
          physicalHalperinNelson1978TriangularMeltingReadout ∧
        PhysicalHNDisclinationIsotropicAt
            physicalHalperinNelson1978TriangularMeltingReadout ∧
          PhysicalYoungVectorChargeFusionAt
              physicalYoung1979VectorCoulombGasReadout ∧
            physicalHalperinNelson1978TriangularMeltingReadout.firstTransitionTemperatureValue <
              physicalHalperinNelson1978TriangularMeltingReadout.secondTransitionTemperatureValue ∧
              physicalYoung1979VectorCoulombGasReadout.correlationExponentValue ≠
                physicalYoung1979VectorCoulombGasReadout.scalarComparisonCorrelationExponentValue ∧
                ¬physicalDefectUnbindingEstablishment.establishedAt
                  .dislocationFlowAloneProvesDisclinationTransition
                    .young1979VectorCoulombGas := by
  refine ⟨physical_kt_scalar_vortex_dielectric_route_is_nonvacuous.1,
    physical_hn_triangular_dislocation_hexatic_route_is_nonvacuous.1,
    physical_hn_independent_disclination_transition_is_nonvacuous.1,
    physical_young_vector_charge_fusion_is_nonvacuous.1, ?_,
    young_physical_exponent_is_not_scalar_half_or_exact_universal_number.2.1,
    ?_⟩
  · norm_num [physicalHalperinNelson1978TriangularMeltingReadout,
      physicalKosterlitzThouless1973ScalarVortexReadout]
  · simp [physicalDefectUnbindingEstablishment]

end

end Countermodels

end DefectUnbindingTransitionContext

namespace NeutralLogarithmicDefectUnbindingHandoff.Countermodels

open DefectUnbindingTransitionContext.Countermodels

def selectedNeutralPair :
    NeutralDefectConfigurationContext Unit TestRegime Unit where
  selectedDescription := ()
  selectedRegime := .low
  selectedDefect := ()
  chargeRank := 2
  charges := [(1, 0), (-1, 0)]
  validity := { validAt := fun _ regime => regime = .low }

noncomputable def selectedLogarithmicCompetition :
    LogarithmicDefectThermodynamicsContext Unit TestRegime Unit where
  selectedDescription := ()
  selectedRegime := .low
  selectedDefect := ()
  spatialDimension := 2
  boltzmannConstant := 1
  temperature := 1
  coreScale := 1
  systemScale := 2
  coreEnergy := 1
  bareBindingCoefficient := 4
  screenedBindingCoefficient := 2
  positionalEntropyExponent := 2
  validity := { validAt := fun _ regime => regime = .low }

theorem selected_neutral_pair_is_nonvacuous :
    selectedNeutralPair.NonvacuousNeutralDefectConfigurationAt := by
  apply
    selectedNeutralPair.scoped_neutral_pair_exhibits_nonvacuous_configuration
  norm_num [NeutralDefectConfigurationContext.ScopedNeutralDefectConfigurationAt,
    NeutralDefectConfigurationContext.AdmissibleNeutralDefectPairAt,
    NeutralDefectConfigurationContext.RankAdmissibleAt,
    NeutralDefectConfigurationContext.ComponentsRespectRankAt,
    NeutralDefectConfigurationContext.ChargeNeutralAt,
    NeutralDefectConfigurationContext.OppositePairPresentAt,
    selectedNeutralPair]

theorem selected_logarithmic_competition_is_nonvacuous :
    selectedLogarithmicCompetition
      |>.NonvacuousLogarithmicDefectThermodynamicsAt := by
  apply
    selectedLogarithmicCompetition
      |>.scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
  norm_num [
    LogarithmicDefectThermodynamicsContext.ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectThermodynamicsContext.LogarithmicDefectDomainAt,
    LogarithmicDefectThermodynamicsContext.PairScreeningAt,
    selectedLogarithmicCompetition]

noncomputable def completedDefectHandoff :
    NeutralLogarithmicDefectUnbindingHandoff
      Unit Unit TestRegime Unit Unit Unit Bool where
  neutralConfiguration := selectedNeutralPair
  thermodynamics := selectedLogarithmicCompetition
  transitionModel := completedTechnicalModel
  neutralDefectMatchesThermodynamicSpeciesAt := fun _ _ => True
  thermodynamicSpeciesMatchesUnbindingDefectAt := fun _ _ => True
  neutralLogarithmicUnbindingCalculationAt := fun _ thermodynamics transition =>
    thermodynamics.screenedBindingCoefficient <
        thermodynamics.bareBindingCoefficient ∧
      transition.orderedRegime = .low ∧
        transition.unboundRegime = .high

/-- Screening lowers the coefficient without identifying cold and hot phases. -/
theorem
    composed_defect_route_keeps_screened_binding_and_unbound_regime_distinct :
    (completedDefectHandoff
        |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) ∧
      completedDefectHandoff.neutralConfiguration.chargeRank = 2 ∧
        completedDefectHandoff.thermodynamics.screenedBindingCoefficient <
            completedDefectHandoff.thermodynamics.bareBindingCoefficient ∧
          completedDefectHandoff.transitionModel.orderedRegime ≠
            completedDefectHandoff.transitionModel.unboundRegime := by
  refine ⟨?_, rfl, by norm_num [completedDefectHandoff,
    selectedLogarithmicCompetition], ?_⟩
  · apply
      completedDefectHandoff
        |>.neutral_thermodynamics_handoff_and_unbinding_transition_realize_composition
    · exact selected_neutral_pair_is_nonvacuous
    · exact selected_logarithmic_competition_is_nonvacuous
    · constructor
      · simp [SelectedNeutralThermodynamicDefectAlignmentAt,
          completedDefectHandoff, selectedNeutralPair,
          selectedLogarithmicCompetition, completedTechnicalModel,
          DefectUnbindingTransitionContext.selectedModel,
          DefectUnbindingTransitionContext.calculationModelAt,
          completedTechnicalContext]
      · norm_num [completedDefectHandoff, selectedLogarithmicCompetition,
          completedTechnicalModel,
          DefectUnbindingTransitionContext.selectedModel,
          DefectUnbindingTransitionContext.calculationModelAt,
          completedTechnicalContext]
    · exact completedTechnicalResult.2
  · simp [completedDefectHandoff, completedTechnicalModel,
      DefectUnbindingTransitionContext.selectedModel,
      DefectUnbindingTransitionContext.calculationModelAt,
      completedTechnicalContext]

noncomputable def completedEndpointsWithoutCalculation :
    NeutralLogarithmicDefectUnbindingHandoff
      Unit Unit TestRegime Unit Unit Unit Bool :=
  { completedDefectHandoff with
    neutralLogarithmicUnbindingCalculationAt := fun _ _ _ => False }

/-- Three completed physical stages do not supply the independent flow link. -/
theorem
    completed_neutral_thermodynamics_and_unbinding_do_not_supply_flow_handoff :
    (completedEndpointsWithoutCalculation.neutralConfiguration
        |>.NonvacuousNeutralDefectConfigurationAt) ∧
      (completedEndpointsWithoutCalculation.thermodynamics
          |>.NonvacuousLogarithmicDefectThermodynamicsAt) ∧
        (completedEndpointsWithoutCalculation.transitionModel
            |>.NonvacuousDefectUnbindingTransitionAt) ∧
          ¬(completedEndpointsWithoutCalculation
            |>.SelectedNeutralLogarithmicUnbindingHandoffAt) := by
  refine ⟨selected_neutral_pair_is_nonvacuous,
    selected_logarithmic_competition_is_nonvacuous,
    completedTechnicalResult.2, ?_⟩
  intro handoff
  exact handoff.2

/--
The child stages may each have a realized source explanation while the
paper-local cross-stage calculation still lacks provenance.
-/
def availableChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingNeutralLogarithmicUnbindingCompositionDerivation where
  | absent
deriving DecidableEq, Repr

def missingNeutralLogarithmicUnbindingCompositionDerivationObtains :
    MissingNeutralLogarithmicUnbindingCompositionDerivation -> Prop :=
  fun _ => False

/--
Ordinary composition plus source-sensitive child explanations does not create
the source derivation for the neutral/logarithmic/unbinding handoff.
-/
theorem
    completed_composition_and_child_source_explanations_without_handoff_derivation_have_no_source_sensitive_composition :
    (completedDefectHandoff
        |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt) ∧
      (selectedNeutralPair
        |>.SourceStructuralNeutralDefectConfigurationExplanationAt
          () availableChildDerivationObtains) ∧
        (selectedLogarithmicCompetition
          |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
            () availableChildDerivationObtains) ∧
          (completedTechnicalModel
            |>.DirectSourceMechanisticDefectUnbindingExplanationAt
              () availableChildDerivationObtains) ∧
            ¬(completedDefectHandoff
              |>.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
                () availableChildDerivationObtains
                  () availableChildDerivationObtains
                    () availableChildDerivationObtains
                      .absent
                        missingNeutralLogarithmicUnbindingCompositionDerivationObtains) := by
  have composed :
      completedDefectHandoff
        |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt :=
    composed_defect_route_keeps_screened_binding_and_unbound_regime_distinct.1
  have neutralExplanation :
      selectedNeutralPair
        |>.SourceStructuralNeutralDefectConfigurationExplanationAt
          () availableChildDerivationObtains :=
    selectedNeutralPair
      |>.source_derivation_and_nonvacuous_neutral_configuration_realize_source_structural_neutral_defect_configuration_explanation
        () availableChildDerivationObtains trivial
          selected_neutral_pair_is_nonvacuous
  have thermodynamicsExplanation :
      selectedLogarithmicCompetition
        |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
          () availableChildDerivationObtains :=
    selectedLogarithmicCompetition
      |>.source_derivation_and_nonvacuous_logarithmic_thermodynamics_realize_source_structural_logarithmic_defect_thermodynamics_explanation
        () availableChildDerivationObtains trivial
          selected_logarithmic_competition_is_nonvacuous
  have transitionExplanation :
      completedTechnicalModel
        |>.DirectSourceMechanisticDefectUnbindingExplanationAt
          () availableChildDerivationObtains :=
    completedTechnicalModel
      |>.source_derivation_and_nonvacuous_transition_realize_source_mechanistic_explanation
        () availableChildDerivationObtains trivial completedTechnicalResult.2
  refine
    ⟨composed, neutralExplanation, thermodynamicsExplanation,
      transitionExplanation, ?_⟩
  intro sourceSensitive
  exact sourceSensitive.2.2.2.2

end NeutralLogarithmicDefectUnbindingHandoff.Countermodels

end PhysicsLogic.Framework
