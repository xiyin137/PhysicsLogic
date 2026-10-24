import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Renormalization-Group Endpoint Monotonicity

Zamolodchikov 1986 and Komargodski-Schwimmer 2011 independently use the same
narrow logical route. A nontrivial renormalization-group flow is selected
between ultraviolet and infrared fixed points, a paper-local calculation
constructs a quantity that does not increase toward the infrared, and a
separate endpoint bridge identifies its limiting values with fixed-point
data. The paper-local calculation also supplies strict endpoint decrease.

The running quantities are deliberately not identified. Zamolodchikov's is
a local function on two-dimensional coupling space. Komargodski-Schwimmer's
is the four-dimensional cross-section-tail function of their equations
(3.7)/(4.9), not a proved gradient-flow potential or Cardy's sphere quantity.
Stress tensors, beta-function metrics, dilatons, amplitudes, cross sections,
and both derivation mechanisms remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uFlow uFixedPoint uScale uQuantity uValue uRegime
  uTheory uWorld uDerivation

/--
Proof-free data selecting the complete repeated UV-to-IR endpoint route.
It retains every physical index used by the route, but no setup, endpoint
identification, monotonicity calculation, or conclusion proof.
-/
structure RGEndpointMonotonicityConstraint
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  description : Description
  flow : Flow
  ultravioletFixedPoint : FixedPoint
  infraredFixedPoint : FixedPoint
  ultravioletScale : Scale
  infraredScale : Scale
  quantity : Quantity
  ultravioletValue : Value
  infraredValue : Value
  regime : Regime

/--
The situated output explained by the repeated route: one running quantity
with nonincreasing flow behavior, identified UV/IR endpoint values, and
strict endpoint decrease. The setup and calculations that explain it are
deliberately omitted.
-/
structure ScopedRGEndpointDecreasePhenomenon
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  flow : Flow
  ultravioletFixedPoint : FixedPoint
  infraredFixedPoint : FixedPoint
  ultravioletScale : Scale
  infraredScale : Scale
  quantity : Quantity
  ultravioletValue : Value
  infraredValue : Value
  regime : Regime

/--
The ordinary RG constraint together with one typed paper-local derivation
relation. The source relation is proposition-valued and stores no proof.
-/
structure RGEndpointMonotonicityExplanationSourceConstraint
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  endpointConstruction :
    RGEndpointMonotonicityConstraint
      Description Flow FixedPoint Scale Quantity Value Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
Proof-free data selecting one running quantity on one RG flow.

Besides the ten selected physical indices, the model retains exactly the ten
relation families used by the shared route. It contains no proof that the
flow is admissible, that the endpoint identifications hold, or that the
quantity is monotone.
-/
structure RGEndpointMonotonicityModel
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  description : Description
  flow : Flow
  ultravioletFixedPoint : FixedPoint
  infraredFixedPoint : FixedPoint
  ultravioletScale : Scale
  infraredScale : Scale
  quantity : Quantity
  ultravioletValue : Value
  infraredValue : Value
  regime : Regime
  validAt : Description -> Regime -> Prop
  admissibleFlowAt : Description -> Flow -> Regime -> Prop
  fixedPointAt : Flow -> FixedPoint -> Scale -> Regime -> Prop
  flowsFromToAt : Flow -> FixedPoint -> FixedPoint -> Regime -> Prop
  nontrivialFlowAt : Flow -> Regime -> Prop
  scaleAboveAt : Scale -> Scale -> Regime -> Prop
  runningQuantityValueAt :
    Flow -> Quantity -> Scale -> Value -> Regime -> Prop
  fixedPointQuantityValueAt :
    Flow -> Quantity -> FixedPoint -> Value -> Regime -> Prop
  noGreaterThan : Value -> Value -> Prop
  strictlyLessThan : Value -> Value -> Prop

structure RGEndpointMonotonicityTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    RGEndpointMonotonicityModel
      Description Flow FixedPoint Scale Quantity Value Regime

structure RGEndpointMonotonicityWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  world : World
  model :
    RGEndpointMonotonicityModel
      Description Flow FixedPoint Scale Quantity Value Regime

inductive RGEndpointMonotonicityClaim where
  | selectedRGEndpointSemantics
  | selectedFlowSetup
  | endpointIdentification
  | runningMonotonicityCalculation
  | runningQuantityNonincreasing
  | strictEndpointOrder
  | distinctEndpointValues
  | ultravioletRunningEndpointValue
  | infraredRunningEndpointValue
  | ultravioletFixedPointValue
  | infraredFixedPointValue
  | routeApplicable
  | establishedEndpointMonotonicity
  | nonvacuousEndpointMonotonicity
deriving DecidableEq, Repr

/-- Explicit paper-local bridges from a selected RG model to theory and world. -/
structure RGEndpointMonotonicityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  theoryUsesRGModel :
    Theory ->
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime ->
      Prop
  rgModelRepresentsWorld :
    RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime ->
      RGEndpointMonotonicityClaim -> Prop
  physicalClaim :
    World ->
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime ->
      RGEndpointMonotonicityClaim -> Prop

/--
The repeated RG vocabulary. Paper adapters determine what counts as an
admissible flow, a fixed point, scale ordering, and a quantity value.
-/
structure RGEndpointMonotonicityContext
    (Description : Type uDescription)
    (Flow : Type uFlow)
    (FixedPoint : Type uFixedPoint)
    (Scale : Type uScale)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedFlow : Flow
  selectedUltravioletFixedPoint : FixedPoint
  selectedInfraredFixedPoint : FixedPoint
  selectedUltravioletScale : Scale
  selectedInfraredScale : Scale
  selectedQuantity : Quantity
  selectedUltravioletValue : Value
  selectedInfraredValue : Value
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  admissibleFlowAt : Description -> Flow -> Regime -> Prop
  fixedPointAt : Flow -> FixedPoint -> Scale -> Regime -> Prop
  flowsFromToAt : Flow -> FixedPoint -> FixedPoint -> Regime -> Prop
  nontrivialFlowAt : Flow -> Regime -> Prop
  scaleAboveAt : Scale -> Scale -> Regime -> Prop
  runningQuantityValueAt :
    Flow -> Quantity -> Scale -> Value -> Regime -> Prop
  fixedPointQuantityValueAt :
    Flow -> Quantity -> FixedPoint -> Value -> Regime -> Prop
  noGreaterThan : Value -> Value -> Prop
  strictlyLessThan : Value -> Value -> Prop

namespace RGEndpointMonotonicityModel

variable
  {Description : Type uDescription}
  {Flow : Type uFlow}
  {FixedPoint : Type uFixedPoint}
  {Scale : Type uScale}
  {Quantity : Type uQuantity}
  {Value : Type uValue}
  {Regime : Type uRegime}

def SelectedFlowSetup
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.validAt model.description model.regime /\
    model.admissibleFlowAt model.description model.flow model.regime /\
      model.fixedPointAt
          model.flow model.ultravioletFixedPoint model.ultravioletScale
            model.regime /\
        model.fixedPointAt
            model.flow model.infraredFixedPoint model.infraredScale
              model.regime /\
          model.flowsFromToAt
              model.flow model.ultravioletFixedPoint model.infraredFixedPoint
                model.regime /\
            model.nontrivialFlowAt model.flow model.regime /\
              model.scaleAboveAt
                model.ultravioletScale model.infraredScale model.regime

def RunningQuantityNonincreasing
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  forall highScale lowScale highValue lowValue,
    model.scaleAboveAt highScale lowScale model.regime ->
      model.runningQuantityValueAt
          model.flow model.quantity highScale highValue model.regime ->
        model.runningQuantityValueAt
            model.flow model.quantity lowScale lowValue model.regime ->
          model.noGreaterThan lowValue highValue

/-- The running and fixed-point quantities agree at both selected endpoints. -/
def EndpointIdentification
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.SelectedFlowSetup ->
    model.runningQuantityValueAt
        model.flow model.quantity model.ultravioletScale
          model.ultravioletValue model.regime /\
      model.runningQuantityValueAt
          model.flow model.quantity model.infraredScale
            model.infraredValue model.regime /\
        model.fixedPointQuantityValueAt
            model.flow model.quantity model.ultravioletFixedPoint
              model.ultravioletValue model.regime /\
          model.fixedPointQuantityValueAt
              model.flow model.quantity model.infraredFixedPoint
                model.infraredValue model.regime

/--
The paper-local calculation supplies weak monotonicity along the full flow and
strict order of the selected endpoint values. It also retains literal
inequality of those selected values, so an arbitrary reflexive interpretation
of `strictlyLessThan` cannot validate the route. Weak monotonicity alone does
not imply strictness.
-/
def RunningMonotonicityCalculation
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.SelectedFlowSetup ->
    model.RunningQuantityNonincreasing /\
      model.strictlyLessThan model.infraredValue model.ultravioletValue /\
        model.infraredValue ≠ model.ultravioletValue

def TechnicalRouteApplicable
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.SelectedFlowSetup /\
    model.EndpointIdentification /\
      model.RunningMonotonicityCalculation

/-- Direct endpoint and along-flow outputs after both calculations are used. -/
def EndpointMonotonicityOutputsAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.RunningQuantityNonincreasing /\
    model.strictlyLessThan model.infraredValue model.ultravioletValue /\
      model.infraredValue ≠ model.ultravioletValue /\
        model.runningQuantityValueAt
            model.flow model.quantity model.ultravioletScale
              model.ultravioletValue model.regime /\
          model.runningQuantityValueAt
              model.flow model.quantity model.infraredScale
                model.infraredValue model.regime /\
            model.fixedPointQuantityValueAt
                model.flow model.quantity model.ultravioletFixedPoint
                  model.ultravioletValue model.regime /\
              model.fixedPointQuantityValueAt
                model.flow model.quantity model.infraredFixedPoint
                  model.infraredValue model.regime

/--
Direct physical content of one completed RG endpoint-monotonicity argument.
Unlike exact selected-record semantics, this endpoint drops model equality
while retaining the actual flow setup, monotonicity and strictness outputs,
literal endpoint distinction, and all four endpoint-value judgments at one
model. The implication-valued paper-local calculations are deliberately not
stored in this direct endpoint.
-/
def NonvacuousRGEndpointMonotonicityAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.SelectedFlowSetup /\
    model.EndpointMonotonicityOutputsAt

/-- The selected proof-free UV-to-IR endpoint construction. -/
def selectedRGEndpointMonotonicityConstraint
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    RGEndpointMonotonicityConstraint
      Description Flow FixedPoint Scale Quantity Value Regime where
  description := model.description
  flow := model.flow
  ultravioletFixedPoint := model.ultravioletFixedPoint
  infraredFixedPoint := model.infraredFixedPoint
  ultravioletScale := model.ultravioletScale
  infraredScale := model.infraredScale
  quantity := model.quantity
  ultravioletValue := model.ultravioletValue
  infraredValue := model.infraredValue
  regime := model.regime

/-- The selected scoped endpoint-decrease phenomenon. -/
def selectedScopedRGEndpointDecreasePhenomenon
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    ScopedRGEndpointDecreasePhenomenon
      Flow FixedPoint Scale Quantity Value Regime where
  flow := model.flow
  ultravioletFixedPoint := model.ultravioletFixedPoint
  infraredFixedPoint := model.infraredFixedPoint
  ultravioletScale := model.ultravioletScale
  infraredScale := model.infraredScale
  quantity := model.quantity
  ultravioletValue := model.ultravioletValue
  infraredValue := model.infraredValue
  regime := model.regime

/--
The selected phenomenon keeps all direct endpoint and along-flow outputs but
omits the selected flow setup and the route that explains them.
-/
def ScopedRGEndpointDecreasePhenomenonAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.EndpointMonotonicityOutputsAt

/-- The selected endpoint construction plus one typed paper derivation. -/
def selectedRGEndpointMonotonicityExplanationSourceConstraint
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RGEndpointMonotonicityExplanationSourceConstraint
      Description Flow FixedPoint Scale Quantity Value Regime Derivation where
  endpointConstruction := model.selectedRGEndpointMonotonicityConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

end RGEndpointMonotonicityModel

namespace RGEndpointMonotonicityContext

variable
  {Description : Type uDescription}
  {Flow : Type uFlow}
  {FixedPoint : Type uFixedPoint}
  {Scale : Type uScale}
  {Quantity : Type uQuantity}
  {Value : Type uValue}
  {Regime : Type uRegime}
  (context :
    RGEndpointMonotonicityContext
      Description Flow FixedPoint Scale Quantity Value Regime)

def modelAt
    (description : Description)
    (flow : Flow)
    (ultravioletFixedPoint infraredFixedPoint : FixedPoint)
    (ultravioletScale infraredScale : Scale)
    (quantity : Quantity)
    (ultravioletValue infraredValue : Value)
    (regime : Regime) :
    RGEndpointMonotonicityModel
      Description Flow FixedPoint Scale Quantity Value Regime :=
  {
    description := description
    flow := flow
    ultravioletFixedPoint := ultravioletFixedPoint
    infraredFixedPoint := infraredFixedPoint
    ultravioletScale := ultravioletScale
    infraredScale := infraredScale
    quantity := quantity
    ultravioletValue := ultravioletValue
    infraredValue := infraredValue
    regime := regime
    validAt := context.validity.validAt
    admissibleFlowAt := context.admissibleFlowAt
    fixedPointAt := context.fixedPointAt
    flowsFromToAt := context.flowsFromToAt
    nontrivialFlowAt := context.nontrivialFlowAt
    scaleAboveAt := context.scaleAboveAt
    runningQuantityValueAt := context.runningQuantityValueAt
    fixedPointQuantityValueAt := context.fixedPointQuantityValueAt
    noGreaterThan := context.noGreaterThan
    strictlyLessThan := context.strictlyLessThan
  }

/-- The unique ten-index endpoint model selected by this context. -/
def selectedModel :
    RGEndpointMonotonicityModel
      Description Flow FixedPoint Scale Quantity Value Regime :=
  context.modelAt context.selectedDescription context.selectedFlow
    context.selectedUltravioletFixedPoint
      context.selectedInfraredFixedPoint context.selectedUltravioletScale
        context.selectedInfraredScale context.selectedQuantity
          context.selectedUltravioletValue context.selectedInfraredValue
            context.selectedRegime

/-- Exact retention of all selected indices and route-used relation families. -/
def SelectedRGEndpointMonotonicitySemanticsAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model = context.selectedModel

def SelectedFlowSetupAt
    (_context :
      RGEndpointMonotonicityContext
        Description Flow FixedPoint Scale Quantity Value Regime)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.SelectedFlowSetup

/-- Exact context selection plus an inhabited admissible nontrivial RG flow. -/
def SelectedRGEndpointSetupAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  context.SelectedRGEndpointMonotonicitySemanticsAt model /\
    context.SelectedFlowSetupAt model

def RunningQuantityNonincreasingAt
    (_context :
      RGEndpointMonotonicityContext
        Description Flow FixedPoint Scale Quantity Value Regime)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.RunningQuantityNonincreasing

def EndpointIdentificationAt
    (_context :
      RGEndpointMonotonicityContext
        Description Flow FixedPoint Scale Quantity Value Regime)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.EndpointIdentification

def RunningMonotonicityCalculationAt
    (_context :
      RGEndpointMonotonicityContext
        Description Flow FixedPoint Scale Quantity Value Regime)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  model.RunningMonotonicityCalculation

def RGEndpointMonotonicityRouteApplicableAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  context.SelectedRGEndpointMonotonicitySemanticsAt model /\
    model.TechnicalRouteApplicable

def EstablishedRGEndpointMonotonicityAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  context.SelectedRGEndpointMonotonicitySemanticsAt model /\
    model.NonvacuousRGEndpointMonotonicityAt

/--
Ordinary structural semantics for one selected RG endpoint route. Satisfaction
requires the raw setup, endpoint bridge, and monotonicity calculation; the
explained phenomenon retains only the direct flow and endpoint outputs.
-/
def toStructuralExplanationContext
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    StructuralExplanationContext
      (RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
      (RGEndpointMonotonicityConstraint
        Description Flow FixedPoint Scale Quantity Value Regime)
      (ScopedRGEndpointDecreasePhenomenon
        Flow FixedPoint Scale Quantity Value Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedRGEndpointMonotonicityConstraint /\
        regime = model.regime /\
          context.RGEndpointMonotonicityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedScopedRGEndpointDecreasePhenomenon /\
        regime = model.regime /\
          candidate.ScopedRGEndpointDecreasePhenomenonAt

/-- Ordinary structural explanation of one selected RG endpoint decrease. -/
def DirectStructuralRGEndpointMonotonicityExplanationAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedRGEndpointDecreasePhenomenon model.regime

/--
Source-sensitive structural semantics for one selected RG endpoint route.
The source constraint adds one typed paper derivation and its realization
relation without storing an established result or endpoint output.
-/
def toSourceStructuralExplanationContext
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
      (RGEndpointMonotonicityExplanationSourceConstraint
        Description Flow FixedPoint Scale Quantity Value Regime Derivation)
      (ScopedRGEndpointDecreasePhenomenon
        Flow FixedPoint Scale Quantity Value Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedRGEndpointMonotonicityExplanationSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            context.RGEndpointMonotonicityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedScopedRGEndpointDecreasePhenomenon /\
        regime = model.regime /\
          candidate.ScopedRGEndpointDecreasePhenomenonAt

/-- Source-sensitive structural explanation of one selected endpoint decrease. -/
def DirectSourceStructuralRGEndpointMonotonicityExplanationAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedRGEndpointDecreasePhenomenon model.regime

def RGEndpointMonotonicityClaimHoldsAt
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    RGEndpointMonotonicityClaim -> Prop
  | .selectedRGEndpointSemantics =>
      context.SelectedRGEndpointMonotonicitySemanticsAt model
  | .selectedFlowSetup => context.SelectedFlowSetupAt model
  | .endpointIdentification => context.EndpointIdentificationAt model
  | .runningMonotonicityCalculation =>
      context.RunningMonotonicityCalculationAt model
  | .runningQuantityNonincreasing =>
      context.RunningQuantityNonincreasingAt model
  | .strictEndpointOrder =>
      model.strictlyLessThan model.infraredValue model.ultravioletValue
  | .distinctEndpointValues =>
      model.infraredValue ≠ model.ultravioletValue
  | .ultravioletRunningEndpointValue =>
      model.runningQuantityValueAt
        model.flow model.quantity model.ultravioletScale
          model.ultravioletValue model.regime
  | .infraredRunningEndpointValue =>
      model.runningQuantityValueAt
        model.flow model.quantity model.infraredScale
          model.infraredValue model.regime
  | .ultravioletFixedPointValue =>
      model.fixedPointQuantityValueAt
        model.flow model.quantity model.ultravioletFixedPoint
          model.ultravioletValue model.regime
  | .infraredFixedPointValue =>
      model.fixedPointQuantityValueAt
        model.flow model.quantity model.infraredFixedPoint
          model.infraredValue model.regime
  | .routeApplicable => context.RGEndpointMonotonicityRouteApplicableAt model
  | .establishedEndpointMonotonicity =>
      context.EstablishedRGEndpointMonotonicityAt model
  | .nonvacuousEndpointMonotonicity =>
      model.NonvacuousRGEndpointMonotonicityAt

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime) :
    TheoryModelContext
      (RGEndpointMonotonicityWorld
        World Description Flow FixedPoint Scale Quantity Value Regime)
      (RGEndpointMonotonicityTheory
        Theory Description Flow FixedPoint Scale Quantity Value Regime)
      (RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
      RGEndpointMonotonicityClaim Unit where
  modelOf model theory :=
    theory.model = model /\
      context.SelectedRGEndpointSetupAt model /\
        interpretation.theoryUsesRGModel theory.theory model
  represents model world _scope :=
    world.model = model /\
      context.SelectedRGEndpointSetupAt model /\
        interpretation.rgModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedRGEndpointMonotonicitySemanticsAt model /\
      context.RGEndpointMonotonicityClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesRGModel theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.rgModelRepresentsWorld world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def rgTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    RGEndpointMonotonicityTheory
      Theory Description Flow FixedPoint Scale Quantity Value Regime :=
  ⟨theory, model⟩

def rgWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) :
    RGEndpointMonotonicityWorld
      World Description Flow FixedPoint Scale Quantity Value Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    (theory : Theory)
    (world : World)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (rgTheoryAt theory model) ()) /\
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model (rgWorldAt world model) ())

def TheoryModelGroundedRGEndpointMonotonicityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    (theory : Theory)
    (world : World)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime) : Prop :=
  context.EstablishedRGEndpointMonotonicityAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_endpoint_bridge_and_calculation_make_route_applicable
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (selected : context.SelectedRGEndpointMonotonicitySemanticsAt model)
    (setup : context.SelectedFlowSetupAt model)
    (endpoint : context.EndpointIdentificationAt model)
    (calculation : context.RunningMonotonicityCalculationAt model) :
    context.RGEndpointMonotonicityRouteApplicableAt model :=
  ⟨selected, setup, endpoint, calculation⟩

theorem applicable_route_establishes_endpoint_monotonicity
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (applicable : context.RGEndpointMonotonicityRouteApplicableAt model) :
    context.EstablishedRGEndpointMonotonicityAt model := by
  rcases applicable with ⟨selected, setup, endpoint, calculation⟩
  have identified := endpoint setup
  have calculated := calculation setup
  exact
    ⟨selected, setup, calculated.1, calculated.2.1, calculated.2.2,
      identified.1, identified.2.1, identified.2.2.1,
      identified.2.2.2⟩

/--
The complete raw route exhibits the scoped endpoint-decrease phenomenon
without first packaging an established endpoint.
-/
theorem applicable_route_exhibits_scoped_rg_endpoint_decrease_phenomenon
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (applicable : context.RGEndpointMonotonicityRouteApplicableAt model) :
    model.ScopedRGEndpointDecreasePhenomenonAt := by
  rcases applicable with ⟨_selected, setup, endpoint, calculation⟩
  have identified := endpoint setup
  have calculated := calculation setup
  exact
    ⟨calculated.1, calculated.2.1, calculated.2.2,
      identified.1, identified.2.1, identified.2.2.1,
      identified.2.2.2⟩

/--
The raw setup, endpoint bridge, and monotonicity calculation structurally
explain the selected endpoint decrease without consuming an established
endpoint.
-/
theorem
    applicable_route_realizes_structural_rg_endpoint_monotonicity_explanation
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (applicable : context.RGEndpointMonotonicityRouteApplicableAt model) :
    context.DirectStructuralRGEndpointMonotonicityExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
    model.selectedRGEndpointMonotonicityConstraint
    model.selectedScopedRGEndpointDecreasePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_rg_endpoint_decrease_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route source-sensitively
explain the selected endpoint decrease without consuming an established
endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_rg_endpoint_monotonicity_explanation
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RGEndpointMonotonicityRouteApplicableAt model) :
    context.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedRGEndpointMonotonicityExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedScopedRGEndpointDecreasePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_rg_endpoint_decrease_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_rg_endpoint_monotonicity_explanation_exposes_derivation
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary explanation. -/
theorem
    source_structural_rg_endpoint_monotonicity_explanation_entails_ordinary_explanation
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralRGEndpointMonotonicityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_rg_endpoint_monotonicity_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the scoped endpoint-decrease phenomenon. -/
theorem
    structural_rg_endpoint_monotonicity_explanation_exposes_phenomenon
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (explanation :
      context.DirectStructuralRGEndpointMonotonicityExplanationAt model) :
    model.ScopedRGEndpointDecreasePhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedScopedRGEndpointDecreasePhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- The established result stores exact selection and direct physical facts. -/
theorem established_endpoint_monotonicity_iff_selected_and_nonvacuous
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime} :
    context.EstablishedRGEndpointMonotonicityAt model ↔
      context.SelectedRGEndpointMonotonicitySemanticsAt model /\
        model.NonvacuousRGEndpointMonotonicityAt :=
  Iff.rfl

/--
After the implication-valued endpoint and monotonicity calculations have been
consumed, established evidence exposes the complete direct model-native RG
endpoint-monotonicity argument.
-/
theorem
    established_endpoint_monotonicity_exhibits_nonvacuous_endpoint_monotonicity
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    model.NonvacuousRGEndpointMonotonicityAt :=
  established.2

theorem established_endpoint_monotonicity_exposes_selected_semantics
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    context.SelectedRGEndpointMonotonicitySemanticsAt model :=
  established.1

theorem established_endpoint_monotonicity_exposes_complete_route
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    context.RGEndpointMonotonicityRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, nonincreasing, strict, distinctValues,
      ultravioletRunning, infraredRunning, ultravioletFixed,
      infraredFixed⟩
  exact
    ⟨selected, setup,
      (fun _setup =>
        ⟨ultravioletRunning, infraredRunning, ultravioletFixed,
          infraredFixed⟩),
      (fun _setup => ⟨nonincreasing, strict, distinctValues⟩)⟩

theorem established_endpoint_monotonicity_exposes_distinct_endpoint_values
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    model.infraredValue ≠ model.ultravioletValue :=
  established.2.2.2.2.1

theorem established_endpoint_monotonicity_exposes_physical_outputs
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    context.RunningQuantityNonincreasingAt model /\
      model.strictlyLessThan model.infraredValue model.ultravioletValue /\
        model.infraredValue ≠ model.ultravioletValue /\
          model.fixedPointQuantityValueAt
              model.flow model.quantity model.ultravioletFixedPoint
                model.ultravioletValue model.regime /\
            model.fixedPointQuantityValueAt
              model.flow model.quantity model.infraredFixedPoint
                model.infraredValue model.regime :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1, established.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2⟩

theorem established_endpoint_monotonicity_realizes_every_shared_claim
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (established : context.EstablishedRGEndpointMonotonicityAt model) :
    forall claim, context.RGEndpointMonotonicityClaimHoldsAt model claim := by
  intro claim
  rcases established with
    ⟨selected, setup, nonincreasing, strict, distinctValues, ultravioletRunning,
      infraredRunning, ultravioletFixed, infraredFixed⟩
  have endpoint : context.EndpointIdentificationAt model :=
    fun _setup =>
      ⟨ultravioletRunning, infraredRunning, ultravioletFixed, infraredFixed⟩
  have calculation : context.RunningMonotonicityCalculationAt model :=
    fun _setup => ⟨nonincreasing, strict, distinctValues⟩
  have route : context.RGEndpointMonotonicityRouteApplicableAt model :=
    ⟨selected, setup, endpoint, calculation⟩
  cases claim with
  | selectedRGEndpointSemantics => exact selected
  | selectedFlowSetup => exact setup
  | endpointIdentification => exact endpoint
  | runningMonotonicityCalculation => exact calculation
  | runningQuantityNonincreasing => exact nonincreasing
  | strictEndpointOrder => exact strict
  | distinctEndpointValues => exact distinctValues
  | ultravioletRunningEndpointValue => exact ultravioletRunning
  | infraredRunningEndpointValue => exact infraredRunning
  | ultravioletFixedPointValue => exact ultravioletFixed
  | infraredFixedPointValue => exact infraredFixed
  | routeApplicable => exact route
  | establishedEndpointMonotonicity =>
      exact
        ⟨selected, setup, nonincreasing, strict, distinctValues,
          ultravioletRunning, infraredRunning, ultravioletFixed,
          infraredFixed⟩
  | nonvacuousEndpointMonotonicity =>
      exact
        ⟨setup, nonincreasing, strict, distinctValues, ultravioletRunning,
          infraredRunning, ultravioletFixed, infraredFixed⟩

/--
Ground one exactly selected, inhabited RG flow through explicit theory and
world bridges. Conditional claim transfer assumes no endpoint identification,
monotonicity calculation, route, or endpoint order.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (setup : context.SelectedRGEndpointSetupAt model)
    (theoryUse : interpretation.theoryUsesRGModel theory model)
    (worldRepresentation : interpretation.rgModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.RGEndpointMonotonicityClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      forall claim,
        context.RGEndpointMonotonicityClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (rgTheoryAt theory model) () /\
      semantics.ModelConclusionsAreWorldSound
        model (rgWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion.2⟩

/-- Grounding exposes exact selection and the inhabited RG-flow setup. -/
theorem theory_model_grounding_exposes_selected_rg_endpoint_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime}
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedRGEndpointSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    (theory : Theory)
    (world : World)
    (model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime)
    (established : context.EstablishedRGEndpointMonotonicityAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedRGEndpointMonotonicityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_endpoint_monotonicity_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime}
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounded :
      context.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world model) :
    context.RGEndpointMonotonicityRouteApplicableAt model :=
  context.established_endpoint_monotonicity_exposes_complete_route grounded.1

theorem grounded_endpoint_monotonicity_exposes_distinct_endpoint_values
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime}
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounded :
      context.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world model) :
    model.infraredValue ≠ model.ultravioletValue :=
  context.established_endpoint_monotonicity_exposes_distinct_endpoint_values
    grounded.1

theorem grounded_endpoint_monotonicity_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime}
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounded :
      context.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_endpoint_monotonicity_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounded :
      context.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (rgTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (rgWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_endpoint_monotonicity_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description Flow FixedPoint Scale Quantity Value Regime)
    {theory : Theory}
    {world : World}
    {model :
      RGEndpointMonotonicityModel
        Description Flow FixedPoint Scale Quantity Value Regime}
    (grounded :
      context.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedEndpointMonotonicity /\
      interpretation.physicalClaim
        world model .establishedEndpointMonotonicity := by
  have transferred :=
    context.grounded_endpoint_monotonicity_transfers_all_claims
      interpretation grounded .establishedEndpointMonotonicity
  exact ⟨transferred.1.2, transferred.2.2⟩

namespace Countermodels

def monotoneWithoutStrictDecrease :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Unit Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := ()
  selectedInfraredValue := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  admissibleFlowAt := fun _ _ _ => True
  fixedPointAt := fun _ _ _ _ => True
  flowsFromToAt := fun _ _ _ _ => True
  nontrivialFlowAt := fun _ _ => True
  scaleAboveAt := fun _ _ _ => True
  runningQuantityValueAt := fun _ _ _ _ _ => True
  fixedPointQuantityValueAt := fun _ _ _ _ _ => True
  noGreaterThan := fun _ _ => True
  strictlyLessThan := fun _ _ => False

def monotoneWithoutStrictDecreaseModel :
    RGEndpointMonotonicityModel
      Unit Unit Bool Bool Unit Unit Unit :=
  monotoneWithoutStrictDecrease.selectedModel

theorem weak_monotonicity_does_not_supply_strict_endpoint_order :
    monotoneWithoutStrictDecrease.RunningQuantityNonincreasingAt
        monotoneWithoutStrictDecreaseModel /\
      Not (monotoneWithoutStrictDecreaseModel.strictlyLessThan
        monotoneWithoutStrictDecreaseModel.infraredValue
          monotoneWithoutStrictDecreaseModel.ultravioletValue) := by
  constructor
  · intro _ _ _ _ _ _ _
    trivial
  · exact id

def endpointValuesWithoutFlowSetup :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Unit Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := ()
  selectedInfraredValue := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  admissibleFlowAt := fun _ _ _ => False
  fixedPointAt := fun _ _ _ _ => False
  flowsFromToAt := fun _ _ _ _ => False
  nontrivialFlowAt := fun _ _ => False
  scaleAboveAt := fun _ _ _ => False
  runningQuantityValueAt := fun _ _ _ _ _ => True
  fixedPointQuantityValueAt := fun _ _ _ _ _ => True
  noGreaterThan := fun _ _ => True
  strictlyLessThan := fun _ _ => True

def endpointValuesWithoutFlowSetupModel :
    RGEndpointMonotonicityModel
      Unit Unit Bool Bool Unit Unit Unit :=
  endpointValuesWithoutFlowSetup.selectedModel

theorem declared_endpoint_values_do_not_reconstruct_selected_flow :
    endpointValuesWithoutFlowSetupModel.runningQuantityValueAt
        () () false () () /\
      endpointValuesWithoutFlowSetupModel.fixedPointQuantityValueAt
        () () false () () /\
      Not (endpointValuesWithoutFlowSetup.SelectedFlowSetupAt
        endpointValuesWithoutFlowSetupModel) := by
  refine ⟨trivial, trivial, ?_⟩
  intro setup
  exact setup.1

/--
Endpoint identification and monotonicity calculations are implication-valued
contracts. They can both hold when the flow setup is false, but the direct
model-native endpoint still fails because it separately requires that setup.
-/
theorem
    implication_valued_endpoint_and_monotonicity_calculations_without_setup_are_not_directly_nonvacuous :
    endpointValuesWithoutFlowSetup.EndpointIdentificationAt
        endpointValuesWithoutFlowSetupModel /\
      endpointValuesWithoutFlowSetup.RunningMonotonicityCalculationAt
          endpointValuesWithoutFlowSetupModel /\
        ¬(endpointValuesWithoutFlowSetupModel
          |>.NonvacuousRGEndpointMonotonicityAt) := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeRoute :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Bool Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := true
  selectedInfraredValue := false
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  admissibleFlowAt := fun _ _ _ => True
  fixedPointAt := fun _ _ _ _ => True
  flowsFromToAt := fun _ _ _ _ => True
  nontrivialFlowAt := fun _ _ => True
  scaleAboveAt := fun _ _ _ => True
  runningQuantityValueAt := fun _ _ _ _ _ => True
  fixedPointQuantityValueAt := fun _ _ _ _ _ => True
  noGreaterThan := fun _ _ => True
  strictlyLessThan := fun _ _ => True

def completeRouteModel :
    RGEndpointMonotonicityModel
      Unit Unit Bool Bool Unit Bool Unit :=
  completeRoute.selectedModel

def theoryRejectsEstablishedResult :
    RGEndpointMonotonicityInterpretation
      TestTheory TestWorld Unit Unit Bool Bool Unit Bool Unit where
  theoryUsesRGModel := fun _ _ => True
  rgModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    Not (claim = .establishedEndpointMonotonicity)
  physicalClaim := fun _ _ _ => True

theorem complete_route_result :
    completeRoute.EstablishedRGEndpointMonotonicityAt
      completeRouteModel := by
  apply completeRoute.applicable_route_establishes_endpoint_monotonicity
  apply completeRoute.setup_endpoint_bridge_and_calculation_make_route_applicable
  · rfl
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro _setup
    exact ⟨trivial, trivial, trivial, trivial⟩
  · intro _setup
    constructor
    · intro _highScale _lowScale _highValue _lowValue
        _above _highAt _lowAt
      trivial
    · exact ⟨trivial, by decide⟩

theorem complete_route_result_exhibits_nonvacuous_rg_endpoint_monotonicity :
    completeRouteModel.NonvacuousRGEndpointMonotonicityAt :=
  completeRoute
    |>.established_endpoint_monotonicity_exhibits_nonvacuous_endpoint_monotonicity
      complete_route_result

/--
Completed endpoint physics and ordinary explanation do not reconstruct a
paper-local source relation.
-/
theorem
    complete_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completeRoute.DirectStructuralRGEndpointMonotonicityExplanationAt
        completeRouteModel /\
      ¬completeRoute.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
        completeRouteModel () (fun _ => False) := by
  have route :
      completeRoute.RGEndpointMonotonicityRouteApplicableAt
        completeRouteModel :=
    completeRoute
      |>.established_endpoint_monotonicity_exposes_complete_route
        complete_route_result
  constructor
  · exact
      completeRoute
        |>.applicable_route_realizes_structural_rg_endpoint_monotonicity_explanation
          route
  · intro sourceExplanation
    have sourceRealized :=
      completeRoute
        |>.source_structural_rg_endpoint_monotonicity_explanation_exposes_derivation
          completeRouteModel sourceExplanation
    exact sourceRealized

def nominalStrictOrderOnOneValue :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Unit Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := ()
  selectedInfraredValue := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  admissibleFlowAt := fun _ _ _ => True
  fixedPointAt := fun _ _ _ _ => True
  flowsFromToAt := fun _ _ _ _ => True
  nontrivialFlowAt := fun _ _ => True
  scaleAboveAt := fun _ _ _ => True
  runningQuantityValueAt := fun _ _ _ _ _ => True
  fixedPointQuantityValueAt := fun _ _ _ _ _ => True
  noGreaterThan := fun _ _ => True
  strictlyLessThan := fun _ _ => True

/-- A nominal strict-order predicate cannot make one endpoint value into two. -/
theorem reflexive_strict_order_cannot_make_rg_endpoint_route_applicable :
    ¬nominalStrictOrderOnOneValue.RGEndpointMonotonicityRouteApplicableAt
      nominalStrictOrderOnOneValue.selectedModel := by
  intro applicable
  have calculated := applicable.2.2.2 applicable.2.1
  exact calculated.2.2 rfl

theorem established_technical_result_does_not_supply_grounding :
    completeRoute.EstablishedRGEndpointMonotonicityAt
        completeRouteModel /\
      Not (completeRoute.TheoryModelGroundingAt
        theoryRejectsEstablishedResult .selected .selected
          completeRouteModel) := by
  refine ⟨complete_route_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 .establishedEndpointMonotonicity
      ⟨complete_route_result.1,
        completeRoute
          |>.established_endpoint_monotonicity_realizes_every_shared_claim
            complete_route_result .establishedEndpointMonotonicity⟩
  exact transferred.2 rfl

def noTechnicalRoute :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Unit Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := ()
  selectedInfraredValue := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  admissibleFlowAt := fun _ _ _ => True
  fixedPointAt := fun _ _ _ _ => True
  flowsFromToAt := fun _ _ _ _ => True
  nontrivialFlowAt := fun _ _ => True
  scaleAboveAt := fun _ _ _ => True
  runningQuantityValueAt := fun _ _ _ _ _ => False
  fixedPointQuantityValueAt := fun _ _ _ _ _ => False
  noGreaterThan := fun _ _ => False
  strictlyLessThan := fun _ _ => False

def noTechnicalRouteModel :
    RGEndpointMonotonicityModel
      Unit Unit Bool Bool Unit Unit Unit :=
  noTechnicalRoute.selectedModel

def allRGClaimsDeclaredTrue :
    RGEndpointMonotonicityInterpretation
      TestTheory TestWorld Unit Unit Bool Bool Unit Unit Unit where
  theoryUsesRGModel := fun _ _ => True
  rgModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredRGGroundingWithoutTechnicalRoute :
    noTechnicalRoute.TheoryModelGroundingAt
      allRGClaimsDeclaredTrue .selected .selected noTechnicalRouteModel := by
  apply
    noTechnicalRoute.theory_model_inputs_establish_grounding
      allRGClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    noTechnicalRoute.TheoryModelGroundingAt
        allRGClaimsDeclaredTrue .selected .selected noTechnicalRouteModel /\
      Not (noTechnicalRoute.RGEndpointMonotonicityRouteApplicableAt
        noTechnicalRouteModel) := by
  refine ⟨declaredRGGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem theory_and_world_claims_do_not_reconstruct_technical_route :
    let semantics :=
      noTechnicalRoute.toTheoryModelContext allRGClaimsDeclaredTrue
    (forall claim,
      semantics.theoryEntails
        (rgTheoryAt .selected noTechnicalRouteModel) claim ()) /\
      (forall claim,
        semantics.trueIn
          (rgWorldAt .selected noTechnicalRouteModel) claim ()) /\
        Not (noTechnicalRoute.RGEndpointMonotonicityRouteApplicableAt
          noTechnicalRouteModel) := by
  dsimp
  constructor
  · intro claim
    trivial
  · constructor
    · intro claim
      trivial
    · intro route
      exact (route.2.2.1 route.2.1).1

def outputsWithoutSelectedFlowSetup :
    RGEndpointMonotonicityContext
      Unit Unit Bool Bool Unit Bool Unit where
  selectedDescription := ()
  selectedFlow := ()
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := ()
  selectedUltravioletValue := true
  selectedInfraredValue := false
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  admissibleFlowAt := fun _ _ _ => False
  fixedPointAt := fun _ _ _ _ => False
  flowsFromToAt := fun _ _ _ _ => False
  nontrivialFlowAt := fun _ _ => False
  scaleAboveAt := fun _ _ _ => True
  runningQuantityValueAt := fun _ _ _ _ _ => True
  fixedPointQuantityValueAt := fun _ _ _ _ _ => True
  noGreaterThan := fun _ _ => True
  strictlyLessThan := fun _ _ => True

def outputsWithoutSelectedFlowSetupModel :
    RGEndpointMonotonicityModel
      Unit Unit Bool Bool Unit Bool Unit :=
  outputsWithoutSelectedFlowSetup.selectedModel

def allBoolRGClaimsDeclaredTrue :
    RGEndpointMonotonicityInterpretation
      Unit Unit Unit Unit Bool Bool Unit Bool Unit where
  theoryUsesRGModel := fun _ _ => True
  rgModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- Every direct RG output cannot replace the selected inhabited flow setup. -/
theorem rg_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedFlowSetupModel.EndpointMonotonicityOutputsAt /\
      ¬outputsWithoutSelectedFlowSetup.SelectedRGEndpointSetupAt
        outputsWithoutSelectedFlowSetupModel /\
      ¬outputsWithoutSelectedFlowSetup.TheoryModelGroundingAt
        allBoolRGClaimsDeclaredTrue () ()
          outputsWithoutSelectedFlowSetupModel := by
  have outputs :
      outputsWithoutSelectedFlowSetupModel.EndpointMonotonicityOutputsAt := by
    simp [RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.RunningQuantityNonincreasing,
      outputsWithoutSelectedFlowSetupModel,
      outputsWithoutSelectedFlowSetup, selectedModel, modelAt]
  have noSetup :
      ¬outputsWithoutSelectedFlowSetup.SelectedRGEndpointSetupAt
        outputsWithoutSelectedFlowSetupModel := by
    intro setup
    exact setup.2.1
  refine ⟨outputs, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (outputsWithoutSelectedFlowSetup
      |>.theory_model_grounding_exposes_selected_rg_endpoint_setup grounding)

/--
The selected endpoint-decrease outputs can occur without the raw selected
flow setup, so occurrence does not reconstruct structural explanation.
-/
theorem
    endpoint_decrease_phenomenon_without_selected_flow_setup_has_no_structural_explanation :
    outputsWithoutSelectedFlowSetupModel.ScopedRGEndpointDecreasePhenomenonAt /\
      ¬(outputsWithoutSelectedFlowSetup
        |>.DirectStructuralRGEndpointMonotonicityExplanationAt
          outputsWithoutSelectedFlowSetupModel) := by
  have phenomenon :
      outputsWithoutSelectedFlowSetupModel.ScopedRGEndpointDecreasePhenomenonAt :=
    rg_outputs_without_selected_setup_cannot_ground.1
  refine ⟨phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.2.1.1

def selectedSemanticsContext :
    RGEndpointMonotonicityContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedFlow := false
  selectedUltravioletFixedPoint := true
  selectedInfraredFixedPoint := false
  selectedUltravioletScale := true
  selectedInfraredScale := false
  selectedQuantity := false
  selectedUltravioletValue := true
  selectedInfraredValue := false
  selectedRegime := false
  validity := {
    validAt := fun description regime =>
      description = false /\ regime = false
  }
  admissibleFlowAt := fun description flow regime =>
    description = false /\ flow = false /\ regime = false
  fixedPointAt := fun flow fixedPoint scale regime =>
    flow = false /\
      ((fixedPoint = true /\ scale = true) \/
        (fixedPoint = false /\ scale = false)) /\
        regime = false
  flowsFromToAt := fun flow ultraviolet infrared regime =>
    flow = false /\ ultraviolet = true /\ infrared = false /\
      regime = false
  nontrivialFlowAt := fun flow regime =>
    flow = false /\ regime = false
  scaleAboveAt := fun high low regime =>
    high = true /\ low = false /\ regime = false
  runningQuantityValueAt := fun flow quantity scale value regime =>
    flow = false /\ quantity = false /\
      ((scale = true /\ value = true) \/
        (scale = false /\ value = false)) /\
        regime = false
  fixedPointQuantityValueAt := fun flow quantity fixedPoint value regime =>
    flow = false /\ quantity = false /\
      ((fixedPoint = true /\ value = true) \/
        (fixedPoint = false /\ value = false)) /\
        regime = false
  noGreaterThan := fun _low _high => True
  strictlyLessThan := fun low high =>
    low = false /\ high = true

def selectedSemanticsModel :
    RGEndpointMonotonicityModel
      Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }

def changedFlowModel :=
  { selectedSemanticsModel with flow := true }

def changedUltravioletFixedPointModel :=
  { selectedSemanticsModel with ultravioletFixedPoint := false }

def changedInfraredFixedPointModel :=
  { selectedSemanticsModel with infraredFixedPoint := true }

def changedUltravioletScaleModel :=
  { selectedSemanticsModel with ultravioletScale := false }

def changedInfraredScaleModel :=
  { selectedSemanticsModel with infraredScale := true }

def changedQuantityModel :=
  { selectedSemanticsModel with quantity := true }

def changedUltravioletValueModel :=
  { selectedSemanticsModel with ultravioletValue := false }

def changedInfraredValueModel :=
  { selectedSemanticsModel with infraredValue := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedAdmissibleFlowModel :=
  { selectedSemanticsModel with admissibleFlowAt := fun _ _ _ => False }

def changedFixedPointModel :=
  { selectedSemanticsModel with fixedPointAt := fun _ _ _ _ => False }

def changedFlowsFromToModel :=
  { selectedSemanticsModel with flowsFromToAt := fun _ _ _ _ => False }

def changedNontrivialFlowModel :=
  { selectedSemanticsModel with nontrivialFlowAt := fun _ _ => False }

def changedScaleAboveModel :=
  { selectedSemanticsModel with scaleAboveAt := fun _ _ _ => False }

def changedRunningQuantityValueModel :=
  { selectedSemanticsModel with
      runningQuantityValueAt := fun _ _ _ _ _ => False }

def changedFixedPointQuantityValueModel :=
  { selectedSemanticsModel with
      fixedPointQuantityValueAt := fun _ _ _ _ _ => False }

def changedNoGreaterThanModel :=
  { selectedSemanticsModel with noGreaterThan := fun _ _ => False }

def changedStrictlyLessThanModel :=
  { selectedSemanticsModel with strictlyLessThan := fun _ _ => False }

theorem selected_rg_endpoint_indices_are_distinct :
    selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        selectedSemanticsModel /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedDescriptionModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletScaleModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredScaleModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedQuantityModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.flow) equal
    simp [changedFlowModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.ultravioletFixedPoint) equal
    simp [changedUltravioletFixedPointModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.infraredFixedPoint) equal
    simp [changedInfraredFixedPointModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.ultravioletScale) equal
    simp [changedUltravioletScaleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.infraredScale) equal
    simp [changedInfraredScaleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.quantity) equal
    simp [changedQuantityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.ultravioletValue) equal
    simp [changedUltravioletValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.infraredValue) equal
    simp [changedInfraredValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_rg_endpoint_relations_are_not_semantically_inert :
    Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedValidityModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedAdmissibleFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFlowsFromToModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedNontrivialFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedScaleAboveModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedRunningQuantityValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFixedPointQuantityValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedNoGreaterThanModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedStrictlyLessThanModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrFun
        (congrFun (congrArg (fun model => model.validAt) selected) false)
        false
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun (congrArg (fun model => model.admissibleFlowAt) selected)
            false)
          false)
        false
    simp [changedAdmissibleFlowModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun
            (congrFun (congrArg (fun model => model.fixedPointAt) selected)
              false)
            false)
          false)
        false
    simp [changedFixedPointModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun
            (congrFun (congrArg (fun model => model.flowsFromToAt) selected)
              false)
            true)
          false)
        false
    simp [changedFlowsFromToModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrArg (fun model => model.nontrivialFlowAt) selected) false)
        false
    simp [changedNontrivialFlowModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun (congrArg (fun model => model.scaleAboveAt) selected)
            true)
          false)
        false
    simp [changedScaleAboveModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrFun
                (congrArg (fun model => model.runningQuantityValueAt)
                  selected)
                false)
              false)
            false)
          false)
        false
    simp [changedRunningQuantityValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrFun
                (congrArg (fun model => model.fixedPointQuantityValueAt)
                  selected)
                false)
              false)
            false)
          false)
        false
    simp [changedFixedPointQuantityValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun (congrArg (fun model => model.noGreaterThan) selected)
          false)
        false
    simp [changedNoGreaterThanModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun (congrArg (fun model => model.strictlyLessThan) selected)
          false)
        true
    simp [changedStrictlyLessThanModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_rg_endpoint_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        selectedSemanticsModel /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedDescriptionModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletScaleModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredScaleModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedQuantityModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedUltravioletValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedInfraredValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedRegimeModel)) /\
    (Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedValidityModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedAdmissibleFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFixedPointModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFlowsFromToModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedNontrivialFlowModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedScaleAboveModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedRunningQuantityValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedFixedPointQuantityValueModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedNoGreaterThanModel) /\
      Not (selectedSemanticsContext.SelectedRGEndpointMonotonicitySemanticsAt
        changedStrictlyLessThanModel)) :=
  ⟨selected_rg_endpoint_indices_are_distinct,
    selected_rg_endpoint_relations_are_not_semantically_inert⟩

/--
The retained finite model is an actual direct UV-to-IR endpoint route, not an
all-false record used only for exact-equality mutation checks.
-/
theorem selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity :
    selectedSemanticsModel.NonvacuousRGEndpointMonotonicityAt := by
  simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
    RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
    RGEndpointMonotonicityModel.SelectedFlowSetup,
    RGEndpointMonotonicityModel.RunningQuantityNonincreasing,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
Every selected physical datum is consumed by the direct endpoint, not merely
retained by equality to the context-selected record.
-/
theorem
    all_ten_selected_indices_directly_change_nonvacuous_rg_endpoint_monotonicity :
    selectedSemanticsModel.NonvacuousRGEndpointMonotonicityAt /\
      ¬changedDescriptionModel.NonvacuousRGEndpointMonotonicityAt /\
        ¬changedFlowModel.NonvacuousRGEndpointMonotonicityAt /\
          ¬(changedUltravioletFixedPointModel
            |>.NonvacuousRGEndpointMonotonicityAt) /\
            ¬(changedInfraredFixedPointModel
              |>.NonvacuousRGEndpointMonotonicityAt) /\
              ¬(changedUltravioletScaleModel
                |>.NonvacuousRGEndpointMonotonicityAt) /\
                ¬(changedInfraredScaleModel
                  |>.NonvacuousRGEndpointMonotonicityAt) /\
                  ¬(changedQuantityModel
                    |>.NonvacuousRGEndpointMonotonicityAt) /\
                    ¬(changedUltravioletValueModel
                      |>.NonvacuousRGEndpointMonotonicityAt) /\
                      ¬(changedInfraredValueModel
                        |>.NonvacuousRGEndpointMonotonicityAt) /\
                        ¬(changedRegimeModel
                          |>.NonvacuousRGEndpointMonotonicityAt) := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      RGEndpointMonotonicityModel.RunningQuantityNonincreasing,
      changedDescriptionModel, changedFlowModel,
      changedUltravioletFixedPointModel, changedInfraredFixedPointModel,
      changedUltravioletScaleModel, changedInfraredScaleModel,
      changedQuantityModel, changedUltravioletValueModel,
      changedInfraredValueModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
Every route-used relation family is also consumed by the direct endpoint.
Replacing any one family by a false relation destroys completed RG endpoint
monotonicity.
-/
theorem
    all_ten_relation_families_directly_change_nonvacuous_rg_endpoint_monotonicity :
    selectedSemanticsModel.NonvacuousRGEndpointMonotonicityAt /\
      ¬changedValidityModel.NonvacuousRGEndpointMonotonicityAt /\
        ¬changedAdmissibleFlowModel.NonvacuousRGEndpointMonotonicityAt /\
          ¬changedFixedPointModel.NonvacuousRGEndpointMonotonicityAt /\
            ¬changedFlowsFromToModel.NonvacuousRGEndpointMonotonicityAt /\
              ¬(changedNontrivialFlowModel
                |>.NonvacuousRGEndpointMonotonicityAt) /\
                ¬(changedScaleAboveModel
                  |>.NonvacuousRGEndpointMonotonicityAt) /\
                  ¬(changedRunningQuantityValueModel
                    |>.NonvacuousRGEndpointMonotonicityAt) /\
                    ¬(changedFixedPointQuantityValueModel
                      |>.NonvacuousRGEndpointMonotonicityAt) /\
                      ¬(changedNoGreaterThanModel
                        |>.NonvacuousRGEndpointMonotonicityAt) /\
                        ¬(changedStrictlyLessThanModel
                          |>.NonvacuousRGEndpointMonotonicityAt) := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedAdmissibleFlowModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedFixedPointModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedFlowsFromToModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedNontrivialFlowModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      RGEndpointMonotonicityModel.SelectedFlowSetup,
      changedScaleAboveModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      changedRunningQuantityValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      changedFixedPointQuantityValueModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]
  · intro direct
    rcases direct with
      ⟨_setup, nonincreasing, _strict,
        _distinct, _ultravioletRunning, _infraredRunning,
        _ultravioletFixed, _infraredFixed⟩
    have contradiction :=
      nonincreasing true false true false
        (by
          simp [changedNoGreaterThanModel, selectedSemanticsModel,
            selectedSemanticsContext, selectedModel, modelAt])
        (by
          simp [changedNoGreaterThanModel, selectedSemanticsModel,
            selectedSemanticsContext, selectedModel, modelAt])
        (by
          simp [changedNoGreaterThanModel, selectedSemanticsModel,
            selectedSemanticsContext, selectedModel, modelAt])
    simp [changedNoGreaterThanModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at contradiction
  · simp [RGEndpointMonotonicityModel.NonvacuousRGEndpointMonotonicityAt,
      RGEndpointMonotonicityModel.EndpointMonotonicityOutputsAt,
      changedStrictlyLessThanModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalRGEndpointSource where
  | zamolodchikov1986TwoDimensionalCTheorem
  | komargodskiSchwimmer2011FourDimensionalATheorem
deriving DecidableEq, Repr

inductive PhysicalRGEndpointAnomaly where
  | virasoroCentralCharge
  | fourDimensionalEulerA
  | fourDimensionalWeylC
  | cardySphereTraceCandidate
deriving DecidableEq, Repr

inductive PhysicalRGEndpointConstruction where
  | localStressTensorCorrelator
  | positiveDilatonCrossSectionTail
deriving DecidableEq, Repr

inductive PhysicalRGEndpointFlowOrigin where
  | localTwoDimensionalRenormalizableTheory
  | spontaneouslyBrokenConformalModuli
  | compensatedRelevantMatterDeformation
deriving DecidableEq, Repr

inductive PhysicalRGEndpointSourceBridge where
  | zamolodchikovLocalStressTensorTraceIsBetaOperatorContraction
  | zamolodchikovCorrelatorCombinationRetainsFourAndMinusSixCoefficients
  | zamolodchikovPositiveMetricGivesMinusTwelveBetaQuadratic
  | zamolodchikovIntegrationTransfersPointwiseDecreaseToEndpoints
  | zamolodchikovFixedPointsRecoverVirasoroCentralCharge
  | zamolodchikovGradientFormulaIsOnlyNearFixedPointAtDisplayedAccuracy
  | komargodskiModuliDilatonIsPhysicalNambuGoldstoneMode
  | komargodskiRelevantFlowRequiresWeakSpectatorCompensator
  | komargodskiEulerAnomalyAloneControlsFlatFourDilatonAmplitude
  | komargodskiWeylAndCountertermContributionsDropOutOnShell
  | komargodskiAnalyticCrossingContourAndOpticalTheoremAreIndependent
  | komargodskiPositiveCrossSectionConstructsDispersiveRunningTail
  | komargodskiAnomalyMatchingIncludesDilatonAtBothEndpoints
  | komargodskiCardySphereAgreesOnlyAtConformalEndpoints
  | komargodskiGlobalGradientAndOddDimensionalQuestionsRemainOpen
deriving DecidableEq, Repr

inductive PhysicalRGEndpointInterpretiveClaim where
  | selectedSourceEndpointDecreaseIsEstablished
  | twoDimensionalCentralChargeEqualsFourDimensionalEulerAnomaly
  | nearFixedGradientFormulaEstablishesGlobalGradientFlow
  | fourDimensionalDispersiveRunningProvesGradientFlow
  | cardySphereQuantityEqualsDilatonTailAtEveryScale
  | fourDimensionalWeylAnomalyIsMonotone
  | positiveCrossSectionWithoutOpticalBridgeProvesEulerDecrease
  | weakEndpointOrderAlreadyProvesStrictDecrease
  | correlatorOnlyFourDimensionalProofWasEstablished
  | threeDimensionalAnalogueWasEstablished
  | compensatorSpectatorChangesTheOriginalMatterFlow
deriving DecidableEq, Repr

structure PhysicalRGEndpointReadout where
  source : PhysicalRGEndpointSource
  anomaly : PhysicalRGEndpointAnomaly
  construction : PhysicalRGEndpointConstruction
  flowOrigin : PhysicalRGEndpointFlowOrigin
  spacetimeDimension : Nat
  ultravioletScale : ℚ
  intermediateScale : ℚ
  infraredScale : ℚ
  ultravioletAnomaly : ℚ
  intermediateRunningValue : ℚ
  infraredAnomaly : ℚ
  stressTensorCoefficient : ℚ
  betaComponent : ℚ
  betaHContraction : ℚ
  betaMetricContraction : ℚ
  couplingMetric : ℚ
  couplingMetricInverse : ℚ
  cFunctionGradient : ℚ
  betaDirectionalDerivative : ℚ
  matterMass : ℚ
  dilatonDecayConstant : ℚ
  ultravioletCutoff : ℚ
  scatteringEnergy : ℚ
  totalCrossSection : ℚ
  imaginaryForwardAmplitude : ℚ
  imaginaryDispersionIntegrand : ℚ
  crossSectionDispersionIntegrand : ℚ
  normalizedPositiveCrossSectionIntegral : ℚ
  ultravioletCrossSectionTail : ℚ
  intermediateCrossSectionTail : ℚ
  infraredCrossSectionTail : ℚ
  forwardFourDilatonSCoefficient : ℚ
  weylAnomalyUltraviolet : ℚ
  weylAnomalyInfrared : ℚ
  weylFlatAmplitudeContribution : ℚ
  invariantFlatAmplitudeContribution : ℚ
  schemeCountertermFlatAmplitudeContribution : ℚ
  cardyUltravioletValue : ℚ
  cardyIntermediateValue : ℚ
  cardyInfraredValue : ℚ
  unitaryTheory : Bool
  nontrivialFlow : Bool
  endpointFixedPointsEstablished : Bool
  endpointIdentificationEstablished : Bool
  runningMonotonicityEstablished : Bool
  strictEndpointDecreaseEstablished : Bool
  localStressTensorConserved : Bool
  traceIsBetaOperatorContraction : Bool
  positiveDefiniteCouplingMetric : Bool
  correlatorIdentitiesEstablished : Bool
  pointwiseDecreaseIntegrated : Bool
  fixedPointVirasoroIdentification : Bool
  nearFixedPointGradientApproximationEstablished : Bool
  globalGradientFlowEstablished : Bool
  physicalNambuGoldstoneDilaton : Bool
  weakSpectatorDilatonIntroduced : Bool
  matterMassCompensatorReplacement : Bool
  originalMatterDynamicsRecovered : Bool
  operatorialWeylAnomalyRemoved : Bool
  totalAnomalyMatchingIncludesDilaton : Bool
  flatEulerAnomalyTermUniversal : Bool
  flatWeylAnomalyContributionAbsent : Bool
  invariantFourDerivativeContributionAbsent : Bool
  removableContactTermDoesNotAffectScattering : Bool
  physicalCosmologicalConstantVanishing : Bool
  physicalCosmologicalConstantTuned : Bool
  amplitudeAnalyticityAssumed : Bool
  forwardCrossingSymmetryAssumed : Bool
  highEnergyContourCloses : Bool
  unsubtractedDispersionConverges : Bool
  opticalTheoremEstablished : Bool
  positiveCrossSectionEstablished : Bool
  nontrivialDilatonScatteringEstablished : Bool
  dispersiveRunningTailConstructed : Bool
  cardyEndpointsAgree : Bool
  cardyIntermediateIdentificationEstablished : Bool
  fourDimensionalWeylMonotonicityEstablished : Bool
  correlatorOnlyProofEstablished : Bool
  oddDimensionalAnalogueEstablished : Bool

def physicalZamolodchikov1986LocalCReadout : PhysicalRGEndpointReadout where
  source := .zamolodchikov1986TwoDimensionalCTheorem
  anomaly := .virasoroCentralCharge
  construction := .localStressTensorCorrelator
  flowOrigin := .localTwoDimensionalRenormalizableTheory
  spacetimeDimension := 2
  ultravioletScale := 10
  intermediateScale := 2
  infraredScale := 1
  ultravioletAnomaly := 3
  intermediateRunningValue := 2
  infraredAnomaly := 1
  stressTensorCoefficient := 4
  betaComponent := 1 / 2
  betaHContraction := 1 / 4
  betaMetricContraction := 1 / 2
  couplingMetric := 2
  couplingMetricInverse := 1 / 2
  cFunctionGradient := -12
  betaDirectionalDerivative := -6
  matterMass := 0
  dilatonDecayConstant := 0
  ultravioletCutoff := 0
  scatteringEnergy := 0
  totalCrossSection := 0
  imaginaryForwardAmplitude := 0
  imaginaryDispersionIntegrand := 0
  crossSectionDispersionIntegrand := 0
  normalizedPositiveCrossSectionIntegral := 0
  ultravioletCrossSectionTail := 0
  intermediateCrossSectionTail := 0
  infraredCrossSectionTail := 0
  forwardFourDilatonSCoefficient := 0
  weylAnomalyUltraviolet := 0
  weylAnomalyInfrared := 0
  weylFlatAmplitudeContribution := 0
  invariantFlatAmplitudeContribution := 0
  schemeCountertermFlatAmplitudeContribution := 0
  cardyUltravioletValue := 0
  cardyIntermediateValue := 0
  cardyInfraredValue := 0
  unitaryTheory := true
  nontrivialFlow := true
  endpointFixedPointsEstablished := true
  endpointIdentificationEstablished := true
  runningMonotonicityEstablished := true
  strictEndpointDecreaseEstablished := true
  localStressTensorConserved := true
  traceIsBetaOperatorContraction := true
  positiveDefiniteCouplingMetric := true
  correlatorIdentitiesEstablished := true
  pointwiseDecreaseIntegrated := true
  fixedPointVirasoroIdentification := true
  nearFixedPointGradientApproximationEstablished := true
  globalGradientFlowEstablished := false
  physicalNambuGoldstoneDilaton := false
  weakSpectatorDilatonIntroduced := false
  matterMassCompensatorReplacement := false
  originalMatterDynamicsRecovered := false
  operatorialWeylAnomalyRemoved := false
  totalAnomalyMatchingIncludesDilaton := false
  flatEulerAnomalyTermUniversal := false
  flatWeylAnomalyContributionAbsent := false
  invariantFourDerivativeContributionAbsent := false
  removableContactTermDoesNotAffectScattering := false
  physicalCosmologicalConstantVanishing := false
  physicalCosmologicalConstantTuned := false
  amplitudeAnalyticityAssumed := false
  forwardCrossingSymmetryAssumed := false
  highEnergyContourCloses := false
  unsubtractedDispersionConverges := false
  opticalTheoremEstablished := false
  positiveCrossSectionEstablished := false
  nontrivialDilatonScatteringEstablished := false
  dispersiveRunningTailConstructed := false
  cardyEndpointsAgree := false
  cardyIntermediateIdentificationEstablished := false
  fourDimensionalWeylMonotonicityEstablished := false
  correlatorOnlyProofEstablished := false
  oddDimensionalAnalogueEstablished := false

def physicalKomargodski2011RelevantDeformationReadout :
    PhysicalRGEndpointReadout where
  source := .komargodskiSchwimmer2011FourDimensionalATheorem
  anomaly := .fourDimensionalEulerA
  construction := .positiveDilatonCrossSectionTail
  flowOrigin := .compensatedRelevantMatterDeformation
  spacetimeDimension := 4
  ultravioletScale := 100
  intermediateScale := 5
  infraredScale := 1
  ultravioletAnomaly := 3 / 2
  intermediateRunningValue := 5 / 4
  infraredAnomaly := 1
  stressTensorCoefficient := 0
  betaComponent := 0
  betaHContraction := 0
  betaMetricContraction := 0
  couplingMetric := 0
  couplingMetricInverse := 0
  cFunctionGradient := 0
  betaDirectionalDerivative := 0
  matterMass := 1
  dilatonDecayConstant := 10
  ultravioletCutoff := 100
  scatteringEnergy := 5
  totalCrossSection := 1 / 5
  imaginaryForwardAmplitude := 1
  imaginaryDispersionIntegrand := 1 / 125
  crossSectionDispersionIntegrand := 1 / 125
  normalizedPositiveCrossSectionIntegral := 1 / 2
  ultravioletCrossSectionTail := 0
  intermediateCrossSectionTail := 1 / 4
  infraredCrossSectionTail := 1 / 2
  forwardFourDilatonSCoefficient := 1 / 10000
  weylAnomalyUltraviolet := 2
  weylAnomalyInfrared := 3
  weylFlatAmplitudeContribution := 0
  invariantFlatAmplitudeContribution := 0
  schemeCountertermFlatAmplitudeContribution := 0
  cardyUltravioletValue := 3 / 2
  cardyIntermediateValue := 4 / 3
  cardyInfraredValue := 1
  unitaryTheory := true
  nontrivialFlow := true
  endpointFixedPointsEstablished := true
  endpointIdentificationEstablished := true
  runningMonotonicityEstablished := true
  strictEndpointDecreaseEstablished := true
  localStressTensorConserved := false
  traceIsBetaOperatorContraction := false
  positiveDefiniteCouplingMetric := false
  correlatorIdentitiesEstablished := false
  pointwiseDecreaseIntegrated := false
  fixedPointVirasoroIdentification := false
  nearFixedPointGradientApproximationEstablished := false
  globalGradientFlowEstablished := false
  physicalNambuGoldstoneDilaton := false
  weakSpectatorDilatonIntroduced := true
  matterMassCompensatorReplacement := true
  originalMatterDynamicsRecovered := true
  operatorialWeylAnomalyRemoved := true
  totalAnomalyMatchingIncludesDilaton := true
  flatEulerAnomalyTermUniversal := true
  flatWeylAnomalyContributionAbsent := true
  invariantFourDerivativeContributionAbsent := true
  removableContactTermDoesNotAffectScattering := true
  physicalCosmologicalConstantVanishing := true
  physicalCosmologicalConstantTuned := true
  amplitudeAnalyticityAssumed := true
  forwardCrossingSymmetryAssumed := true
  highEnergyContourCloses := true
  unsubtractedDispersionConverges := true
  opticalTheoremEstablished := true
  positiveCrossSectionEstablished := true
  nontrivialDilatonScatteringEstablished := true
  dispersiveRunningTailConstructed := true
  cardyEndpointsAgree := true
  cardyIntermediateIdentificationEstablished := false
  fourDimensionalWeylMonotonicityEstablished := false
  correlatorOnlyProofEstablished := false
  oddDimensionalAnalogueEstablished := false

def physicalKomargodski2011ModuliFlowReadout : PhysicalRGEndpointReadout :=
  { physicalKomargodski2011RelevantDeformationReadout with
      flowOrigin := .spontaneouslyBrokenConformalModuli
      physicalNambuGoldstoneDilaton := true
      weakSpectatorDilatonIntroduced := false
      matterMassCompensatorReplacement := false
      originalMatterDynamicsRecovered := false
      operatorialWeylAnomalyRemoved := false
      physicalCosmologicalConstantTuned := false }

structure PhysicalRGFreeScalarAppendixReadout where
  mass : ℚ
  spectatorDecayConstant : ℚ
  cutoff : ℚ
  pairProductionThreshold : ℚ
  piSquaredScaledUltravioletEulerAnomaly : ℚ
  piSquaredScaledInfraredEulerAnomaly : ℚ
  piSquaredScaledFourDerivativeCoefficient : ℚ
  compensatedMassReplacementEstablished : Bool
  oneLoopExpansionEstablished : Bool
  internalDilatonLoopsSuppressed : Bool
  positiveCrossSectionBranchCutEstablished : Bool

def physicalKomargodski2011FreeMassiveScalarAppendixReadout :
    PhysicalRGFreeScalarAppendixReadout where
  mass := 1
  spectatorDecayConstant := 10
  cutoff := 100
  pairProductionThreshold := 4
  piSquaredScaledUltravioletEulerAnomaly := 1 / 5760
  piSquaredScaledInfraredEulerAnomaly := 0
  piSquaredScaledFourDerivativeCoefficient := 1 / 2880
  compensatedMassReplacementEstablished := true
  oneLoopExpansionEstablished := true
  internalDilatonLoopsSuppressed := true
  positiveCrossSectionBranchCutEstablished := true

def PhysicalCommonRGEndpointDecreaseAt
    (readout : PhysicalRGEndpointReadout) : Prop :=
  readout.unitaryTheory = true ∧
    readout.nontrivialFlow = true ∧
      readout.endpointFixedPointsEstablished = true ∧
        readout.endpointIdentificationEstablished = true ∧
          readout.infraredScale < readout.intermediateScale ∧
            readout.intermediateScale < readout.ultravioletScale ∧
              readout.infraredAnomaly < readout.intermediateRunningValue ∧
                readout.intermediateRunningValue < readout.ultravioletAnomaly ∧
                  readout.runningMonotonicityEstablished = true ∧
                    readout.strictEndpointDecreaseEstablished = true ∧
                      selectedSemanticsModel.NonvacuousRGEndpointMonotonicityAt

def PhysicalZamolodchikovLocalCAt
    (readout : PhysicalRGEndpointReadout) : Prop :=
  readout.source = .zamolodchikov1986TwoDimensionalCTheorem ∧
    readout.anomaly = .virasoroCentralCharge ∧
      readout.construction = .localStressTensorCorrelator ∧
        readout.flowOrigin = .localTwoDimensionalRenormalizableTheory ∧
          readout.spacetimeDimension = 2 ∧
            PhysicalCommonRGEndpointDecreaseAt readout ∧
              readout.localStressTensorConserved = true ∧
                readout.traceIsBetaOperatorContraction = true ∧
                  readout.positiveDefiniteCouplingMetric = true ∧
                    readout.correlatorIdentitiesEstablished = true ∧
                      0 < readout.couplingMetric ∧
                        0 < readout.betaComponent ∧
                          readout.betaMetricContraction =
                              readout.betaComponent ^ 2 *
                                readout.couplingMetric ∧
                            readout.intermediateRunningValue =
                                readout.stressTensorCoefficient +
                                  4 * readout.betaHContraction -
                                    6 * readout.betaMetricContraction ∧
                              readout.betaDirectionalDerivative =
                                  readout.betaComponent *
                                    readout.cFunctionGradient ∧
                                readout.betaDirectionalDerivative =
                                    -12 * readout.betaMetricContraction ∧
                                  readout.betaDirectionalDerivative < 0 ∧
                                    readout.couplingMetricInverse *
                                        readout.couplingMetric = 1 ∧
                                      readout.betaComponent =
                                          -(1 / 12 : ℚ) *
                                            readout.couplingMetricInverse *
                                              readout.cFunctionGradient ∧
                                        readout.pointwiseDecreaseIntegrated = true ∧
                                          readout.fixedPointVirasoroIdentification = true ∧
                                            readout.nearFixedPointGradientApproximationEstablished = true ∧
                                              readout.globalGradientFlowEstablished = false ∧
                                                readout.weakSpectatorDilatonIntroduced = false

def PhysicalKomargodskiDilatonOriginAt
    (readout : PhysicalRGEndpointReadout) : Prop :=
  match readout.flowOrigin with
  | .localTwoDimensionalRenormalizableTheory => False
  | .spontaneouslyBrokenConformalModuli =>
      readout.physicalNambuGoldstoneDilaton = true ∧
        readout.weakSpectatorDilatonIntroduced = false ∧
          readout.matterMassCompensatorReplacement = false ∧
            readout.physicalCosmologicalConstantTuned = false
  | .compensatedRelevantMatterDeformation =>
      0 < readout.matterMass ∧
        readout.matterMass < readout.dilatonDecayConstant ∧
          readout.matterMass < readout.scatteringEnergy ∧
            readout.scatteringEnergy < readout.ultravioletCutoff ∧
              readout.physicalNambuGoldstoneDilaton = false ∧
                readout.weakSpectatorDilatonIntroduced = true ∧
                  readout.matterMassCompensatorReplacement = true ∧
                    readout.originalMatterDynamicsRecovered = true ∧
                      readout.operatorialWeylAnomalyRemoved = true ∧
                        readout.physicalCosmologicalConstantTuned = true

def PhysicalKomargodskiDispersiveAAt
    (readout : PhysicalRGEndpointReadout) : Prop :=
  readout.source = .komargodskiSchwimmer2011FourDimensionalATheorem ∧
    readout.anomaly = .fourDimensionalEulerA ∧
      readout.construction = .positiveDilatonCrossSectionTail ∧
        readout.spacetimeDimension = 4 ∧
          PhysicalCommonRGEndpointDecreaseAt readout ∧
            PhysicalKomargodskiDilatonOriginAt readout ∧
              0 < readout.dilatonDecayConstant ∧
                readout.totalAnomalyMatchingIncludesDilaton = true ∧
                  readout.flatEulerAnomalyTermUniversal = true ∧
                    readout.flatWeylAnomalyContributionAbsent = true ∧
                      readout.invariantFourDerivativeContributionAbsent = true ∧
                        readout.removableContactTermDoesNotAffectScattering = true ∧
                          readout.physicalCosmologicalConstantVanishing = true ∧
                            readout.weylFlatAmplitudeContribution = 0 ∧
                              readout.invariantFlatAmplitudeContribution = 0 ∧
                                readout.schemeCountertermFlatAmplitudeContribution = 0 ∧
                                  readout.forwardFourDilatonSCoefficient =
                                      2 * (readout.ultravioletAnomaly -
                                        readout.infraredAnomaly) /
                                          readout.dilatonDecayConstant ^ 4 ∧
                                    readout.amplitudeAnalyticityAssumed = true ∧
                                      readout.forwardCrossingSymmetryAssumed = true ∧
                                        readout.highEnergyContourCloses = true ∧
                                          readout.unsubtractedDispersionConverges = true ∧
                                            readout.opticalTheoremEstablished = true ∧
                                              0 < readout.scatteringEnergy ∧
                                                0 < readout.totalCrossSection ∧
                                                  readout.imaginaryForwardAmplitude =
                                                      readout.scatteringEnergy *
                                                        readout.totalCrossSection ∧
                                                    readout.imaginaryDispersionIntegrand =
                                                        readout.imaginaryForwardAmplitude /
                                                          readout.scatteringEnergy ^ 3 ∧
                                                      readout.crossSectionDispersionIntegrand =
                                                          readout.totalCrossSection /
                                                            readout.scatteringEnergy ^ 2 ∧
                                                        readout.imaginaryDispersionIntegrand =
                                                            readout.crossSectionDispersionIntegrand ∧
                                                          readout.positiveCrossSectionEstablished = true ∧
                                                            readout.nontrivialDilatonScatteringEstablished = true ∧
                                                              readout.ultravioletAnomaly -
                                                                  readout.infraredAnomaly =
                                                                    readout.normalizedPositiveCrossSectionIntegral ∧
                                                                0 < readout.normalizedPositiveCrossSectionIntegral ∧
                                                                  readout.dispersiveRunningTailConstructed = true ∧
                                                                    readout.ultravioletCrossSectionTail = 0 ∧
                                                                      readout.intermediateRunningValue =
                                                                          readout.ultravioletAnomaly -
                                                                            readout.intermediateCrossSectionTail ∧
                                                                        readout.infraredAnomaly =
                                                                            readout.ultravioletAnomaly -
                                                                              readout.infraredCrossSectionTail ∧
                                                                          readout.ultravioletCrossSectionTail <
                                                                              readout.intermediateCrossSectionTail ∧
                                                                            readout.intermediateCrossSectionTail <
                                                                                readout.infraredCrossSectionTail ∧
                                                                              readout.cardyEndpointsAgree = true ∧
                                                                                readout.cardyUltravioletValue =
                                                                                    readout.ultravioletAnomaly ∧
                                                                                  readout.cardyInfraredValue =
                                                                                      readout.infraredAnomaly ∧
                                                                                    readout.cardyIntermediateValue ≠
                                                                                        readout.intermediateRunningValue ∧
                                                                                      readout.cardyIntermediateIdentificationEstablished = false ∧
                                                                                        readout.weylAnomalyUltraviolet <
                                                                                            readout.weylAnomalyInfrared ∧
                                                                                          readout.fourDimensionalWeylMonotonicityEstablished = false ∧
                                                                                            readout.globalGradientFlowEstablished = false ∧
                                                                                              readout.correlatorOnlyProofEstablished = false ∧
                                                                                                readout.oddDimensionalAnalogueEstablished = false

def PhysicalRGFreeScalarAppendixAt
    (readout : PhysicalRGFreeScalarAppendixReadout) : Prop :=
  0 < readout.mass ∧
    readout.mass < readout.spectatorDecayConstant ∧
      readout.spectatorDecayConstant < readout.cutoff ∧
        readout.pairProductionThreshold = 4 * readout.mass ^ 2 ∧
          0 < readout.piSquaredScaledUltravioletEulerAnomaly ∧
            readout.piSquaredScaledInfraredEulerAnomaly = 0 ∧
              readout.piSquaredScaledFourDerivativeCoefficient =
                  2 * readout.piSquaredScaledUltravioletEulerAnomaly ∧
                readout.compensatedMassReplacementEstablished = true ∧
                  readout.oneLoopExpansionEstablished = true ∧
                    readout.internalDilatonLoopsSuppressed = true ∧
                      readout.positiveCrossSectionBranchCutEstablished = true

def PhysicalSourceRGEndpointAt
    (source : PhysicalRGEndpointSource)
    (readout : PhysicalRGEndpointReadout) : Prop :=
  readout.source = source ∧
    PhysicalCommonRGEndpointDecreaseAt readout ∧
      ((source = .zamolodchikov1986TwoDimensionalCTheorem ∧
          PhysicalZamolodchikovLocalCAt readout) ∨
        (source = .komargodskiSchwimmer2011FourDimensionalATheorem ∧
          PhysicalKomargodskiDispersiveAAt readout))

def physicalRGEndpointSourceBridges :
    PhysicalRGEndpointSource → List PhysicalRGEndpointSourceBridge
  | .zamolodchikov1986TwoDimensionalCTheorem =>
      [.zamolodchikovLocalStressTensorTraceIsBetaOperatorContraction,
        .zamolodchikovCorrelatorCombinationRetainsFourAndMinusSixCoefficients,
        .zamolodchikovPositiveMetricGivesMinusTwelveBetaQuadratic,
        .zamolodchikovIntegrationTransfersPointwiseDecreaseToEndpoints,
        .zamolodchikovFixedPointsRecoverVirasoroCentralCharge,
        .zamolodchikovGradientFormulaIsOnlyNearFixedPointAtDisplayedAccuracy]
  | .komargodskiSchwimmer2011FourDimensionalATheorem =>
      [.komargodskiModuliDilatonIsPhysicalNambuGoldstoneMode,
        .komargodskiRelevantFlowRequiresWeakSpectatorCompensator,
        .komargodskiEulerAnomalyAloneControlsFlatFourDilatonAmplitude,
        .komargodskiWeylAndCountertermContributionsDropOutOnShell,
        .komargodskiAnalyticCrossingContourAndOpticalTheoremAreIndependent,
        .komargodskiPositiveCrossSectionConstructsDispersiveRunningTail,
        .komargodskiAnomalyMatchingIncludesDilatonAtBothEndpoints,
        .komargodskiCardySphereAgreesOnlyAtConformalEndpoints,
        .komargodskiGlobalGradientAndOddDimensionalQuestionsRemainOpen]

def physicalRGEndpointInterpretationPossibility :
    PossibilityStatusContext
      PhysicalRGEndpointInterpretiveClaim PhysicalRGEndpointSource where
  consideredPossibleAt
    | .nearFixedGradientFormulaEstablishesGlobalGradientFlow,
        .zamolodchikov1986TwoDimensionalCTheorem => True
    | .twoDimensionalCentralChargeEqualsFourDimensionalEulerAnomaly,
        .zamolodchikov1986TwoDimensionalCTheorem => True
    | .fourDimensionalDispersiveRunningProvesGradientFlow,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | .cardySphereQuantityEqualsDilatonTailAtEveryScale,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | .fourDimensionalWeylAnomalyIsMonotone,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | .positiveCrossSectionWithoutOpticalBridgeProvesEulerDecrease,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | .correlatorOnlyFourDimensionalProofWasEstablished,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | .threeDimensionalAnalogueWasEstablished,
        .komargodskiSchwimmer2011FourDimensionalATheorem => True
    | _, _ => False

def physicalRGEndpointInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalRGEndpointInterpretiveClaim PhysicalRGEndpointSource where
  establishedAt claim _ := claim = .selectedSourceEndpointDecreaseIsEstablished

def physicalZamolodchikovWrongDimensionControl :=
  { physicalZamolodchikov1986LocalCReadout with spacetimeDimension := 4 }

def physicalZamolodchikovEulerAnomalySubstitutionControl :=
  { physicalZamolodchikov1986LocalCReadout with anomaly := .fourDimensionalEulerA }

def physicalZamolodchikovMissingStressConservationControl :=
  { physicalZamolodchikov1986LocalCReadout with
      localStressTensorConserved := false }

def physicalZamolodchikovMissingTraceBetaBridgeControl :=
  { physicalZamolodchikov1986LocalCReadout with
      traceIsBetaOperatorContraction := false }

def physicalZamolodchikovMissingPositiveMetricControl :=
  { physicalZamolodchikov1986LocalCReadout with
      positiveDefiniteCouplingMetric := false }

def physicalZamolodchikovZeroBetaControl :=
  { physicalZamolodchikov1986LocalCReadout with betaComponent := 0 }

def physicalZamolodchikovWrongCFunctionCombinationControl :=
  { physicalZamolodchikov1986LocalCReadout with betaHContraction := 0 }

def physicalZamolodchikovWrongMinusTwelveContractionControl :=
  { physicalZamolodchikov1986LocalCReadout with betaDirectionalDerivative := -5 }

def physicalZamolodchikovMissingIntegrationBridgeControl :=
  { physicalZamolodchikov1986LocalCReadout with
      pointwiseDecreaseIntegrated := false }

def physicalZamolodchikovMissingVirasoroIdentificationControl :=
  { physicalZamolodchikov1986LocalCReadout with
      fixedPointVirasoroIdentification := false }

def physicalZamolodchikovClaimedGlobalGradientControl :=
  { physicalZamolodchikov1986LocalCReadout with
      globalGradientFlowEstablished := true }

def physicalKomargodskiWrongDimensionControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      spacetimeDimension := 2 }

def physicalKomargodskiWeylAnomalySubstitutionControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      anomaly := .fourDimensionalWeylC }

def physicalKomargodskiMissingSpectatorControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      weakSpectatorDilatonIntroduced := false }

def physicalKomargodskiStrongSpectatorCouplingControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      dilatonDecayConstant := 1 }

def physicalKomargodskiMissingCompensatorReplacementControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      matterMassCompensatorReplacement := false }

def physicalKomargodskiMissingTotalAnomalyMatchingControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      totalAnomalyMatchingIncludesDilaton := false }

def physicalKomargodskiMissingAnalyticityControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      amplitudeAnalyticityAssumed := false }

def physicalKomargodskiMissingContourClosureControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      highEnergyContourCloses := false }

def physicalKomargodskiMissingDispersionConvergenceControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      unsubtractedDispersionConverges := false }

def physicalKomargodskiMissingOpticalTheoremControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      opticalTheoremEstablished := false }

def physicalKomargodskiWrongOpticalWeightControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      imaginaryForwardAmplitude := 1 / 5 }

def physicalKomargodskiZeroCrossSectionControl :=
  { physicalKomargodski2011RelevantDeformationReadout with totalCrossSection := 0 }

def physicalKomargodskiMissingNontrivialScatteringControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      nontrivialDilatonScatteringEstablished := false }

def physicalKomargodskiWrongFourDilatonCoefficientControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      forwardFourDilatonSCoefficient := 1 / 20000 }

def physicalKomargodskiWeylFlatAmplitudeContributionControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      weylFlatAmplitudeContribution := 1 }

def physicalKomargodskiSchemeContactContributionControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      schemeCountertermFlatAmplitudeContribution := 1 }

def physicalKomargodskiWrongDispersionSumRuleControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      normalizedPositiveCrossSectionIntegral := 1 / 3 }

def physicalKomargodskiWrongIntermediateTailControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      intermediateCrossSectionTail := 1 / 3 }

def physicalKomargodskiCardyIntermediateIdentificationControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      cardyIntermediateValue := 5 / 4
      cardyIntermediateIdentificationEstablished := true }

def physicalKomargodskiClaimedGlobalGradientControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      globalGradientFlowEstablished := true }

def physicalKomargodskiClaimedWeylMonotonicityControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      fourDimensionalWeylMonotonicityEstablished := true }

def physicalKomargodskiClaimedCorrelatorOnlyProofControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      correlatorOnlyProofEstablished := true }

def physicalKomargodskiClaimedOddDimensionalAnalogueControl :=
  { physicalKomargodski2011RelevantDeformationReadout with
      oddDimensionalAnalogueEstablished := true }

def physicalKomargodskiModuliSpectatorSubstitutionControl :=
  { physicalKomargodski2011ModuliFlowReadout with
      weakSpectatorDilatonIntroduced := true }

def physicalKomargodskiModuliMissingNambuGoldstoneControl :=
  { physicalKomargodski2011ModuliFlowReadout with
      physicalNambuGoldstoneDilaton := false }

def physicalKomargodskiFreeScalarWrongThresholdControl :=
  { physicalKomargodski2011FreeMassiveScalarAppendixReadout with
      pairProductionThreshold := 2 }

def physicalKomargodskiFreeScalarWrongAnomalyCoefficientControl :=
  { physicalKomargodski2011FreeMassiveScalarAppendixReadout with
      piSquaredScaledFourDerivativeCoefficient := 1 / 5760 }

def physicalKomargodskiFreeScalarUnsuppressedDilatonLoopsControl :=
  { physicalKomargodski2011FreeMassiveScalarAppendixReadout with
      internalDilatonLoopsSuppressed := false }

theorem physical_zamolodchikov_local_c_theorem_is_nonvacuous :
    PhysicalSourceRGEndpointAt .zamolodchikov1986TwoDimensionalCTheorem
        physicalZamolodchikov1986LocalCReadout ∧
      PhysicalZamolodchikovLocalCAt physicalZamolodchikov1986LocalCReadout := by
  have common : PhysicalCommonRGEndpointDecreaseAt
      physicalZamolodchikov1986LocalCReadout := by
    norm_num [PhysicalCommonRGEndpointDecreaseAt,
      physicalZamolodchikov1986LocalCReadout,
      selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity]
  have source : PhysicalZamolodchikovLocalCAt
      physicalZamolodchikov1986LocalCReadout := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalZamolodchikov1986LocalCReadout]
  exact ⟨⟨rfl, common, Or.inl ⟨rfl, source⟩⟩, source⟩

theorem physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous :
    PhysicalSourceRGEndpointAt
        .komargodskiSchwimmer2011FourDimensionalATheorem
          physicalKomargodski2011RelevantDeformationReadout ∧
      PhysicalKomargodskiDispersiveAAt
        physicalKomargodski2011RelevantDeformationReadout := by
  have common : PhysicalCommonRGEndpointDecreaseAt
      physicalKomargodski2011RelevantDeformationReadout := by
    norm_num [PhysicalCommonRGEndpointDecreaseAt,
      physicalKomargodski2011RelevantDeformationReadout,
      selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity]
  have origin : PhysicalKomargodskiDilatonOriginAt
      physicalKomargodski2011RelevantDeformationReadout := by
    norm_num [PhysicalKomargodskiDilatonOriginAt,
      physicalKomargodski2011RelevantDeformationReadout]
  have source : PhysicalKomargodskiDispersiveAAt
      physicalKomargodski2011RelevantDeformationReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, origin, ?_⟩
    norm_num [physicalKomargodski2011RelevantDeformationReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem physical_komargodski_moduli_flow_a_theorem_is_nonvacuous :
    PhysicalSourceRGEndpointAt
        .komargodskiSchwimmer2011FourDimensionalATheorem
          physicalKomargodski2011ModuliFlowReadout ∧
      PhysicalKomargodskiDispersiveAAt
        physicalKomargodski2011ModuliFlowReadout := by
  have common : PhysicalCommonRGEndpointDecreaseAt
      physicalKomargodski2011ModuliFlowReadout := by
    norm_num [PhysicalCommonRGEndpointDecreaseAt,
      physicalKomargodski2011ModuliFlowReadout,
      physicalKomargodski2011RelevantDeformationReadout,
      selected_semantics_model_exhibits_nonvacuous_rg_endpoint_monotonicity]
  have origin : PhysicalKomargodskiDilatonOriginAt
      physicalKomargodski2011ModuliFlowReadout := by
    norm_num [PhysicalKomargodskiDilatonOriginAt,
      physicalKomargodski2011ModuliFlowReadout,
      physicalKomargodski2011RelevantDeformationReadout]
  have source : PhysicalKomargodskiDispersiveAAt
      physicalKomargodski2011ModuliFlowReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, origin, ?_⟩
    norm_num [physicalKomargodski2011ModuliFlowReadout,
      physicalKomargodski2011RelevantDeformationReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem physical_komargodski_free_scalar_appendix_is_nonvacuous :
    PhysicalRGFreeScalarAppendixAt
      physicalKomargodski2011FreeMassiveScalarAppendixReadout := by
  norm_num [PhysicalRGFreeScalarAppendixAt,
    physicalKomargodski2011FreeMassiveScalarAppendixReadout]

theorem local_c_function_requires_positive_metric_minus_twelve_identity_and_fixed_point_bridge :
    PhysicalZamolodchikovLocalCAt physicalZamolodchikov1986LocalCReadout ∧
      physicalZamolodchikov1986LocalCReadout.betaMetricContraction = 1 / 2 ∧
        physicalZamolodchikov1986LocalCReadout.cFunctionGradient = -12 ∧
          physicalZamolodchikov1986LocalCReadout.betaDirectionalDerivative = -6 ∧
            ¬PhysicalZamolodchikovLocalCAt
                physicalZamolodchikovWrongDimensionControl ∧
              ¬PhysicalZamolodchikovLocalCAt
                  physicalZamolodchikovEulerAnomalySubstitutionControl ∧
                ¬PhysicalZamolodchikovLocalCAt
                    physicalZamolodchikovMissingStressConservationControl ∧
                  ¬PhysicalZamolodchikovLocalCAt
                      physicalZamolodchikovMissingTraceBetaBridgeControl ∧
                    ¬PhysicalZamolodchikovLocalCAt
                        physicalZamolodchikovMissingPositiveMetricControl ∧
                      ¬PhysicalZamolodchikovLocalCAt
                          physicalZamolodchikovZeroBetaControl ∧
                        ¬PhysicalZamolodchikovLocalCAt
                            physicalZamolodchikovWrongCFunctionCombinationControl ∧
                          ¬PhysicalZamolodchikovLocalCAt
                              physicalZamolodchikovWrongMinusTwelveContractionControl ∧
                            ¬PhysicalZamolodchikovLocalCAt
                                physicalZamolodchikovMissingIntegrationBridgeControl ∧
                              ¬PhysicalZamolodchikovLocalCAt
                                  physicalZamolodchikovMissingVirasoroIdentificationControl ∧
                                ¬PhysicalZamolodchikovLocalCAt
                                  physicalZamolodchikovClaimedGlobalGradientControl := by
  obtain ⟨_, source⟩ := physical_zamolodchikov_local_c_theorem_is_nonvacuous
  refine ⟨source, by norm_num [physicalZamolodchikov1986LocalCReadout],
    by norm_num [physicalZamolodchikov1986LocalCReadout],
    by norm_num [physicalZamolodchikov1986LocalCReadout], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalZamolodchikovLocalCAt,
      PhysicalCommonRGEndpointDecreaseAt,
      physicalZamolodchikovWrongDimensionControl,
      physicalZamolodchikovEulerAnomalySubstitutionControl,
      physicalZamolodchikovMissingStressConservationControl,
      physicalZamolodchikovMissingTraceBetaBridgeControl,
      physicalZamolodchikovMissingPositiveMetricControl,
      physicalZamolodchikovZeroBetaControl,
      physicalZamolodchikovWrongCFunctionCombinationControl,
      physicalZamolodchikovWrongMinusTwelveContractionControl,
      physicalZamolodchikovMissingIntegrationBridgeControl,
      physicalZamolodchikovMissingVirasoroIdentificationControl,
      physicalZamolodchikovClaimedGlobalGradientControl,
      physicalZamolodchikov1986LocalCReadout]
  all_goals simp_all

theorem relevant_deformation_requires_weak_compensator_and_independent_dispersive_bridges :
    PhysicalKomargodskiDispersiveAAt
        physicalKomargodski2011RelevantDeformationReadout ∧
      physicalKomargodski2011RelevantDeformationReadout.forwardFourDilatonSCoefficient =
          1 / 10000 ∧
        physicalKomargodski2011RelevantDeformationReadout.imaginaryDispersionIntegrand =
            1 / 125 ∧
          physicalKomargodski2011RelevantDeformationReadout.crossSectionDispersionIntegrand =
              1 / 125 ∧
            ¬PhysicalKomargodskiDispersiveAAt
                physicalKomargodskiWrongDimensionControl ∧
              ¬PhysicalKomargodskiDispersiveAAt
                  physicalKomargodskiWeylAnomalySubstitutionControl ∧
                ¬PhysicalKomargodskiDispersiveAAt
                    physicalKomargodskiMissingSpectatorControl ∧
                  ¬PhysicalKomargodskiDispersiveAAt
                      physicalKomargodskiStrongSpectatorCouplingControl ∧
                    ¬PhysicalKomargodskiDispersiveAAt
                        physicalKomargodskiMissingCompensatorReplacementControl ∧
                      ¬PhysicalKomargodskiDispersiveAAt
                          physicalKomargodskiMissingTotalAnomalyMatchingControl ∧
                        ¬PhysicalKomargodskiDispersiveAAt
                            physicalKomargodskiMissingAnalyticityControl ∧
                          ¬PhysicalKomargodskiDispersiveAAt
                              physicalKomargodskiMissingContourClosureControl ∧
                            ¬PhysicalKomargodskiDispersiveAAt
                                physicalKomargodskiMissingDispersionConvergenceControl ∧
                              ¬PhysicalKomargodskiDispersiveAAt
                                  physicalKomargodskiMissingOpticalTheoremControl ∧
                                ¬PhysicalKomargodskiDispersiveAAt
                                    physicalKomargodskiWrongOpticalWeightControl ∧
                                  ¬PhysicalKomargodskiDispersiveAAt
                                      physicalKomargodskiZeroCrossSectionControl ∧
                                    ¬PhysicalKomargodskiDispersiveAAt
                                      physicalKomargodskiMissingNontrivialScatteringControl := by
  obtain ⟨_, source⟩ :=
    physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalKomargodskiDispersiveAAt,
      PhysicalKomargodskiDilatonOriginAt,
      PhysicalCommonRGEndpointDecreaseAt,
      physicalKomargodskiWrongDimensionControl,
      physicalKomargodskiWeylAnomalySubstitutionControl,
      physicalKomargodskiMissingSpectatorControl,
      physicalKomargodskiStrongSpectatorCouplingControl,
      physicalKomargodskiMissingCompensatorReplacementControl,
      physicalKomargodskiMissingTotalAnomalyMatchingControl,
      physicalKomargodskiMissingAnalyticityControl,
      physicalKomargodskiMissingContourClosureControl,
      physicalKomargodskiMissingDispersionConvergenceControl,
      physicalKomargodskiMissingOpticalTheoremControl,
      physicalKomargodskiWrongOpticalWeightControl,
      physicalKomargodskiZeroCrossSectionControl,
      physicalKomargodskiMissingNontrivialScatteringControl,
      physicalKomargodski2011RelevantDeformationReadout]
  all_goals simp_all

theorem euler_anomaly_sum_rule_requires_universal_flat_amplitude_and_positive_cross_section :
    PhysicalKomargodskiDispersiveAAt
        physicalKomargodski2011RelevantDeformationReadout ∧
      physicalKomargodski2011RelevantDeformationReadout.ultravioletAnomaly -
          physicalKomargodski2011RelevantDeformationReadout.infraredAnomaly =
            1 / 2 ∧
        physicalKomargodski2011RelevantDeformationReadout.weylFlatAmplitudeContribution =
            0 ∧
          physicalKomargodski2011RelevantDeformationReadout.schemeCountertermFlatAmplitudeContribution =
              0 ∧
            ¬PhysicalKomargodskiDispersiveAAt
                physicalKomargodskiWrongFourDilatonCoefficientControl ∧
              ¬PhysicalKomargodskiDispersiveAAt
                  physicalKomargodskiWeylFlatAmplitudeContributionControl ∧
                ¬PhysicalKomargodskiDispersiveAAt
                    physicalKomargodskiSchemeContactContributionControl ∧
                  ¬PhysicalKomargodskiDispersiveAAt
                      physicalKomargodskiWrongDispersionSumRuleControl ∧
                    ¬PhysicalKomargodskiDispersiveAAt
                      physicalKomargodskiWrongIntermediateTailControl := by
  obtain ⟨_, source⟩ :=
    physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalKomargodskiDispersiveAAt,
      physicalKomargodskiWrongFourDilatonCoefficientControl,
      physicalKomargodskiWeylFlatAmplitudeContributionControl,
      physicalKomargodskiSchemeContactContributionControl,
      physicalKomargodskiWrongDispersionSumRuleControl,
      physicalKomargodskiWrongIntermediateTailControl,
      physicalKomargodski2011RelevantDeformationReadout]

theorem moduli_dilaton_and_relevant_flow_spectator_are_distinct_physical_routes :
    PhysicalKomargodskiDispersiveAAt physicalKomargodski2011ModuliFlowReadout ∧
      PhysicalKomargodskiDispersiveAAt
          physicalKomargodski2011RelevantDeformationReadout ∧
        physicalKomargodski2011ModuliFlowReadout.physicalNambuGoldstoneDilaton =
            true ∧
          physicalKomargodski2011ModuliFlowReadout.weakSpectatorDilatonIntroduced =
              false ∧
            physicalKomargodski2011RelevantDeformationReadout.weakSpectatorDilatonIntroduced =
                true ∧
              ¬PhysicalKomargodskiDispersiveAAt
                  physicalKomargodskiModuliSpectatorSubstitutionControl ∧
                ¬PhysicalKomargodskiDispersiveAAt
                  physicalKomargodskiModuliMissingNambuGoldstoneControl := by
  obtain ⟨_, moduli⟩ := physical_komargodski_moduli_flow_a_theorem_is_nonvacuous
  obtain ⟨_, relevant⟩ :=
    physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous
  refine ⟨moduli, relevant, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalKomargodskiDispersiveAAt,
      PhysicalKomargodskiDilatonOriginAt,
      physicalKomargodskiModuliSpectatorSubstitutionControl,
      physicalKomargodskiModuliMissingNambuGoldstoneControl,
      physicalKomargodski2011ModuliFlowReadout,
      physicalKomargodski2011RelevantDeformationReadout]

theorem appendix_scalar_threshold_and_anomaly_coefficient_require_weak_compensator :
    PhysicalRGFreeScalarAppendixAt
        physicalKomargodski2011FreeMassiveScalarAppendixReadout ∧
      physicalKomargodski2011FreeMassiveScalarAppendixReadout.pairProductionThreshold =
          4 ∧
        physicalKomargodski2011FreeMassiveScalarAppendixReadout.piSquaredScaledUltravioletEulerAnomaly =
            1 / 5760 ∧
          physicalKomargodski2011FreeMassiveScalarAppendixReadout.piSquaredScaledFourDerivativeCoefficient =
              1 / 2880 ∧
            ¬PhysicalRGFreeScalarAppendixAt
                physicalKomargodskiFreeScalarWrongThresholdControl ∧
              ¬PhysicalRGFreeScalarAppendixAt
                  physicalKomargodskiFreeScalarWrongAnomalyCoefficientControl ∧
                ¬PhysicalRGFreeScalarAppendixAt
                  physicalKomargodskiFreeScalarUnsuppressedDilatonLoopsControl := by
  refine ⟨physical_komargodski_free_scalar_appendix_is_nonvacuous, rfl, by
    norm_num [physicalKomargodski2011FreeMassiveScalarAppendixReadout], by
    norm_num [physicalKomargodski2011FreeMassiveScalarAppendixReadout], ?_, ?_,
    ?_⟩ <;>
    norm_num [PhysicalRGFreeScalarAppendixAt,
      physicalKomargodskiFreeScalarWrongThresholdControl,
      physicalKomargodskiFreeScalarWrongAnomalyCoefficientControl,
      physicalKomargodskiFreeScalarUnsuppressedDilatonLoopsControl,
      physicalKomargodski2011FreeMassiveScalarAppendixReadout]

theorem monotone_a_does_not_identify_cardy_running_weyl_anomaly_or_global_gradient :
    PhysicalKomargodskiDispersiveAAt
        physicalKomargodski2011RelevantDeformationReadout ∧
      physicalKomargodski2011RelevantDeformationReadout.intermediateRunningValue =
          5 / 4 ∧
        physicalKomargodski2011RelevantDeformationReadout.cardyIntermediateValue =
            4 / 3 ∧
          physicalKomargodski2011RelevantDeformationReadout.weylAnomalyUltraviolet =
              2 ∧
            physicalKomargodski2011RelevantDeformationReadout.weylAnomalyInfrared =
                3 ∧
              ¬PhysicalKomargodskiDispersiveAAt
                  physicalKomargodskiCardyIntermediateIdentificationControl ∧
                ¬PhysicalKomargodskiDispersiveAAt
                    physicalKomargodskiClaimedGlobalGradientControl ∧
                  ¬PhysicalKomargodskiDispersiveAAt
                      physicalKomargodskiClaimedWeylMonotonicityControl ∧
                    ¬PhysicalKomargodskiDispersiveAAt
                        physicalKomargodskiClaimedCorrelatorOnlyProofControl ∧
                      ¬PhysicalKomargodskiDispersiveAAt
                        physicalKomargodskiClaimedOddDimensionalAnalogueControl := by
  obtain ⟨_, source⟩ :=
    physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], by
    norm_num [physicalKomargodski2011RelevantDeformationReadout], rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalKomargodskiDispersiveAAt,
      physicalKomargodskiCardyIntermediateIdentificationControl,
      physicalKomargodskiClaimedGlobalGradientControl,
      physicalKomargodskiClaimedWeylMonotonicityControl,
      physicalKomargodskiClaimedCorrelatorOnlyProofControl,
      physicalKomargodskiClaimedOddDimensionalAnalogueControl,
      physicalKomargodski2011RelevantDeformationReadout]

theorem rg_endpoint_source_overclaims_remain_epistemically_open :
    physicalRGEndpointInterpretationPossibility.TentativeAt
        physicalRGEndpointInterpretationEstablishment
          .nearFixedGradientFormulaEstablishesGlobalGradientFlow
            .zamolodchikov1986TwoDimensionalCTheorem ∧
      physicalRGEndpointInterpretationPossibility.TentativeAt
          physicalRGEndpointInterpretationEstablishment
            .twoDimensionalCentralChargeEqualsFourDimensionalEulerAnomaly
              .zamolodchikov1986TwoDimensionalCTheorem ∧
        physicalRGEndpointInterpretationPossibility.TentativeAt
            physicalRGEndpointInterpretationEstablishment
              .fourDimensionalDispersiveRunningProvesGradientFlow
                .komargodskiSchwimmer2011FourDimensionalATheorem ∧
          physicalRGEndpointInterpretationPossibility.TentativeAt
              physicalRGEndpointInterpretationEstablishment
                .cardySphereQuantityEqualsDilatonTailAtEveryScale
                  .komargodskiSchwimmer2011FourDimensionalATheorem ∧
            physicalRGEndpointInterpretationPossibility.TentativeAt
                physicalRGEndpointInterpretationEstablishment
                  .fourDimensionalWeylAnomalyIsMonotone
                    .komargodskiSchwimmer2011FourDimensionalATheorem ∧
              physicalRGEndpointInterpretationPossibility.TentativeAt
                  physicalRGEndpointInterpretationEstablishment
                    .correlatorOnlyFourDimensionalProofWasEstablished
                      .komargodskiSchwimmer2011FourDimensionalATheorem ∧
                physicalRGEndpointInterpretationPossibility.TentativeAt
                    physicalRGEndpointInterpretationEstablishment
                      .threeDimensionalAnalogueWasEstablished
                        .komargodskiSchwimmer2011FourDimensionalATheorem := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalRGEndpointInterpretationPossibility,
    physicalRGEndpointInterpretationEstablishment]

theorem
    rg_endpoints_distinguish_two_dimensional_c_functions_four_dimensional_dilaton_dispersion_and_open_scope :
    PhysicalSourceRGEndpointAt .zamolodchikov1986TwoDimensionalCTheorem
        physicalZamolodchikov1986LocalCReadout ∧
      PhysicalSourceRGEndpointAt
          .komargodskiSchwimmer2011FourDimensionalATheorem
            physicalKomargodski2011RelevantDeformationReadout ∧
        PhysicalSourceRGEndpointAt
            .komargodskiSchwimmer2011FourDimensionalATheorem
              physicalKomargodski2011ModuliFlowReadout ∧
          PhysicalRGFreeScalarAppendixAt
              physicalKomargodski2011FreeMassiveScalarAppendixReadout ∧
            physicalZamolodchikov1986LocalCReadout.spacetimeDimension = 2 ∧
              physicalKomargodski2011RelevantDeformationReadout.spacetimeDimension =
                  4 ∧
                physicalZamolodchikov1986LocalCReadout.betaDirectionalDerivative =
                    -6 ∧
                  physicalKomargodski2011RelevantDeformationReadout.normalizedPositiveCrossSectionIntegral =
                      1 / 2 ∧
                    physicalKomargodski2011RelevantDeformationReadout.cardyIntermediateIdentificationEstablished =
                        false ∧
                      physicalKomargodski2011RelevantDeformationReadout.globalGradientFlowEstablished =
                          false ∧
                        physicalKomargodski2011RelevantDeformationReadout.oddDimensionalAnalogueEstablished =
                            false := by
  obtain ⟨zamolodchikov, _⟩ :=
    physical_zamolodchikov_local_c_theorem_is_nonvacuous
  obtain ⟨relevant, _⟩ :=
    physical_komargodski_relevant_deformation_a_theorem_is_nonvacuous
  obtain ⟨moduli, _⟩ := physical_komargodski_moduli_flow_a_theorem_is_nonvacuous
  refine ⟨zamolodchikov, relevant, moduli,
    physical_komargodski_free_scalar_appendix_is_nonvacuous, rfl, rfl, by
      norm_num [physicalZamolodchikov1986LocalCReadout], by
      norm_num [physicalKomargodski2011RelevantDeformationReadout], rfl, rfl,
    rfl⟩

end Countermodels

end RGEndpointMonotonicityContext

end PhysicsLogic.Framework
