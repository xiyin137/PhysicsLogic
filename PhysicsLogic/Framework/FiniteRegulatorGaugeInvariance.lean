import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.SymmetryAndGauge
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic.NormNum

/-!
# Finite-Regulator Gauge Invariance

Wilson 1974 and Creutz 1980 independently use the same narrow inference. A
gauge theory is defined at a selected finite regulator with compact gauge-field
integration, a selected action quantity, and a selected closed observable. A
paper-local calculation proves that the action and observable are invariant
under the gauge redundancy. A separate bridge identifies the compact regulated
construction as requiring no gauge fixing.

The proof-free model retains the four physical indices and all nine relation
families used by this inference. Its theory/model/world grounding is
independent of route completion. Gauge invariance becomes representative-
independent physical value only under separately supplied representation-
existence and orbit-completeness premises.

Source-sensitive countermodels retain Wilson's compact Abelian endpoint
transformation, angular-link rescaling, and oriented plaquette cancellation
separately from Creutz's SU(2) endpoint multiplication, reversed-link
inverse, conjugated closed-loop trace, invariant Haar measure, and optional
gauge-fixing penalty. They distinguish selected orbit completeness from a
global orbit-classification theorem, and finite-cutoff invariance from
confinement, Lorentz symmetry, or continuum existence.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.SymmetryAndGauge
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uRegulator uMathematicalState uPhysicalState uQuantity uValue
  uTheory uWorld uDerivation

/--
Proof-free data selected by one finite-regulator gauge calculation. Besides
the four physical indices, it retains the three representation relations and
the six regulated-gauge relation families used by the shared route.
-/
structure FiniteRegulatorGaugeCalculationModel
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  description : Description
  regulator : Regulator
  action : Quantity
  observable : Quantity
  representation :
    RepresentationContext MathematicalState PhysicalState Quantity Value
  descriptionAt : Regulator → Description
  finiteRegulatorAt : Description → Regulator → Prop
  gaugeActionQuantityAt : Description → Quantity → Prop
  closedGaugeObservableAt : Description → Quantity → Prop
  compactGaugeIntegrationAt : Description → Prop
  gaugeFixingUnnecessaryAt : Description → Prop

/--
Proof-free constraint selecting one exact finite-regulator gauge calculation.
It stores no route-applicability, invariance, or no-gauge-fixing proof.
-/
structure FiniteRegulatorGaugeConstraint
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  calculation :
    FiniteRegulatorGaugeCalculationModel
      Description Regulator MathematicalState PhysicalState Quantity Value

/--
Source-sensitive constraint pairing the exact selected calculation with one
typed paper-local derivation and its proposition-valued realization relation.
It contains no proof that the derivation or shared route obtains.
-/
structure FiniteRegulatorGaugeDerivationConstraint
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue)
    (Derivation : Type uDerivation) where
  gaugeConstraint :
    FiniteRegulatorGaugeConstraint
      Description Regulator MathematicalState PhysicalState Quantity Value
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The selected finite-regulator action-and-closed-observable phenomenon explained
by the shared route. Its four indices are data, not realized outputs.
-/
structure FiniteRegulatorGaugePhenomenon
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (Quantity : Type uQuantity) where
  description : Description
  regulator : Regulator
  action : Quantity
  observable : Quantity

namespace FiniteRegulatorGaugeCalculationModel

/-- The exact proof-free constraint selected by this calculation. -/
def selectedFiniteRegulatorGaugeConstraint
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    FiniteRegulatorGaugeConstraint
      Description Regulator MathematicalState PhysicalState Quantity Value where
  calculation := calculation

/-- The selected source-sensitive version of the finite-regulator constraint. -/
def selectedFiniteRegulatorGaugeDerivationConstraint
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    FiniteRegulatorGaugeDerivationConstraint
      Description Regulator MathematicalState PhysicalState Quantity Value
        Derivation where
  gaugeConstraint := calculation.selectedFiniteRegulatorGaugeConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated phenomenon selected by this calculation. -/
def selectedFiniteRegulatorGaugePhenomenon
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    FiniteRegulatorGaugePhenomenon Description Regulator Quantity where
  description := calculation.description
  regulator := calculation.regulator
  action := calculation.action
  observable := calculation.observable

/--
Direct physical content of the finite-regulator route. Unlike the
implication-valued calculation and interpretation bridge, this proposition
requires the selected regulated setup and all three route outputs to hold at
one actual calculation model.
-/
def NonvacuousFiniteRegulatorGaugeInvarianceAt
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    Prop :=
  calculation.descriptionAt calculation.regulator = calculation.description ∧
    calculation.finiteRegulatorAt
        calculation.description calculation.regulator ∧
      calculation.gaugeActionQuantityAt
          calculation.description calculation.action ∧
        calculation.closedGaugeObservableAt
            calculation.description calculation.observable ∧
          calculation.compactGaugeIntegrationAt calculation.description ∧
            calculation.representation.InvariantQuantity calculation.action ∧
              calculation.representation.InvariantQuantity
                  calculation.observable ∧
                calculation.gaugeFixingUnnecessaryAt calculation.description

/--
The stronger physical-value lane is nonvacuous only at an actually represented
physical state. The orbit and representative-independent values are scoped to
that same state rather than supplied by empty universal laws.
-/
def NonvacuousOrbitCompletePhysicalGaugeValuesAt
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    Prop :=
  calculation.NonvacuousFiniteRegulatorGaugeInvarianceAt ∧
    ∃ physical,
      calculation.representation.HasRepresentativeAt physical ∧
        calculation.representation.RepresentativesShareRedundancyOrbitAt
            physical ∧
          calculation.representation.ValueIsPhysicalAt
              calculation.action physical ∧
            calculation.representation.ValueIsPhysicalAt
              calculation.observable physical

end FiniteRegulatorGaugeCalculationModel

/-- A theory using one exact selected regulated-gauge model. -/
structure FiniteRegulatorGaugeTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  theory : Theory
  calculation :
    FiniteRegulatorGaugeCalculationModel
      Description Regulator MathematicalState PhysicalState Quantity Value

/-- A represented finite-regulator gauge situation. -/
structure FiniteRegulatorGaugeWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  world : World
  calculation :
    FiniteRegulatorGaugeCalculationModel
      Description Regulator MathematicalState PhysicalState Quantity Value

/--
Every proposition retained by the shared finite-regulator route and its
strictly stronger orbit-completeness extension.
-/
inductive FiniteRegulatorGaugeClaim where
  | selectedFiniteRegulatorGaugeData
  | selectedFiniteRegulatorGaugeSetup
  | finiteGaugeConstructionSetup
  | gaugeInvarianceCalculation
  | gaugeFixingInterpretationBridge
  | finiteRegulatorGaugeRouteApplicable
  | actionInvariant
  | closedObservableInvariant
  | gaugeFixingUnnecessary
  | establishedFiniteRegulatorGaugeInvariance
  | representativesShareRedundancyOrbit
  | actionValueRepresentativeIndependent
  | observableValueRepresentativeIndependent
  | orbitCompletePhysicalGaugeValues
deriving DecidableEq, Repr

/--
Paper-local meanings for an exact selected model. Theory use and physical-world
representation are independent bridges; neither contains the technical route.
-/
structure FiniteRegulatorGaugeInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  theoryUsesFiniteGaugeModel :
    Theory →
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value →
      Prop
  finiteGaugeModelRepresentsWorld :
    FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value →
      World → Prop
  theoryClaim :
    Theory →
      FiniteRegulatorGaugeCalculationModel
          Description Regulator MathematicalState PhysicalState Quantity Value →
        FiniteRegulatorGaugeClaim → Prop
  physicalClaim :
    World →
      FiniteRegulatorGaugeCalculationModel
          Description Regulator MathematicalState PhysicalState Quantity Value →
        FiniteRegulatorGaugeClaim → Prop

def finiteRegulatorGaugeTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (theory : Theory)
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    FiniteRegulatorGaugeTheory
      Theory Description Regulator MathematicalState PhysicalState Quantity
        Value :=
  ⟨theory, calculation⟩

def finiteRegulatorGaugeWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (world : World)
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    FiniteRegulatorGaugeWorld
      World Description Regulator MathematicalState PhysicalState Quantity
        Value :=
  ⟨world, calculation⟩

/-- Neutral semantics shared by the two finite-cutoff gauge constructions. -/
structure FiniteRegulatorGaugeInvarianceContext
    (Description : Type uDescription)
    (Regulator : Type uRegulator)
    (MathematicalState : Type uMathematicalState)
    (PhysicalState : Type uPhysicalState)
    (Quantity : Type uQuantity)
    (Value : Type uValue) where
  representation :
    RepresentationContext MathematicalState PhysicalState Quantity Value
  selectedDescription : Description
  selectedRegulator : Regulator
  selectedAction : Quantity
  selectedObservable : Quantity
  descriptionAt : Regulator → Description
  finiteRegulatorAt : Description → Regulator → Prop
  gaugeActionQuantityAt : Description → Quantity → Prop
  closedGaugeObservableAt : Description → Quantity → Prop
  compactGaugeIntegrationAt : Description → Prop
  gaugeFixingUnnecessaryAt : Description → Prop

/-- Construct the exact proof-free model at four declared physical indices. -/
def finiteRegulatorGaugeCalculationModelAt
    {Description : Type uDescription}
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (context :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) :
    FiniteRegulatorGaugeCalculationModel
      Description Regulator MathematicalState PhysicalState Quantity Value where
  description := description
  regulator := regulator
  action := action
  observable := observable
  representation := context.representation
  descriptionAt := context.descriptionAt
  finiteRegulatorAt := context.finiteRegulatorAt
  gaugeActionQuantityAt := context.gaugeActionQuantityAt
  closedGaugeObservableAt := context.closedGaugeObservableAt
  compactGaugeIntegrationAt := context.compactGaugeIntegrationAt
  gaugeFixingUnnecessaryAt := context.gaugeFixingUnnecessaryAt

namespace FiniteRegulatorGaugeInvarianceContext

variable
  {Description : Type uDescription}
  {Regulator : Type uRegulator}
  {MathematicalState : Type uMathematicalState}
  {PhysicalState : Type uPhysicalState}
  {Quantity : Type uQuantity}
  {Value : Type uValue}
  (context :
    FiniteRegulatorGaugeInvarianceContext
      Description Regulator MathematicalState PhysicalState Quantity Value)

/-- The unique four-index gauge calculation selected by this context. -/
def selectedCalculation :
    FiniteRegulatorGaugeCalculationModel
      Description Regulator MathematicalState PhysicalState Quantity Value :=
  finiteRegulatorGaugeCalculationModelAt context
    context.selectedDescription context.selectedRegulator
      context.selectedAction context.selectedObservable

/--
The model is exactly the context-selected calculation. This does not assert
that any route premise or conclusion is true.
-/
def SelectedFiniteRegulatorGaugeDataAt
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    Prop :=
  calculation = context.selectedCalculation

def FiniteGaugeConstructionSetupAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.descriptionAt regulator = description ∧
    context.finiteRegulatorAt description regulator ∧
      context.gaugeActionQuantityAt description action ∧
        context.closedGaugeObservableAt description observable ∧
          context.compactGaugeIntegrationAt description

/--
Exact selected model identity together with the actual finite-regulator
construction used by that model. This setup contains no invariance or
no-gauge-fixing output.
-/
def SelectedFiniteRegulatorGaugeSetupAt
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    Prop :=
  context.SelectedFiniteRegulatorGaugeDataAt calculation ∧
    context.FiniteGaugeConstructionSetupAt
      calculation.description calculation.regulator calculation.action
        calculation.observable

/-- Paper-local exact-invariance calculation for the selected quantities. -/
def GaugeInvarianceCalculationAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.FiniteGaugeConstructionSetupAt
      description regulator action observable →
    context.representation.InvariantQuantity action ∧
      context.representation.InvariantQuantity observable

/--
Separate interpretation from compact regulated integration and exact
invariance to the absence of a required gauge-fixing term.
-/
def GaugeFixingInterpretationBridgeAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.FiniteGaugeConstructionSetupAt
      description regulator action observable →
    context.representation.InvariantQuantity action →
    context.representation.InvariantQuantity observable →
      context.gaugeFixingUnnecessaryAt description

def FiniteRegulatorGaugeRouteApplicableAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.SelectedFiniteRegulatorGaugeDataAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) ∧
    context.FiniteGaugeConstructionSetupAt
        description regulator action observable ∧
      context.GaugeInvarianceCalculationAt
        description regulator action observable ∧
      context.GaugeFixingInterpretationBridgeAt
        description regulator action observable

/--
The exact selected finite-regulator setup together with the three realized
outputs. The implication-valued calculation and interpretation bridge are
reconstructible, but are not stored as premises of the established result.
-/
def EstablishedFiniteRegulatorGaugeInvarianceAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.SelectedFiniteRegulatorGaugeSetupAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) ∧
    context.representation.InvariantQuantity action ∧
    context.representation.InvariantQuantity observable ∧
        context.gaugeFixingUnnecessaryAt description

def toStructuralExplanationContext
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    StructuralExplanationContext
      (FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
      (FiniteRegulatorGaugeConstraint
        Description Regulator MathematicalState PhysicalState Quantity Value)
      (FiniteRegulatorGaugePhenomenon Description Regulator Quantity)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint = calculation.selectedFiniteRegulatorGaugeConstraint ∧
        regime = () ∧
          context.SelectedFiniteRegulatorGaugeDataAt candidate ∧
            context.FiniteRegulatorGaugeRouteApplicableAt
              candidate.description candidate.regulator candidate.action
                candidate.observable
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon = calculation.selectedFiniteRegulatorGaugePhenomenon ∧
        regime = () ∧
          candidate.NonvacuousFiniteRegulatorGaugeInvarianceAt

def DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value) :
    Prop :=
  (context.toStructuralExplanationContext calculation).StructurallyExplains
    calculation calculation.selectedFiniteRegulatorGaugePhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
      (FiniteRegulatorGaugeDerivationConstraint
        Description Regulator MathematicalState PhysicalState Quantity Value
          Derivation)
      (FiniteRegulatorGaugePhenomenon Description Regulator Quantity)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          calculation.selectedFiniteRegulatorGaugeDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext calculation).satisfies
              candidate calculation.selectedFiniteRegulatorGaugeConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext calculation).phenomenonObtains

def DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains).StructurallyExplains
    calculation calculation.selectedFiniteRegulatorGaugePhenomenon ()

theorem established_invariance_iff_selected_setup_and_outputs
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity} :
    context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable ↔
      context.SelectedFiniteRegulatorGaugeSetupAt
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable) ∧
        context.representation.InvariantQuantity action ∧
          context.representation.InvariantQuantity observable ∧
            context.gaugeFixingUnnecessaryAt description :=
  Iff.rfl

/--
The stronger physical-value result records the extra orbit-completeness
premise needed to pass from redundancy invariance to representative
independence.
-/
def OrbitCompletePhysicalGaugeValuesAt
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.EstablishedFiniteRegulatorGaugeInvarianceAt
      description regulator action observable ∧
    context.representation.RepresentativesShareRedundancyOrbit ∧
      context.representation.ValueIsPhysical action ∧
        context.representation.ValueIsPhysical observable

/-- Exact proposition-valued meaning of every shared claim. -/
def FiniteRegulatorGaugeClaimHoldsAt
    (calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (claim : FiniteRegulatorGaugeClaim) : Prop :=
  match claim with
  | .selectedFiniteRegulatorGaugeData =>
      context.SelectedFiniteRegulatorGaugeDataAt calculation
  | .selectedFiniteRegulatorGaugeSetup =>
      context.SelectedFiniteRegulatorGaugeSetupAt calculation
  | .finiteGaugeConstructionSetup =>
      context.FiniteGaugeConstructionSetupAt
        calculation.description calculation.regulator calculation.action
          calculation.observable
  | .gaugeInvarianceCalculation =>
      context.GaugeInvarianceCalculationAt
        calculation.description calculation.regulator calculation.action
          calculation.observable
  | .gaugeFixingInterpretationBridge =>
      context.GaugeFixingInterpretationBridgeAt
        calculation.description calculation.regulator calculation.action
          calculation.observable
  | .finiteRegulatorGaugeRouteApplicable =>
      context.FiniteRegulatorGaugeRouteApplicableAt
        calculation.description calculation.regulator calculation.action
          calculation.observable
  | .actionInvariant =>
      context.representation.InvariantQuantity calculation.action
  | .closedObservableInvariant =>
      context.representation.InvariantQuantity calculation.observable
  | .gaugeFixingUnnecessary =>
      context.gaugeFixingUnnecessaryAt calculation.description
  | .establishedFiniteRegulatorGaugeInvariance =>
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        calculation.description calculation.regulator calculation.action
          calculation.observable
  | .representativesShareRedundancyOrbit =>
      context.representation.RepresentativesShareRedundancyOrbit
  | .actionValueRepresentativeIndependent =>
      context.representation.ValueIsPhysical calculation.action
  | .observableValueRepresentativeIndependent =>
      context.representation.ValueIsPhysical calculation.observable
  | .orbitCompletePhysicalGaugeValues =>
      context.OrbitCompletePhysicalGaugeValuesAt
        calculation.description calculation.regulator calculation.action
          calculation.observable

/-- Exactly the claims established without orbit completeness. -/
def FiniteRegulatorGaugeRouteEstablishesClaim :
    FiniteRegulatorGaugeClaim → Prop
  | .selectedFiniteRegulatorGaugeData => True
  | .selectedFiniteRegulatorGaugeSetup => True
  | .finiteGaugeConstructionSetup => True
  | .gaugeInvarianceCalculation => True
  | .gaugeFixingInterpretationBridge => True
  | .finiteRegulatorGaugeRouteApplicable => True
  | .actionInvariant => True
  | .closedObservableInvariant => True
  | .gaugeFixingUnnecessary => True
  | .establishedFiniteRegulatorGaugeInvariance => True
  | .representativesShareRedundancyOrbit => False
  | .actionValueRepresentativeIndependent => False
  | .observableValueRepresentativeIndependent => False
  | .orbitCompletePhysicalGaugeValues => False

/--
Interpret an exact calculation without identifying it with its containing
theory or represented finite-regulator world. Model membership requires exact
semantic retention but no technical-route premise.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value) :
    TheoryModelContext
      (FiniteRegulatorGaugeWorld
        World Description Regulator MathematicalState PhysicalState Quantity
          Value)
      (FiniteRegulatorGaugeTheory
        Theory Description Regulator MathematicalState PhysicalState Quantity
          Value)
      (FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
      FiniteRegulatorGaugeClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedFiniteRegulatorGaugeSetupAt calculation ∧
        interpretation.theoryUsesFiniteGaugeModel theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedFiniteRegulatorGaugeSetupAt calculation ∧
        interpretation.finiteGaugeModelRepresentsWorld calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedFiniteRegulatorGaugeDataAt calculation ∧
      context.FiniteRegulatorGaugeClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesFiniteGaugeModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.finiteGaugeModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    (theory : Theory)
    (world : World)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  let calculation :=
    finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation (finiteRegulatorGaugeTheoryAt theory calculation) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation (finiteRegulatorGaugeWorldAt world calculation) ())

def TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    (theory : Theory)
    (world : World)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.EstablishedFiniteRegulatorGaugeInvarianceAt
      description regulator action observable ∧
    context.TheoryModelGroundingAt
      interpretation theory world description regulator action observable

def TheoryModelGroundedPhysicalGaugeValuesAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    (theory : Theory)
    (world : World)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity) : Prop :=
  context.OrbitCompletePhysicalGaugeValuesAt
      description regulator action observable ∧
    context.TheoryModelGroundingAt
      interpretation theory world description regulator action observable

theorem setup_calculation_and_bridge_make_route_applicable
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (selected :
      context.SelectedFiniteRegulatorGaugeDataAt
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable))
    (setup :
      context.FiniteGaugeConstructionSetupAt
        description regulator action observable)
    (calculation :
      context.GaugeInvarianceCalculationAt
        description regulator action observable)
    (bridge :
      context.GaugeFixingInterpretationBridgeAt
        description regulator action observable) :
    context.FiniteRegulatorGaugeRouteApplicableAt
      description regulator action observable :=
  ⟨selected, setup, calculation, bridge⟩

theorem applicable_route_establishes_finite_regulator_gauge_invariance
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (applicable :
      context.FiniteRegulatorGaugeRouteApplicableAt
        description regulator action observable) :
    context.EstablishedFiniteRegulatorGaugeInvarianceAt
      description regulator action observable := by
  have route := applicable
  rcases applicable with ⟨selected, setup, calculation, bridge⟩
  have invariant := calculation setup
  exact
    ⟨⟨selected, setup⟩, invariant.1, invariant.2,
      bridge setup invariant.1 invariant.2⟩

/--
The raw selected route directly realizes the model-native phenomenon without
passing through the output-led established wrapper.
-/
theorem
    applicable_route_establishes_nonvacuous_finite_regulator_gauge_invariance
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (applicable :
      context.FiniteRegulatorGaugeRouteApplicableAt
        description regulator action observable) :
    (finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable)
        |>.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  rcases applicable with ⟨_selected, setup, calculation, bridge⟩
  have invariant := calculation setup
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2, invariant.1, invariant.2,
      bridge setup invariant.1 invariant.2⟩

/-- The raw selected route structurally explains its selected phenomenon. -/
theorem
    applicable_route_realizes_structural_finite_regulator_gauge_invariance_explanation
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (applicable :
      context.FiniteRegulatorGaugeRouteApplicableAt
        description regulator action observable) :
    context.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) := by
  let calculation :=
    finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation calculation.selectedFiniteRegulatorGaugeConstraint
      calculation.selectedFiniteRegulatorGaugePhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable.1, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateSelected, candidateRoute⟩
    have sameModel :
        calculation =
          finiteRegulatorGaugeCalculationModelAt
            context calculation.description calculation.regulator
              calculation.action calculation.observable := by
      calc
        calculation = context.selectedCalculation := candidateSelected
        _ =
            finiteRegulatorGaugeCalculationModelAt
              context calculation.description calculation.regulator
                calculation.action calculation.observable :=
          candidateRoute.1.symm
    have direct :=
      context
        |>.applicable_route_establishes_nonvacuous_finite_regulator_gauge_invariance
          candidateRoute
    have nonvacuous :
        calculation.NonvacuousFiniteRegulatorGaugeInvarianceAt :=
      sameModel.symm ▸ direct
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized paper derivation and the raw shared route explain the selected
phenomenon without consuming the established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_finite_regulator_gauge_invariance_explanation
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FiniteRegulatorGaugeRouteApplicableAt
        description regulator action observable) :
    context.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable)
      sourceDerivation derivationObtains := by
  let calculation :=
    finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
      (calculation.selectedFiniteRegulatorGaugeDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedFiniteRegulatorGaugePhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable.1, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateSelected, candidateRoute⟩
    have sameModel :
        calculation =
          finiteRegulatorGaugeCalculationModelAt
            context calculation.description calculation.regulator
              calculation.action calculation.observable := by
      calc
        calculation = context.selectedCalculation := candidateSelected
        _ =
            finiteRegulatorGaugeCalculationModelAt
              context calculation.description calculation.regulator
                calculation.action calculation.observable :=
          candidateRoute.1.symm
    have direct :=
      context
        |>.applicable_route_establishes_nonvacuous_finite_regulator_gauge_invariance
          candidateRoute
    have nonvacuous :
        calculation.NonvacuousFiniteRegulatorGaugeInvarianceAt :=
      sameModel.symm ▸ direct
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_finite_regulator_gauge_invariance_explanation_exposes_derivation
    {calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_finite_regulator_gauge_invariance_explanation_entails_ordinary_explanation
    {calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
      calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation calculation.selectedFiniteRegulatorGaugeConstraint
      calculation.selectedFiniteRegulatorGaugePhenomenon ()
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨candidateEq, _constraint, _regime, candidateSelected, candidateRoute⟩
    have sameModel :
        candidate =
          finiteRegulatorGaugeCalculationModelAt
            context candidate.description candidate.regulator
              candidate.action candidate.observable := by
      calc
        candidate = context.selectedCalculation := candidateSelected
        _ =
            finiteRegulatorGaugeCalculationModelAt
              context candidate.description candidate.regulator
                candidate.action candidate.observable :=
          candidateRoute.1.symm
    have direct :=
      context
        |>.applicable_route_establishes_nonvacuous_finite_regulator_gauge_invariance
          candidateRoute
    exact
      ⟨candidateEq, rfl, rfl, sameModel.symm ▸ direct⟩

/-- Structural explanation entails the direct realized regulated phenomenon. -/
theorem
    structural_finite_regulator_gauge_invariance_explanation_entails_nonvacuous_invariance
    {calculation :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    (explanation :
      context.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        calculation) :
    calculation.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext calculation)
      calculation calculation.selectedFiniteRegulatorGaugePhenomenon ()
        explanation
  exact obtains.2.2.2

theorem established_invariance_exhibits_nonvacuous_finite_regulator_route
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    (finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable)
        |>.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  have setup := established.1.2
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2, established.2.1, established.2.2.1,
      established.2.2.2⟩

theorem established_invariance_and_selected_orbit_exhibit_nonvacuous_physical_values
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (physical : PhysicalState)
    (represented :
      context.representation.HasRepresentativeAt physical)
    (oneOrbit :
      context.representation.RepresentativesShareRedundancyOrbitAt physical) :
    (finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable)
        |>.NonvacuousOrbitCompletePhysicalGaugeValuesAt := by
  have invariant :
      context.representation.InvariantQuantity action ∧
        context.representation.InvariantQuantity observable :=
    ⟨established.2.1, established.2.2.1⟩
  refine
    ⟨context.established_invariance_exhibits_nonvacuous_finite_regulator_route
        established,
      physical, represented, oneOrbit, ?_, ?_⟩
  · exact
      invariant_quantity_is_representation_independent_at
        context.representation action physical represented invariant.1
          oneOrbit
  · exact
      invariant_quantity_is_representation_independent_at
        context.representation observable physical represented invariant.2
          oneOrbit

theorem established_route_exposes_action_and_observable_invariance
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.representation.InvariantQuantity action ∧
      context.representation.InvariantQuantity observable :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_route_exposes_complete_setup
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.FiniteGaugeConstructionSetupAt
      description regulator action observable :=
  established.1.2

theorem established_invariance_exposes_selected_finite_regulator_setup
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.SelectedFiniteRegulatorGaugeSetupAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) :=
  established.1

theorem established_route_exposes_gauge_invariance_calculation
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.GaugeInvarianceCalculationAt
      description regulator action observable := by
  intro _setup
  exact ⟨established.2.1, established.2.2.1⟩

theorem established_route_exposes_gauge_fixing_interpretation
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.GaugeFixingInterpretationBridgeAt
      description regulator action observable := by
  intro _setup _actionInvariant _observableInvariant
  exact established.2.2.2

theorem established_route_exposes_finite_gauge_fixing_free_scope
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.descriptionAt regulator = description ∧
      context.finiteRegulatorAt description regulator ∧
        context.compactGaugeIntegrationAt description ∧
          context.gaugeFixingUnnecessaryAt description :=
  ⟨established.1.2.1, established.1.2.2.1,
    established.1.2.2.2.2.2, established.2.2.2⟩

theorem established_route_exposes_complete_route
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    context.FiniteRegulatorGaugeRouteApplicableAt
      description regulator action observable :=
  ⟨established.1.1, established.1.2,
    context.established_route_exposes_gauge_invariance_calculation established,
    context.established_route_exposes_gauge_fixing_interpretation established⟩

theorem established_route_and_orbit_completeness_make_values_physical
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (represented : context.representation.HasRepresentation)
    (oneOrbit :
      context.representation.RepresentativesShareRedundancyOrbit) :
    context.representation.ValueIsPhysical action ∧
      context.representation.ValueIsPhysical observable := by
  have invariant :=
    context.established_route_exposes_action_and_observable_invariance
      established
  exact
    ⟨invariant_quantity_is_representation_independent
        context.representation action represented invariant.1 oneOrbit,
      invariant_quantity_is_representation_independent
        context.representation observable represented invariant.2 oneOrbit⟩

/-- The completed finite-regulator route realizes its full ten-claim lane. -/
theorem established_invariance_realizes_every_regulated_claim
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable) :
    ∀ claim,
      FiniteRegulatorGaugeRouteEstablishesClaim claim →
        context.FiniteRegulatorGaugeClaimHoldsAt
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable)
          claim := by
  intro claim regulatedClaim
  cases claim with
  | selectedFiniteRegulatorGaugeData => exact established.1.1
  | selectedFiniteRegulatorGaugeSetup => exact established.1
  | finiteGaugeConstructionSetup => exact established.1.2
  | gaugeInvarianceCalculation =>
      exact
        context.established_route_exposes_gauge_invariance_calculation
          established
  | gaugeFixingInterpretationBridge =>
      exact
        context.established_route_exposes_gauge_fixing_interpretation
          established
  | finiteRegulatorGaugeRouteApplicable =>
      exact context.established_route_exposes_complete_route established
  | actionInvariant => exact established.2.1
  | closedObservableInvariant => exact established.2.2.1
  | gaugeFixingUnnecessary => exact established.2.2.2
  | establishedFiniteRegulatorGaugeInvariance => exact established
  | representativesShareRedundancyOrbit =>
      simp [FiniteRegulatorGaugeRouteEstablishesClaim] at regulatedClaim
  | actionValueRepresentativeIndependent =>
      simp [FiniteRegulatorGaugeRouteEstablishesClaim] at regulatedClaim
  | observableValueRepresentativeIndependent =>
      simp [FiniteRegulatorGaugeRouteEstablishesClaim] at regulatedClaim
  | orbitCompletePhysicalGaugeValues =>
      simp [FiniteRegulatorGaugeRouteEstablishesClaim] at regulatedClaim

theorem orbit_complete_physical_values_realize_every_shared_claim
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (physical :
      context.OrbitCompletePhysicalGaugeValuesAt
        description regulator action observable) :
    ∀ claim,
      context.FiniteRegulatorGaugeClaimHoldsAt
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        claim := by
  intro claim
  cases claim with
  | selectedFiniteRegulatorGaugeData => exact physical.1.1.1
  | selectedFiniteRegulatorGaugeSetup => exact physical.1.1
  | finiteGaugeConstructionSetup => exact physical.1.1.2
  | gaugeInvarianceCalculation =>
      exact
        context.established_route_exposes_gauge_invariance_calculation
          physical.1
  | gaugeFixingInterpretationBridge =>
      exact
        context.established_route_exposes_gauge_fixing_interpretation
          physical.1
  | finiteRegulatorGaugeRouteApplicable =>
      exact context.established_route_exposes_complete_route physical.1
  | actionInvariant => exact physical.1.2.1
  | closedObservableInvariant => exact physical.1.2.2.1
  | gaugeFixingUnnecessary => exact physical.1.2.2.2
  | establishedFiniteRegulatorGaugeInvariance => exact physical.1
  | representativesShareRedundancyOrbit => exact physical.2.1
  | actionValueRepresentativeIndependent => exact physical.2.2.1
  | observableValueRepresentativeIndependent => exact physical.2.2.2
  | orbitCompletePhysicalGaugeValues => exact physical

/--
Ground an exact selected finite-regulator setup through explicit paper-local
theory use, world representation, and conditional claim transfer. No
invariance, no-gauge-fixing, or orbit-completeness output is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (selectedSetup :
      context.SelectedFiniteRegulatorGaugeSetupAt
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable))
    (theoryUse :
      interpretation.theoryUsesFiniteGaugeModel theory
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable))
    (worldRepresentation :
      interpretation.finiteGaugeModelRepresentsWorld
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        world)
    (theoryTransfer :
      ∀ claim,
        context.FiniteRegulatorGaugeClaimHoldsAt
            (finiteRegulatorGaugeCalculationModelAt
              context description regulator action observable)
            claim →
          interpretation.theoryClaim theory
            (finiteRegulatorGaugeCalculationModelAt
              context description regulator action observable)
            claim)
    (worldTransfer :
      ∀ claim,
        context.FiniteRegulatorGaugeClaimHoldsAt
            (finiteRegulatorGaugeCalculationModelAt
              context description regulator action observable)
            claim →
          interpretation.physicalClaim world
            (finiteRegulatorGaugeCalculationModelAt
              context description regulator action observable)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world description regulator action observable := by
  let calculation :=
    finiteRegulatorGaugeCalculationModelAt
      context description regulator action observable
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation (finiteRegulatorGaugeTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation (finiteRegulatorGaugeWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem theory_model_grounding_exposes_selected_finite_regulator_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description regulator action observable) :
    context.SelectedFiniteRegulatorGaugeSetupAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) :=
  grounding.1.1.2.1

theorem established_invariance_and_grounding_establish_theory_model_grounded_invariance
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (established :
      context.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description regulator action observable) :
    context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
      interpretation theory world description regulator action observable :=
  ⟨established, grounding⟩

theorem grounded_invariance_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable) :
    context.FiniteRegulatorGaugeRouteApplicableAt
      description regulator action observable :=
  context.established_route_exposes_complete_route grounded.1

theorem grounded_invariance_exposes_selected_finite_regulator_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable) :
    context.SelectedFiniteRegulatorGaugeSetupAt
      (finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable) :=
  context.theory_model_grounding_exposes_selected_finite_regulator_setup
    interpretation grounded.2

theorem grounded_invariance_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable) :
    context.TheoryModelGroundingAt
      interpretation theory world description regulator action observable :=
  grounded.2

theorem grounded_invariance_transfers_every_regulated_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable) :
    ∀ claim,
      FiniteRegulatorGaugeRouteEstablishesClaim claim →
        (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (finiteRegulatorGaugeTheoryAt theory
              (finiteRegulatorGaugeCalculationModelAt
                context description regulator action observable))
            claim ()) ∧
          (context.toTheoryModelContext interpretation
            |>.trueIn
              (finiteRegulatorGaugeWorldAt world
                (finiteRegulatorGaugeCalculationModelAt
                  context description regulator action observable))
              claim ()) := by
  intro claim regulatedClaim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable)
          claim () :=
    ⟨grounded.1.1.1,
      context.established_invariance_realizes_every_regulated_claim
        grounded.1 claim regulatedClaim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        (finiteRegulatorGaugeTheoryAt theory
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable))
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        (finiteRegulatorGaugeWorldAt world
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable))
        claim () modelConclusion grounded.2.2⟩

theorem grounded_invariance_transfers_regulated_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable) :
    let calculation :=
      finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable
    let theoryAt := finiteRegulatorGaugeTheoryAt theory calculation
    let worldAt := finiteRegulatorGaugeWorldAt world calculation
    let semantics := context.toTheoryModelContext interpretation
    (semantics.theoryEntails theoryAt .actionInvariant () ∧
      semantics.trueIn worldAt .actionInvariant ()) ∧
    (semantics.theoryEntails theoryAt .closedObservableInvariant () ∧
      semantics.trueIn worldAt .closedObservableInvariant ()) ∧
    (semantics.theoryEntails theoryAt .gaugeFixingUnnecessary () ∧
      semantics.trueIn worldAt .gaugeFixingUnnecessary ()) := by
  dsimp
  have transfer :=
    context
      |>.grounded_invariance_transfers_every_regulated_claim_to_theory_and_world
        grounded
  exact
    ⟨transfer .actionInvariant trivial,
      transfer .closedObservableInvariant trivial,
      transfer .gaugeFixingUnnecessary trivial⟩

theorem grounded_invariance_and_orbit_completeness_establish_physical_values
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        interpretation theory world description regulator action observable)
    (represented : context.representation.HasRepresentation)
    (oneOrbit :
      context.representation.RepresentativesShareRedundancyOrbit) :
    context.TheoryModelGroundedPhysicalGaugeValuesAt
      interpretation theory world description regulator action observable := by
  have physical :=
    context.established_route_and_orbit_completeness_make_values_physical
      grounded.1 represented oneOrbit
  exact
    ⟨⟨grounded.1, oneOrbit, physical.1, physical.2⟩, grounded.2⟩

theorem grounded_physical_values_transfer_every_shared_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedPhysicalGaugeValuesAt
        interpretation theory world description regulator action observable) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (finiteRegulatorGaugeTheoryAt theory
            (finiteRegulatorGaugeCalculationModelAt
              context description regulator action observable))
          claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (finiteRegulatorGaugeWorldAt world
              (finiteRegulatorGaugeCalculationModelAt
                context description regulator action observable))
            claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable)
          claim () :=
    ⟨grounded.1.1.1.1,
      context.orbit_complete_physical_values_realize_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        (finiteRegulatorGaugeTheoryAt theory
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable))
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        (finiteRegulatorGaugeCalculationModelAt
          context description regulator action observable)
        (finiteRegulatorGaugeWorldAt world
          (finiteRegulatorGaugeCalculationModelAt
            context description regulator action observable))
        claim () modelConclusion grounded.2.2⟩

theorem grounded_physical_values_transfer_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteRegulatorGaugeInterpretation
        Theory World Description Regulator MathematicalState PhysicalState
          Quantity Value}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    (grounded :
      context.TheoryModelGroundedPhysicalGaugeValuesAt
        interpretation theory world description regulator action observable) :
    let calculation :=
      finiteRegulatorGaugeCalculationModelAt
        context description regulator action observable
    let theoryAt := finiteRegulatorGaugeTheoryAt theory calculation
    let worldAt := finiteRegulatorGaugeWorldAt world calculation
    let semantics := context.toTheoryModelContext interpretation
    (semantics.theoryEntails
        theoryAt .actionValueRepresentativeIndependent () ∧
      semantics.trueIn
        worldAt .actionValueRepresentativeIndependent ()) ∧
    (semantics.theoryEntails
        theoryAt .observableValueRepresentativeIndependent () ∧
      semantics.trueIn
        worldAt .observableValueRepresentativeIndependent ()) := by
  dsimp
  have transfer :=
    context
      |>.grounded_physical_values_transfer_every_shared_claim_to_theory_and_world
        grounded
  exact
    ⟨transfer .actionValueRepresentativeIndependent,
      transfer .observableValueRepresentativeIndependent⟩

namespace Countermodels

inductive TestConfiguration where
  | first
  | second
deriving DecidableEq

inductive TestTheory where
  | regulated
deriving DecidableEq

inductive TestWorld where
  | finiteGaugeConstruction
deriving DecidableEq

def allRepresentOneState : TestConfiguration → Unit → Prop :=
  fun _ _ => True

def identityRedundancy :
    TestConfiguration → TestConfiguration → Prop :=
  fun left right => left = right

def setupWithoutActionInvariance :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit TestConfiguration Unit Bool Bool where
  representation :=
    { represents := allRepresentOneState
      relatedByRedundancy := fun _ _ => True
      valueAt := fun quantity configuration =>
        if quantity then configuration = .first else true }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := true
  selectedObservable := false
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => True
  gaugeActionQuantityAt := fun _ quantity => quantity = true
  closedGaugeObservableAt := fun _ quantity => quantity = false
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => False

theorem finite_regulator_setup_does_not_supply_action_invariance :
    setupWithoutActionInvariance.FiniteGaugeConstructionSetupAt
        () () true false ∧
      ¬setupWithoutActionInvariance.representation.InvariantQuantity true := by
  constructor
  · exact ⟨rfl, trivial, rfl, rfl, trivial⟩
  · intro invariant
    have equality := invariant .first .second trivial
    simp [setupWithoutActionInvariance] at equality

def actionInvariantButObservableVariant :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit TestConfiguration Unit Bool Bool where
  representation :=
    { represents := allRepresentOneState
      relatedByRedundancy := fun _ _ => True
      valueAt := fun quantity configuration =>
        if quantity then true else configuration = .first }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := true
  selectedObservable := false
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => True
  gaugeActionQuantityAt := fun _ quantity => quantity = true
  closedGaugeObservableAt := fun _ quantity => quantity = false
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => False

theorem action_invariance_does_not_supply_closed_observable_invariance :
    actionInvariantButObservableVariant.representation.InvariantQuantity true ∧
      ¬actionInvariantButObservableVariant.representation.InvariantQuantity
        false := by
  constructor
  · intro _left _right _related
    simp [actionInvariantButObservableVariant]
  · intro invariant
    have equality := invariant .first .second trivial
    simp [actionInvariantButObservableVariant] at equality

def invarianceWithoutGaugeFixingBridge :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit TestConfiguration Unit Bool Unit where
  representation :=
    { represents := allRepresentOneState
      relatedByRedundancy := fun _ _ => True
      valueAt := fun _ _ => () }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := true
  selectedObservable := false
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => True
  gaugeActionQuantityAt := fun _ quantity => quantity = true
  closedGaugeObservableAt := fun _ quantity => quantity = false
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => False

theorem both_invariances_do_not_supply_gauge_fixing_bridge :
    invarianceWithoutGaugeFixingBridge.representation.InvariantQuantity true ∧
      invarianceWithoutGaugeFixingBridge.representation.InvariantQuantity
          false ∧
        ¬invarianceWithoutGaugeFixingBridge.GaugeFixingInterpretationBridgeAt
          () () true false := by
  constructor
  · intro _left _right _related
    rfl
  constructor
  · intro _left _right _related
    rfl
  · intro bridge
    exact
      bridge ⟨rfl, trivial, rfl, rfl, trivial⟩
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def invariantEmptyRepresentation :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit Unit Unit Unit Unit where
  representation :=
    { represents := fun _ _ => False
      relatedByRedundancy := fun _ _ => True
      valueAt := fun _ _ => () }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := ()
  selectedObservable := ()
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => True
  gaugeActionQuantityAt := fun _ _ => True
  closedGaugeObservableAt := fun _ _ => True
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => True

theorem finite_regulator_invariance_and_orbit_law_without_representation_do_not_make_physical_values :
    invariantEmptyRepresentation.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () () () ∧
      (invariantEmptyRepresentation.representation
        |>.RepresentativesShareRedundancyOrbit) ∧
      ¬invariantEmptyRepresentation.OrbitCompletePhysicalGaugeValuesAt
        () () () () := by
  have invariant :
      invariantEmptyRepresentation.representation.InvariantQuantity () := by
    intro left right related
    rfl
  have established :
      invariantEmptyRepresentation.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () () () := by
    exact
      ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial⟩,
        invariant, invariant, trivial⟩
  have oneOrbit :
      invariantEmptyRepresentation.representation
        |>.RepresentativesShareRedundancyOrbit := by
    intro first second physical firstRepresents
    exact False.elim firstRepresents
  refine ⟨established, oneOrbit, ?_⟩
  intro physical
  obtain ⟨mathematical, state, represents⟩ := physical.2.2.1.1
  exact represents

def invariantOnIncompleteOrbits :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit TestConfiguration Unit Bool Bool where
  representation :=
    { represents := allRepresentOneState
      relatedByRedundancy := identityRedundancy
      valueAt := fun _ configuration => configuration = .first }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := true
  selectedObservable := false
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => True
  gaugeActionQuantityAt := fun _ quantity => quantity = true
  closedGaugeObservableAt := fun _ quantity => quantity = false
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => True

theorem finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical :
    invariantOnIncompleteOrbits.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () true false ∧
      ¬(invariantOnIncompleteOrbits.representation
          |>.RepresentativesShareRedundancyOrbit) ∧
        ¬invariantOnIncompleteOrbits.representation.ValueIsPhysical true := by
  constructor
  · exact
      ⟨⟨rfl, rfl, trivial, rfl, rfl, trivial⟩,
        (fun _ _ related => by cases related; rfl),
        (fun _ _ related => by cases related; rfl), trivial⟩
  constructor
  · intro oneOrbit
    have related := oneOrbit .first .second () trivial trivial
    exact TestConfiguration.noConfusion related
  · intro physical
    have equality := physical.2 .first .second () trivial trivial
    simp [invariantOnIncompleteOrbits] at equality

def vacuousCalculationAndBridgeWithoutSetup :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit Unit Unit Unit Unit where
  representation :=
    { represents := fun _ _ => True
      relatedByRedundancy := fun _ _ => True
      valueAt := fun _ _ => () }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := ()
  selectedObservable := ()
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => False
  gaugeActionQuantityAt := fun _ _ => True
  closedGaugeObservableAt := fun _ _ => True
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => False

theorem implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
    vacuousCalculationAndBridgeWithoutSetup.GaugeInvarianceCalculationAt
        () () () () ∧
      vacuousCalculationAndBridgeWithoutSetup.GaugeFixingInterpretationBridgeAt
          () () () () ∧
        ¬vacuousCalculationAndBridgeWithoutSetup.FiniteGaugeConstructionSetupAt
            () () () () ∧
          ¬vacuousCalculationAndBridgeWithoutSetup.FiniteRegulatorGaugeRouteApplicableAt
              () () () () ∧
            ¬vacuousCalculationAndBridgeWithoutSetup.EstablishedFiniteRegulatorGaugeInvarianceAt
              () () () () := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact setup.2.1
  · intro applicable
    exact applicable.2.1.2.1
  · intro established
    exact established.1.2.2.1

theorem implication_valued_calculation_and_bridge_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationAndBridgeWithoutSetup.GaugeInvarianceCalculationAt
        () () () () ∧
      vacuousCalculationAndBridgeWithoutSetup.GaugeFixingInterpretationBridgeAt
          () () () () ∧
        ¬((finiteRegulatorGaugeCalculationModelAt
              vacuousCalculationAndBridgeWithoutSetup () () () ())
            |>.NonvacuousFiniteRegulatorGaugeInvarianceAt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro direct
    exact direct.2.1

def theoryRejectsEstablishedGaugeInvariance :
    FiniteRegulatorGaugeInterpretation
      TestTheory TestWorld Unit Unit TestConfiguration Unit Bool Bool where
  theoryUsesFiniteGaugeModel := fun _ _ => True
  finiteGaugeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedFiniteRegulatorGaugeInvariance
  physicalClaim := fun _ _ _ => True

theorem completed_regulated_route_does_not_supply_theory_model_grounding :
    invariantOnIncompleteOrbits.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () true false ∧
      ¬invariantOnIncompleteOrbits.TheoryModelGroundingAt
        theoryRejectsEstablishedGaugeInvariance
        .regulated .finiteGaugeConstruction () () true false := by
  have established :=
    finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical.1
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      FiniteRegulatorGaugeClaim.establishedFiniteRegulatorGaugeInvariance
      ⟨established.1.1, established⟩
  exact transferred.2 rfl

def physicalValuesWithoutRoute :
    FiniteRegulatorGaugeInvarianceContext
      Unit Unit Unit Unit Unit Unit where
  representation :=
    { represents := fun _ _ => True
      relatedByRedundancy := fun _ _ => True
      valueAt := fun _ _ => () }
  selectedDescription := ()
  selectedRegulator := ()
  selectedAction := ()
  selectedObservable := ()
  descriptionAt := fun _ => ()
  finiteRegulatorAt := fun _ _ => False
  gaugeActionQuantityAt := fun _ _ => True
  closedGaugeObservableAt := fun _ _ => True
  compactGaugeIntegrationAt := fun _ => True
  gaugeFixingUnnecessaryAt := fun _ => True

def allGaugeClaimsDeclaredTrue :
    FiniteRegulatorGaugeInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesFiniteGaugeModel := fun _ _ => True
  finiteGaugeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allSetupGaugeClaimsDeclaredTrue :
    FiniteRegulatorGaugeInterpretation
      TestTheory TestWorld Unit Unit TestConfiguration Unit Bool Bool where
  theoryUsesFiniteGaugeModel := fun _ _ => True
  finiteGaugeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedFiniteRegulatorGaugeGroundingWithoutRoute :
    setupWithoutActionInvariance.TheoryModelGroundingAt
      allSetupGaugeClaimsDeclaredTrue
      .regulated .finiteGaugeConstruction () () true false := by
  apply
    setupWithoutActionInvariance
      |>.theory_model_inputs_establish_grounding
        allSetupGaugeClaimsDeclaredTrue
  · exact ⟨rfl, rfl, trivial, rfl, rfl, trivial⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_regulated_gauge_route :
    setupWithoutActionInvariance.TheoryModelGroundingAt
        allSetupGaugeClaimsDeclaredTrue
        .regulated .finiteGaugeConstruction () () true false ∧
      ¬setupWithoutActionInvariance.FiniteRegulatorGaugeRouteApplicableAt
        () () true false := by
  refine ⟨selectedFiniteRegulatorGaugeGroundingWithoutRoute, ?_⟩
  intro applicable
  exact finite_regulator_setup_does_not_supply_action_invariance.2
    (applicable.2.2.1 applicable.2.1).1

theorem selected_finite_regulator_setup_can_ground_without_invariance_outputs :
    setupWithoutActionInvariance.TheoryModelGroundingAt
        allSetupGaugeClaimsDeclaredTrue
        .regulated .finiteGaugeConstruction () () true false ∧
      setupWithoutActionInvariance.SelectedFiniteRegulatorGaugeSetupAt
        (finiteRegulatorGaugeCalculationModelAt
          setupWithoutActionInvariance () () true false) ∧
        ¬setupWithoutActionInvariance.representation.InvariantQuantity true ∧
          ¬setupWithoutActionInvariance.EstablishedFiniteRegulatorGaugeInvarianceAt
            () () true false := by
  have noAction := finite_regulator_setup_does_not_supply_action_invariance.2
  refine
    ⟨selectedFiniteRegulatorGaugeGroundingWithoutRoute,
      ⟨rfl, rfl, trivial, rfl, rfl, trivial⟩, noAction, ?_⟩
  intro established
  exact noAction established.2.1

theorem gauge_outputs_without_selected_finite_regulator_setup_cannot_ground :
    physicalValuesWithoutRoute.representation.InvariantQuantity () ∧
      physicalValuesWithoutRoute.gaugeFixingUnnecessaryAt () ∧
        ¬physicalValuesWithoutRoute.SelectedFiniteRegulatorGaugeSetupAt
          (finiteRegulatorGaugeCalculationModelAt
            physicalValuesWithoutRoute () () () ()) ∧
          ¬physicalValuesWithoutRoute.TheoryModelGroundingAt
            allGaugeClaimsDeclaredTrue
              .regulated .finiteGaugeConstruction () () () () := by
  have invariant :
      physicalValuesWithoutRoute.representation.InvariantQuantity () := by
    intro _left _right _related
    rfl
  have noSetup :
      ¬physicalValuesWithoutRoute.SelectedFiniteRegulatorGaugeSetupAt
        (finiteRegulatorGaugeCalculationModelAt
          physicalValuesWithoutRoute () () () ()) := by
    intro selectedSetup
    exact selectedSetup.2.2.1
  refine ⟨invariant, trivial, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (physicalValuesWithoutRoute
      |>.theory_model_grounding_exposes_selected_finite_regulator_setup
        allGaugeClaimsDeclaredTrue grounding)

def invariantClaimsMirrorModel :
    FiniteRegulatorGaugeInterpretation
      TestTheory TestWorld Unit Unit TestConfiguration Unit Bool Bool where
  theoryUsesFiniteGaugeModel := fun _ _ => True
  finiteGaugeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ calculation claim =>
    invariantOnIncompleteOrbits.FiniteRegulatorGaugeClaimHoldsAt
      calculation claim
  physicalClaim := fun _ calculation claim =>
    invariantOnIncompleteOrbits.FiniteRegulatorGaugeClaimHoldsAt
      calculation claim

theorem grounded_regulated_invariance_does_not_supply_physical_values_without_orbit_completeness :
    invariantOnIncompleteOrbits.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        invariantClaimsMirrorModel
        .regulated .finiteGaugeConstruction () () true false ∧
      ¬invariantOnIncompleteOrbits.OrbitCompletePhysicalGaugeValuesAt
        () () true false := by
  have established :=
    finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical.1
  have grounding :
      invariantOnIncompleteOrbits.TheoryModelGroundingAt
        invariantClaimsMirrorModel
        .regulated .finiteGaugeConstruction () () true false := by
    apply
      invariantOnIncompleteOrbits
        |>.theory_model_inputs_establish_grounding invariantClaimsMirrorModel
    · exact ⟨rfl, rfl, trivial, rfl, rfl, trivial⟩
    · trivial
    · trivial
    · intro _claim conclusion
      exact conclusion
    · intro _claim conclusion
      exact conclusion
  refine ⟨⟨established, grounding⟩, ?_⟩
  intro physical
  exact
    finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical.2.1
      physical.2.1

theorem physical_representative_independence_does_not_reconstruct_regulated_route :
    physicalValuesWithoutRoute.representation.ValueIsPhysical () ∧
      ¬physicalValuesWithoutRoute.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () () () := by
  constructor
  · exact
      ⟨⟨(), (), trivial⟩,
        fun first second physical firstRepresents secondRepresents => rfl⟩
  · intro established
    exact established.1.2.2.1

theorem all_theory_and_world_gauge_claims_do_not_reconstruct_regulated_route :
    let calculation :=
      finiteRegulatorGaugeCalculationModelAt
        physicalValuesWithoutRoute () () () ()
    let semantics :=
      physicalValuesWithoutRoute.toTheoryModelContext
        allGaugeClaimsDeclaredTrue
    let theory := finiteRegulatorGaugeTheoryAt TestTheory.regulated calculation
    let world :=
      finiteRegulatorGaugeWorldAt
        TestWorld.finiteGaugeConstruction calculation
    (∀ claim,
      semantics.theoryEntails theory claim () ∧
        semantics.trueIn world claim ()) ∧
      ¬physicalValuesWithoutRoute.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () () () := by
  dsimp
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact established.1.2.2.1

/-- A context whose four indices and nine relation families are distinguishable. -/
def selectedGaugeDataContext :
    FiniteRegulatorGaugeInvarianceContext
      Bool Bool Bool Bool Bool Bool where
  representation :=
    { represents := fun mathematical physical =>
        mathematical = true ∧ physical = true
      relatedByRedundancy := fun first second =>
        first = true ∧ second = true
      valueAt := fun quantity state => quantity && state }
  selectedDescription := false
  selectedRegulator := false
  selectedAction := false
  selectedObservable := false
  descriptionAt := fun regulator => regulator
  finiteRegulatorAt := fun description regulator =>
    description = true ∧ regulator = true
  gaugeActionQuantityAt := fun description quantity =>
    description = true ∧ quantity = true
  closedGaugeObservableAt := fun description quantity =>
    description = true ∧ quantity = true
  compactGaugeIntegrationAt := fun description => description = true
  gaugeFixingUnnecessaryAt := fun description => description = true

def selectedGaugeCalculation :=
  selectedGaugeDataContext.selectedCalculation

def changedGaugeDescriptionCalculation :=
  { selectedGaugeCalculation with description := true }

def changedGaugeRegulatorCalculation :=
  { selectedGaugeCalculation with regulator := true }

def changedGaugeActionCalculation :=
  { selectedGaugeCalculation with action := true }

def changedGaugeObservableCalculation :=
  { selectedGaugeCalculation with observable := true }

def changedGaugeRepresentsCalculation :=
  { selectedGaugeCalculation with
      representation :=
        { selectedGaugeCalculation.representation with
          represents := fun (_ : Bool) (_ : Bool) => True } }

def changedGaugeRedundancyCalculation :=
  { selectedGaugeCalculation with
      representation :=
        { selectedGaugeCalculation.representation with
          relatedByRedundancy := fun (_ : Bool) (_ : Bool) => True } }

def changedGaugeValueCalculation :=
  { selectedGaugeCalculation with
      representation :=
        { selectedGaugeCalculation.representation with
          valueAt := fun (_ : Bool) (_ : Bool) => true } }

def changedGaugeDescriptionMapCalculation :=
  { selectedGaugeCalculation with descriptionAt := fun _ => true }

def changedFiniteRegulatorRelationCalculation :=
  { selectedGaugeCalculation with finiteRegulatorAt := fun _ _ => True }

def changedGaugeActionRelationCalculation :=
  { selectedGaugeCalculation with gaugeActionQuantityAt := fun _ _ => True }

def changedClosedObservableRelationCalculation :=
  { selectedGaugeCalculation with closedGaugeObservableAt := fun _ _ => True }

def changedCompactIntegrationRelationCalculation :=
  { selectedGaugeCalculation with compactGaugeIntegrationAt := fun _ => True }

def changedGaugeFixingRelationCalculation :=
  { selectedGaugeCalculation with gaugeFixingUnnecessaryAt := fun _ => True }

theorem selected_finite_regulator_gauge_indices_and_relations_are_not_semantically_inert :
    selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        selectedGaugeCalculation ∧
    (¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeDescriptionCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeRegulatorCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeActionCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeObservableCalculation) ∧
    (¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeRepresentsCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeRedundancyCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeValueCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeDescriptionMapCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedFiniteRegulatorRelationCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeActionRelationCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedClosedObservableRelationCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedCompactIntegrationRelationCalculation ∧
      ¬selectedGaugeDataContext.SelectedFiniteRegulatorGaugeDataAt
        changedGaugeFixingRelationCalculation) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro selected
      have fieldEquality :=
        congrArg FiniteRegulatorGaugeCalculationModel.description selected
      simp [selectedGaugeCalculation, changedGaugeDescriptionCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg FiniteRegulatorGaugeCalculationModel.regulator selected
      simp [selectedGaugeCalculation, changedGaugeRegulatorCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg FiniteRegulatorGaugeCalculationModel.action selected
      simp [selectedGaugeCalculation, changedGaugeActionCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg FiniteRegulatorGaugeCalculationModel.observable selected
      simp [selectedGaugeCalculation, changedGaugeObservableCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at fieldEquality
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.representation.represents false false)
          selected
      simp [changedGaugeRepresentsCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation =>
            calculation.representation.relatedByRedundancy false false)
          selected
      simp [changedGaugeRedundancyCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.representation.valueAt false false)
          selected
      simp [changedGaugeValueCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg (fun calculation => calculation.descriptionAt false) selected
      simp [changedGaugeDescriptionMapCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.finiteRegulatorAt false false)
          selected
      simp [changedFiniteRegulatorRelationCalculation,
        selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.gaugeActionQuantityAt false false)
          selected
      simp [changedGaugeActionRelationCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.closedGaugeObservableAt false false)
          selected
      simp [changedClosedObservableRelationCalculation,
        selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.compactGaugeIntegrationAt false)
          selected
      simp [changedCompactIntegrationRelationCalculation,
        selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt,
        selectedGaugeDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.gaugeFixingUnnecessaryAt false)
          selected
      simp [changedGaugeFixingRelationCalculation, selectedGaugeCalculation,
        FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
        finiteRegulatorGaugeCalculationModelAt, selectedGaugeDataContext]
        at relationEquality

/--
A finite model realizing the direct regulated route and its represented
physical-value extension. Two mathematical representatives describe the same
selected physical state, are gauge related, and give equal values for the two
selected quantities.
-/
def directGaugeRouteContext :
    FiniteRegulatorGaugeInvarianceContext
      Bool Bool Bool Bool Bool Bool where
  representation :=
    { represents := fun _ physical => physical = false
      relatedByRedundancy := fun _ _ => True
      valueAt := fun quantity _ => quantity }
  selectedDescription := false
  selectedRegulator := false
  selectedAction := false
  selectedObservable := true
  descriptionAt := fun regulator => regulator
  finiteRegulatorAt := fun description regulator =>
    description = false ∧ regulator = false
  gaugeActionQuantityAt := fun description quantity =>
    description = false ∧ quantity = false
  closedGaugeObservableAt := fun description quantity =>
    description = false ∧ quantity = true
  compactGaugeIntegrationAt := fun description => description = false
  gaugeFixingUnnecessaryAt := fun description => description = false

def directGaugeRouteModel :=
  directGaugeRouteContext.selectedCalculation

theorem direct_gauge_route_is_applicable :
    directGaugeRouteContext.FiniteRegulatorGaugeRouteApplicableAt
      false false false true := by
  simp [FiniteRegulatorGaugeInvarianceContext.FiniteRegulatorGaugeRouteApplicableAt,
    FiniteRegulatorGaugeInvarianceContext.SelectedFiniteRegulatorGaugeDataAt,
    FiniteRegulatorGaugeInvarianceContext.FiniteGaugeConstructionSetupAt,
    FiniteRegulatorGaugeInvarianceContext.GaugeInvarianceCalculationAt,
    FiniteRegulatorGaugeInvarianceContext.GaugeFixingInterpretationBridgeAt,
    directGaugeRouteContext,
    FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
    finiteRegulatorGaugeCalculationModelAt,
    RepresentationContext.InvariantQuantity]

theorem direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance :
    directGaugeRouteModel.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  simp [FiniteRegulatorGaugeCalculationModel.NonvacuousFiniteRegulatorGaugeInvarianceAt,
    directGaugeRouteModel, directGaugeRouteContext,
    FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
    finiteRegulatorGaugeCalculationModelAt,
    RepresentationContext.InvariantQuantity]

theorem direct_gauge_route_model_realizes_ordinary_structural_explanation :
    directGaugeRouteContext
      |>.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        directGaugeRouteModel := by
  simpa [directGaugeRouteModel,
    FiniteRegulatorGaugeInvarianceContext.selectedCalculation]
    using
      (directGaugeRouteContext
        |>.applicable_route_realizes_structural_finite_regulator_gauge_invariance_explanation
          direct_gauge_route_is_applicable)

def absentFiniteRegulatorGaugeDerivation : Unit → Prop :=
  fun _ => False

/--
A completed shared route and ordinary explanation do not manufacture a
paper-local finite-regulator derivation witness.
-/
theorem
    completed_finite_regulator_gauge_invariance_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    directGaugeRouteContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        false false false true ∧
      (directGaugeRouteContext
        |>.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
          directGaugeRouteModel) ∧
        ¬(directGaugeRouteContext
          |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
            directGaugeRouteModel () absentFiniteRegulatorGaugeDerivation) := by
  refine
    ⟨directGaugeRouteContext
        |>.applicable_route_establishes_finite_regulator_gauge_invariance
          direct_gauge_route_is_applicable,
      direct_gauge_route_model_realizes_ordinary_structural_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    directGaugeRouteContext
      |>.source_structural_finite_regulator_gauge_invariance_explanation_exposes_derivation
        sourceExplanation

theorem direct_gauge_route_model_realizes_nonvacuous_physical_gauge_values :
    directGaugeRouteModel.NonvacuousOrbitCompletePhysicalGaugeValuesAt := by
  refine
    ⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
      false, ?_, ?_, ?_, ?_⟩
  · exact ⟨false, rfl⟩
  · intro _first _second _firstRepresents _secondRepresents
    trivial
  · exact
      ⟨⟨false, rfl⟩,
        fun _first _second _firstRepresents _secondRepresents => rfl⟩
  · exact
      ⟨⟨false, rfl⟩,
        fun _first _second _firstRepresents _secondRepresents => rfl⟩

inductive DirectFiniteRegulatorGaugeIndex where
  | description
  | regulator
  | action
  | observable
deriving DecidableEq, Repr

def modelWithChangedDirectFiniteRegulatorGaugeIndex :
    DirectFiniteRegulatorGaugeIndex →
      FiniteRegulatorGaugeCalculationModel Bool Bool Bool Bool Bool Bool
  | .description => { directGaugeRouteModel with description := true }
  | .regulator => { directGaugeRouteModel with regulator := true }
  | .action => { directGaugeRouteModel with action := true }
  | .observable => { directGaugeRouteModel with observable := false }

inductive DirectFiniteRegulatorGaugeRelation where
  | represents
  | redundancy
  | value
  | descriptionMap
  | finiteRegulator
  | actionRole
  | observableRole
  | compactIntegration
  | gaugeFixing
deriving DecidableEq, Repr

def modelWithChangedDirectFiniteRegulatorGaugeRelation :
    DirectFiniteRegulatorGaugeRelation →
      FiniteRegulatorGaugeCalculationModel Bool Bool Bool Bool Bool Bool
  | .represents =>
      { directGaugeRouteModel with
          representation :=
            { directGaugeRouteModel.representation with
              represents := fun _ _ => False } }
  | .redundancy =>
      { directGaugeRouteModel with
          representation :=
            { directGaugeRouteModel.representation with
              relatedByRedundancy := fun _ _ => False } }
  | .value =>
      { directGaugeRouteModel with
          representation :=
            { directGaugeRouteModel.representation with
              valueAt := fun _ state => state } }
  | .descriptionMap =>
      { directGaugeRouteModel with descriptionAt := fun _ => true }
  | .finiteRegulator =>
      { directGaugeRouteModel with finiteRegulatorAt := fun _ _ => False }
  | .actionRole =>
      { directGaugeRouteModel with
          gaugeActionQuantityAt := fun _ _ => False }
  | .observableRole =>
      { directGaugeRouteModel with
          closedGaugeObservableAt := fun _ _ => False }
  | .compactIntegration =>
      { directGaugeRouteModel with
          compactGaugeIntegrationAt := fun _ => False }
  | .gaugeFixing =>
      { directGaugeRouteModel with
          gaugeFixingUnnecessaryAt := fun _ => False }

theorem all_four_finite_regulator_gauge_indices_change_direct_route_semantics
    (index : DirectFiniteRegulatorGaugeIndex) :
    directGaugeRouteModel.NonvacuousFiniteRegulatorGaugeInvarianceAt ∧
      ¬(modelWithChangedDirectFiniteRegulatorGaugeIndex index
        |>.NonvacuousFiniteRegulatorGaugeInvarianceAt) := by
  refine
    ⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
      ?_⟩
  cases index <;>
    simp [modelWithChangedDirectFiniteRegulatorGaugeIndex,
      FiniteRegulatorGaugeCalculationModel.NonvacuousFiniteRegulatorGaugeInvarianceAt,
      directGaugeRouteModel, directGaugeRouteContext,
      FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
      finiteRegulatorGaugeCalculationModelAt,
      RepresentationContext.InvariantQuantity]

theorem all_nine_finite_regulator_gauge_relations_change_direct_physical_semantics
    (relation : DirectFiniteRegulatorGaugeRelation) :
    directGaugeRouteModel.NonvacuousOrbitCompletePhysicalGaugeValuesAt ∧
      ¬(modelWithChangedDirectFiniteRegulatorGaugeRelation relation
        |>.NonvacuousOrbitCompletePhysicalGaugeValuesAt) := by
  refine
    ⟨direct_gauge_route_model_realizes_nonvacuous_physical_gauge_values,
      ?_⟩
  cases relation <;>
    simp [modelWithChangedDirectFiniteRegulatorGaugeRelation,
      FiniteRegulatorGaugeCalculationModel.NonvacuousOrbitCompletePhysicalGaugeValuesAt,
      FiniteRegulatorGaugeCalculationModel.NonvacuousFiniteRegulatorGaugeInvarianceAt,
      directGaugeRouteModel, directGaugeRouteContext,
      FiniteRegulatorGaugeInvarianceContext.selectedCalculation,
      finiteRegulatorGaugeCalculationModelAt,
      RepresentationContext.InvariantQuantity,
      RepresentationContext.HasRepresentativeAt,
      RepresentationContext.RepresentativesShareRedundancyOrbitAt,
      RepresentationContext.ValueIsPhysicalAt,
      RepresentationContext.RepresentativeValueAgreementAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalFiniteGaugeSource where
  | wilson1974CompactAbelian
  | creutz1980PureSU2
deriving DecidableEq, Repr

inductive PhysicalFiniteGaugeGroup where
  | compactU1
  | compactSU2
  | noncompactControl
deriving DecidableEq, Repr

inductive PhysicalFiniteGaugeMechanism where
  | additiveEndpointCancellation
  | multiplicativeEndpointConjugation
deriving DecidableEq, Repr

inductive PhysicalFiniteGaugeClaim where
  | selectedRegulatedGaugeInvarianceEstablished
  | openLinkIsGaugeInvariant
  | compactIntegrationRequiresGaugeFixing
  | incompleteOrbitGivesPhysicalValues
  | selectedOrbitCompletenessIsGlobalClassification
  | gaugeInvarianceAloneProvesConfinement
  | finiteCutoffRestoresContinuumLorentzSymmetry
  | finiteCutoffProvesContinuumExistence
  | gaugeFixingAcceleratesHeatBathSampling
deriving DecidableEq, Repr

structure PhysicalFiniteGaugeReadout where
  source : PhysicalFiniteGaugeSource
  gaugeGroup : PhysicalFiniteGaugeGroup
  mechanism : PhysicalFiniteGaugeMechanism
  dimension : Nat
  sideSites : Nat
  siteCount : Nat
  plaquetteLinks : Nat
  orbitRepresentatives : Nat
  unfixedIterations : Nat
  gaugeFixedIterations : Nat
  latticeSpacing : ℚ
  gaugeCoupling : ℚ
  originGaugeParameter : ℚ
  endpointGaugeParameter : ℚ
  originalGaugePotential : ℚ
  transformedGaugePotential : ℚ
  originalLinkAngle : ℚ
  transformedLinkAngle : ℚ
  secondOriginalAngle : ℚ
  thirdOriginalAngle : ℚ
  fourthOriginalAngle : ℚ
  secondTransformedAngle : ℚ
  thirdTransformedAngle : ℚ
  fourthTransformedAngle : ℚ
  originalPlaquettePhase : ℚ
  transformedPlaquettePhase : ℚ
  linkReal : ℚ
  linkImaginary : ℚ
  reverseReal : ℚ
  reverseImaginary : ℚ
  leftGaugeReal : ℚ
  leftGaugeImaginary : ℚ
  rightGaugeReal : ℚ
  rightGaugeImaginary : ℚ
  transformedLinkReal : ℚ
  transformedLinkImaginary : ℚ
  openTraceBefore : ℚ
  openTraceAfter : ℚ
  closedTraceBefore : ℚ
  closedTraceAfter : ℚ
  actionBefore : ℚ
  actionAfter : ℚ
  haarMeasureBefore : ℚ
  haarMeasureAfter : ℚ
  finiteCutoff : Bool
  compactLinks : Bool
  independentEndpoints : Bool
  actionInvariant : Bool
  closedObservableInvariant : Bool
  openLinkInvariant : Bool
  invariantHaarMeasure : Bool
  gaugeFixingRequired : Bool
  gaugeFixingUsed : Bool
  gaugeFixingSlowsSampling : Bool
  reverseIsGroupInverse : Bool
  plaquetteConjugatesAtBasepoint : Bool
  orbitHasRepresentative : Bool
  selectedOrbitComplete : Bool
  physicalValueRepresentativeIndependent : Bool
  globalOrbitClassificationProved : Bool
  areaLawDerived : Bool
  continuumLorentzInvarianceEstablished : Bool
  continuumExistenceProved : Bool

def physicalWilson1974CompactGaugeReadout : PhysicalFiniteGaugeReadout where
  source := .wilson1974CompactAbelian
  gaugeGroup := .compactU1
  mechanism := .additiveEndpointCancellation
  dimension := 4
  sideSites := 8
  siteCount := 4096
  plaquetteLinks := 4
  orbitRepresentatives := 2
  unfixedIterations := 0
  gaugeFixedIterations := 0
  latticeSpacing := 1 / 2
  gaugeCoupling := 2
  originGaugeParameter := 1 / 4
  endpointGaugeParameter := 3 / 4
  originalGaugePotential := 3
  transformedGaugePotential := 2
  originalLinkAngle := 3
  transformedLinkAngle := 2
  secondOriginalAngle := 4
  thirdOriginalAngle := 5
  fourthOriginalAngle := 1
  secondTransformedAngle := 3
  thirdTransformedAngle := 7 / 2
  fourthTransformedAngle := 1 / 2
  originalPlaquettePhase := 1
  transformedPlaquettePhase := 1
  linkReal := 0
  linkImaginary := 0
  reverseReal := 0
  reverseImaginary := 0
  leftGaugeReal := 0
  leftGaugeImaginary := 0
  rightGaugeReal := 0
  rightGaugeImaginary := 0
  transformedLinkReal := 0
  transformedLinkImaginary := 0
  openTraceBefore := 3
  openTraceAfter := 2
  closedTraceBefore := 1
  closedTraceAfter := 1
  actionBefore := 5 / 4
  actionAfter := 5 / 4
  haarMeasureBefore := 1
  haarMeasureAfter := 1
  finiteCutoff := true
  compactLinks := true
  independentEndpoints := true
  actionInvariant := true
  closedObservableInvariant := true
  openLinkInvariant := false
  invariantHaarMeasure := true
  gaugeFixingRequired := false
  gaugeFixingUsed := false
  gaugeFixingSlowsSampling := false
  reverseIsGroupInverse := false
  plaquetteConjugatesAtBasepoint := false
  orbitHasRepresentative := true
  selectedOrbitComplete := true
  physicalValueRepresentativeIndependent := true
  globalOrbitClassificationProved := false
  areaLawDerived := false
  continuumLorentzInvarianceEstablished := false
  continuumExistenceProved := false

def physicalCreutz1980SU2GaugeReadout :=
  { physicalWilson1974CompactGaugeReadout with
    source := .creutz1980PureSU2
    gaugeGroup := .compactSU2
    mechanism := .multiplicativeEndpointConjugation
    sideSites := 10
    siteCount := 10000
    unfixedIterations := 20
    gaugeFixedIterations := 40
    originGaugeParameter := 0
    endpointGaugeParameter := 0
    originalGaugePotential := 0
    transformedGaugePotential := 0
    originalLinkAngle := 0
    transformedLinkAngle := 0
    secondOriginalAngle := 0
    thirdOriginalAngle := 0
    fourthOriginalAngle := 0
    secondTransformedAngle := 0
    thirdTransformedAngle := 0
    fourthTransformedAngle := 0
    originalPlaquettePhase := 0
    transformedPlaquettePhase := 0
    linkReal := 0
    linkImaginary := 1
    reverseReal := 0
    reverseImaginary := -1
    leftGaugeReal := 0
    leftGaugeImaginary := 1
    rightGaugeReal := 1
    rightGaugeImaginary := 0
    transformedLinkReal := -1
    transformedLinkImaginary := 0
    openTraceBefore := 0
    openTraceAfter := -2
    closedTraceBefore := 0
    closedTraceAfter := 0
    actionBefore := 1
    actionAfter := 1
    gaugeFixingSlowsSampling := true
    reverseIsGroupInverse := true
    plaquetteConjugatesAtBasepoint := true }

def physicalIncompleteFiniteGaugeOrbitReadout :=
  { physicalCreutz1980SU2GaugeReadout with
    selectedOrbitComplete := false
    physicalValueRepresentativeIndependent := false }

def PhysicalFiniteGaugeInvariantAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  directGaugeRouteModel.NonvacuousFiniteRegulatorGaugeInvarianceAt ∧
    readout.dimension = 4 ∧
      readout.siteCount = readout.sideSites ^ (4 : Nat) ∧
        0 < readout.latticeSpacing ∧
          readout.plaquetteLinks = 4 ∧
            readout.finiteCutoff = true ∧
              readout.compactLinks = true ∧
                readout.independentEndpoints = true ∧
                  readout.actionInvariant = true ∧
                    readout.closedObservableInvariant = true ∧
                      readout.openLinkInvariant = false ∧
                        readout.invariantHaarMeasure = true ∧
                          readout.gaugeFixingRequired = false ∧
                            readout.actionBefore = readout.actionAfter ∧
                              readout.closedTraceBefore =
                                  readout.closedTraceAfter ∧
                                readout.haarMeasureBefore =
                                  readout.haarMeasureAfter

def PhysicalWilsonEndpointPlaquetteGaugeAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  PhysicalFiniteGaugeInvariantAt readout ∧
    readout.source = .wilson1974CompactAbelian ∧
      readout.gaugeGroup = .compactU1 ∧
        readout.mechanism = .additiveEndpointCancellation ∧
          readout.transformedGaugePotential =
              readout.originalGaugePotential -
                (readout.endpointGaugeParameter -
                  readout.originGaugeParameter) / readout.latticeSpacing ∧
            readout.originalLinkAngle =
                readout.latticeSpacing * readout.gaugeCoupling *
                  readout.originalGaugePotential ∧
              readout.transformedLinkAngle =
                  readout.latticeSpacing * readout.gaugeCoupling *
                    readout.transformedGaugePotential ∧
                readout.originalPlaquettePhase =
                    readout.originalLinkAngle + readout.secondOriginalAngle -
                      readout.thirdOriginalAngle - readout.fourthOriginalAngle ∧
                  readout.transformedPlaquettePhase =
                      readout.transformedLinkAngle +
                        readout.secondTransformedAngle -
                          readout.thirdTransformedAngle -
                            readout.fourthTransformedAngle ∧
                    readout.originalPlaquettePhase =
                        readout.transformedPlaquettePhase ∧
                      readout.openTraceBefore ≠ readout.openTraceAfter

def PhysicalCreutzSU2EndpointGaugeAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  PhysicalFiniteGaugeInvariantAt readout ∧
    readout.source = .creutz1980PureSU2 ∧
      readout.gaugeGroup = .compactSU2 ∧
        readout.mechanism = .multiplicativeEndpointConjugation ∧
          readout.linkReal ^ 2 + readout.linkImaginary ^ 2 = 1 ∧
            readout.reverseReal = readout.linkReal ∧
              readout.reverseImaginary = -readout.linkImaginary ∧
                readout.reverseIsGroupInverse = true ∧
                  readout.leftGaugeReal ^ 2 +
                      readout.leftGaugeImaginary ^ 2 = 1 ∧
                    readout.rightGaugeReal ^ 2 +
                        readout.rightGaugeImaginary ^ 2 = 1 ∧
                      readout.transformedLinkReal =
                          (readout.leftGaugeReal * readout.linkReal -
                            readout.leftGaugeImaginary * readout.linkImaginary) *
                              readout.rightGaugeReal +
                            (readout.leftGaugeReal * readout.linkImaginary +
                              readout.leftGaugeImaginary * readout.linkReal) *
                                readout.rightGaugeImaginary ∧
                        readout.transformedLinkImaginary =
                            -(readout.leftGaugeReal * readout.linkReal -
                                readout.leftGaugeImaginary *
                                  readout.linkImaginary) *
                                    readout.rightGaugeImaginary +
                              (readout.leftGaugeReal * readout.linkImaginary +
                                readout.leftGaugeImaginary * readout.linkReal) *
                                  readout.rightGaugeReal ∧
                          readout.openTraceBefore = 2 * readout.linkReal ∧
                            readout.openTraceAfter =
                                2 * readout.transformedLinkReal ∧
                              readout.plaquetteConjugatesAtBasepoint = true ∧
                                readout.actionBefore =
                                    1 - readout.closedTraceBefore / 2 ∧
                                  readout.actionAfter =
                                    1 - readout.closedTraceAfter / 2

def PhysicalFiniteGaugeSelectedOrbitAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  PhysicalFiniteGaugeInvariantAt readout ∧
    directGaugeRouteModel.NonvacuousOrbitCompletePhysicalGaugeValuesAt ∧
      readout.orbitHasRepresentative = true ∧
        0 < readout.orbitRepresentatives ∧
          readout.selectedOrbitComplete = true ∧
            readout.physicalValueRepresentativeIndependent = true ∧
              readout.globalOrbitClassificationProved = false

def PhysicalIncompleteFiniteGaugeOrbitAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  PhysicalFiniteGaugeInvariantAt readout ∧
    readout.orbitHasRepresentative = true ∧
      readout.selectedOrbitComplete = false ∧
        readout.physicalValueRepresentativeIndependent = false

def PhysicalCreutzUnfixedSamplingAt
    (readout : PhysicalFiniteGaugeReadout) : Prop :=
  PhysicalCreutzSU2EndpointGaugeAt readout ∧
    readout.gaugeFixingUsed = false ∧
      readout.gaugeFixingSlowsSampling = true ∧
        0 < readout.unfixedIterations ∧
          readout.unfixedIterations < readout.gaugeFixedIterations

def physicalFiniteGaugePossibility :
    PossibilityStatusContext PhysicalFiniteGaugeClaim PhysicalFiniteGaugeSource where
  consideredPossibleAt := fun _ _ => True

def physicalFiniteGaugeEstablishment :
    EstablishmentStatusContext PhysicalFiniteGaugeClaim PhysicalFiniteGaugeSource where
  establishedAt := fun claim _ =>
    claim = .selectedRegulatedGaugeInvarianceEstablished

def physicalMissingFiniteCutoffControl :=
  { physicalWilson1974CompactGaugeReadout with finiteCutoff := false }
def physicalNoncompactHaarControl :=
  { physicalWilson1974CompactGaugeReadout with invariantHaarMeasure := false }
def physicalRequiredGaugeFixingControl :=
  { physicalWilson1974CompactGaugeReadout with gaugeFixingRequired := true }
def physicalOpenLinkClaimedInvariantControl :=
  { physicalWilson1974CompactGaugeReadout with openLinkInvariant := true }
def physicalWilsonEndpointShiftErasedControl :=
  { physicalWilson1974CompactGaugeReadout with transformedGaugePotential := 3 }
def physicalWilsonLinkRescalingErasedControl :=
  { physicalWilson1974CompactGaugeReadout with originalLinkAngle := 6 }
def physicalWilsonPlaquetteOrientationErasedControl :=
  { physicalWilson1974CompactGaugeReadout with originalPlaquettePhase := 13 }
def physicalWilsonPlaquetteInvarianceErasedControl :=
  { physicalWilson1974CompactGaugeReadout with transformedPlaquettePhase := 2 }
def physicalCreutzGaugeGroupWrongControl :=
  { physicalCreutz1980SU2GaugeReadout with gaugeGroup := .compactU1 }
def physicalCreutzReverseInverseWrongControl :=
  { physicalCreutz1980SU2GaugeReadout with reverseImaginary := 1 }
def physicalCreutzEndpointMultiplicationWrongControl :=
  { physicalCreutz1980SU2GaugeReadout with transformedLinkReal := 0 }
def physicalCreutzClosedTraceWrongControl :=
  { physicalCreutz1980SU2GaugeReadout with closedTraceAfter := 1 }
def physicalCreutzActionInvarianceWrongControl :=
  { physicalCreutz1980SU2GaugeReadout with actionAfter := 2 }
def physicalCreutzGaugeFixingUsedControl :=
  { physicalCreutz1980SU2GaugeReadout with gaugeFixingUsed := true }
def physicalCreutzGaugeFixingFasterControl :=
  { physicalCreutz1980SU2GaugeReadout with gaugeFixedIterations := 10 }
def physicalOrbitRepresentativeMissingControl :=
  { physicalCreutz1980SU2GaugeReadout with orbitHasRepresentative := false }
def physicalOrbitCompletenessMissingControl :=
  { physicalCreutz1980SU2GaugeReadout with selectedOrbitComplete := false }
def physicalIncompleteOrbitClaimedPhysicalControl :=
  { physicalIncompleteFiniteGaugeOrbitReadout with
    physicalValueRepresentativeIndependent := true }
def physicalSelectedOrbitClaimedGlobalControl :=
  { physicalCreutz1980SU2GaugeReadout with
    globalOrbitClassificationProved := true }

theorem physical_wilson_compact_endpoint_gauge_is_nonvacuous :
    PhysicalWilsonEndpointPlaquetteGaugeAt
      physicalWilson1974CompactGaugeReadout := by
  refine ⟨⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
    ?_⟩, ?_⟩
  all_goals norm_num [physicalWilson1974CompactGaugeReadout]

theorem physical_creutz_su2_endpoint_gauge_is_nonvacuous :
    PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout := by
  refine ⟨⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
    ?_⟩, ?_⟩
  all_goals norm_num [physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem physical_creutz_selected_orbit_is_nonvacuous :
    PhysicalFiniteGaugeSelectedOrbitAt physicalCreutz1980SU2GaugeReadout := by
  refine ⟨⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
    ?_⟩, direct_gauge_route_model_realizes_nonvacuous_physical_gauge_values,
    ?_⟩
  all_goals norm_num [physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem physical_incomplete_gauge_orbit_is_nonvacuous :
    PhysicalIncompleteFiniteGaugeOrbitAt
      physicalIncompleteFiniteGaugeOrbitReadout := by
  refine ⟨⟨direct_gauge_route_model_realizes_nonvacuous_finite_regulator_gauge_invariance,
    ?_⟩, ?_⟩
  all_goals norm_num [physicalIncompleteFiniteGaugeOrbitReadout,
    physicalCreutz1980SU2GaugeReadout, physicalWilson1974CompactGaugeReadout]

theorem physical_creutz_unfixed_sampling_is_nonvacuous :
    PhysicalCreutzUnfixedSamplingAt physicalCreutz1980SU2GaugeReadout := by
  refine ⟨physical_creutz_su2_endpoint_gauge_is_nonvacuous, ?_⟩
  norm_num [physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem wilson_endpoint_shift_changes_links_but_cancels_around_plaquettes :
    PhysicalWilsonEndpointPlaquetteGaugeAt
        physicalWilson1974CompactGaugeReadout ∧
      physicalWilson1974CompactGaugeReadout.originalGaugePotential = 3 ∧
        physicalWilson1974CompactGaugeReadout.transformedGaugePotential = 2 ∧
          physicalWilson1974CompactGaugeReadout.originalPlaquettePhase = 1 ∧
            physicalWilson1974CompactGaugeReadout.transformedPlaquettePhase = 1 ∧
              ¬PhysicalWilsonEndpointPlaquetteGaugeAt
                  physicalWilsonEndpointShiftErasedControl ∧
                ¬PhysicalWilsonEndpointPlaquetteGaugeAt
                    physicalWilsonPlaquetteOrientationErasedControl ∧
                  ¬PhysicalWilsonEndpointPlaquetteGaugeAt
                      physicalWilsonPlaquetteInvarianceErasedControl := by
  refine ⟨physical_wilson_compact_endpoint_gauge_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals norm_num [PhysicalWilsonEndpointPlaquetteGaugeAt,
    PhysicalFiniteGaugeInvariantAt, physicalWilsonEndpointShiftErasedControl,
    physicalWilsonPlaquetteOrientationErasedControl,
    physicalWilsonPlaquetteInvarianceErasedControl,
    physicalWilson1974CompactGaugeReadout]

theorem wilson_angular_link_retains_finite_spacing_coupling_rescaling :
    PhysicalWilsonEndpointPlaquetteGaugeAt
        physicalWilson1974CompactGaugeReadout ∧
      physicalWilson1974CompactGaugeReadout.latticeSpacing = 1 / 2 ∧
        physicalWilson1974CompactGaugeReadout.gaugeCoupling = 2 ∧
          physicalWilson1974CompactGaugeReadout.originalLinkAngle = 3 ∧
            ¬PhysicalWilsonEndpointPlaquetteGaugeAt
                physicalWilsonLinkRescalingErasedControl := by
  refine ⟨physical_wilson_compact_endpoint_gauge_is_nonvacuous,
    by norm_num [physicalWilson1974CompactGaugeReadout], rfl, rfl, ?_⟩
  norm_num [PhysicalWilsonEndpointPlaquetteGaugeAt,
    PhysicalFiniteGaugeInvariantAt, physicalWilsonLinkRescalingErasedControl,
    physicalWilson1974CompactGaugeReadout]

theorem creutz_su2_endpoint_multiplication_requires_reversed_link_inverse :
    PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
      physicalCreutz1980SU2GaugeReadout.reverseImaginary = -1 ∧
        physicalCreutz1980SU2GaugeReadout.transformedLinkReal = -1 ∧
          ¬PhysicalCreutzSU2EndpointGaugeAt physicalCreutzGaugeGroupWrongControl ∧
            ¬PhysicalCreutzSU2EndpointGaugeAt
                physicalCreutzReverseInverseWrongControl ∧
              ¬PhysicalCreutzSU2EndpointGaugeAt
                  physicalCreutzEndpointMultiplicationWrongControl := by
  refine ⟨physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals norm_num [PhysicalCreutzSU2EndpointGaugeAt,
    PhysicalFiniteGaugeInvariantAt, physicalCreutzGaugeGroupWrongControl,
    physicalCreutzReverseInverseWrongControl,
    physicalCreutzEndpointMultiplicationWrongControl,
    physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout] <;> simp

theorem creutz_closed_trace_is_invariant_but_open_link_trace_is_not :
    PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
      physicalCreutz1980SU2GaugeReadout.openTraceBefore = 0 ∧
        physicalCreutz1980SU2GaugeReadout.openTraceAfter = -2 ∧
          physicalCreutz1980SU2GaugeReadout.closedTraceBefore = 0 ∧
            physicalCreutz1980SU2GaugeReadout.closedTraceAfter = 0 ∧
              ¬PhysicalCreutzSU2EndpointGaugeAt
                  physicalCreutzClosedTraceWrongControl ∧
                ¬PhysicalFiniteGaugeInvariantAt
                    physicalOpenLinkClaimedInvariantControl := by
  refine ⟨physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals norm_num [PhysicalCreutzSU2EndpointGaugeAt,
    PhysicalFiniteGaugeInvariantAt, physicalCreutzClosedTraceWrongControl,
    physicalOpenLinkClaimedInvariantControl,
    physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem compact_haar_invariance_needs_no_gauge_fixing_or_open_link_invariance :
    PhysicalWilsonEndpointPlaquetteGaugeAt
        physicalWilson1974CompactGaugeReadout ∧
      PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
        physicalCreutz1980SU2GaugeReadout.actionBefore = 1 ∧
          physicalCreutz1980SU2GaugeReadout.actionAfter = 1 ∧
            ¬PhysicalFiniteGaugeInvariantAt physicalMissingFiniteCutoffControl ∧
              ¬PhysicalFiniteGaugeInvariantAt physicalNoncompactHaarControl ∧
                ¬PhysicalFiniteGaugeInvariantAt
                    physicalRequiredGaugeFixingControl ∧
                  ¬PhysicalCreutzSU2EndpointGaugeAt
                      physicalCreutzActionInvarianceWrongControl := by
  refine ⟨physical_wilson_compact_endpoint_gauge_is_nonvacuous,
    physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [PhysicalFiniteGaugeInvariantAt,
    PhysicalCreutzSU2EndpointGaugeAt, physicalMissingFiniteCutoffControl,
    physicalNoncompactHaarControl, physicalRequiredGaugeFixingControl,
    physicalCreutzActionInvarianceWrongControl,
    physicalWilson1974CompactGaugeReadout, physicalCreutz1980SU2GaugeReadout]

theorem creutz_optional_gauge_fixing_slows_conditional_heat_bath_sampling :
    PhysicalCreutzUnfixedSamplingAt physicalCreutz1980SU2GaugeReadout ∧
      physicalCreutz1980SU2GaugeReadout.unfixedIterations = 20 ∧
        physicalCreutz1980SU2GaugeReadout.gaugeFixedIterations = 40 ∧
          ¬PhysicalCreutzUnfixedSamplingAt physicalCreutzGaugeFixingUsedControl ∧
            ¬PhysicalCreutzUnfixedSamplingAt
                physicalCreutzGaugeFixingFasterControl := by
  refine ⟨physical_creutz_unfixed_sampling_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals norm_num [PhysicalCreutzUnfixedSamplingAt,
    PhysicalCreutzSU2EndpointGaugeAt, PhysicalFiniteGaugeInvariantAt,
    physicalCreutzGaugeFixingUsedControl, physicalCreutzGaugeFixingFasterControl,
    physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem representative_independence_requires_complete_selected_gauge_orbit :
    PhysicalFiniteGaugeSelectedOrbitAt physicalCreutz1980SU2GaugeReadout ∧
      PhysicalIncompleteFiniteGaugeOrbitAt
          physicalIncompleteFiniteGaugeOrbitReadout ∧
        physicalCreutz1980SU2GaugeReadout.orbitRepresentatives = 2 ∧
          physicalIncompleteFiniteGaugeOrbitReadout.physicalValueRepresentativeIndependent =
              false ∧
            ¬PhysicalFiniteGaugeSelectedOrbitAt
                physicalOrbitRepresentativeMissingControl ∧
              ¬PhysicalFiniteGaugeSelectedOrbitAt
                  physicalOrbitCompletenessMissingControl ∧
                ¬PhysicalIncompleteFiniteGaugeOrbitAt
                    physicalIncompleteOrbitClaimedPhysicalControl ∧
                  ¬PhysicalFiniteGaugeSelectedOrbitAt
                      physicalSelectedOrbitClaimedGlobalControl := by
  refine ⟨physical_creutz_selected_orbit_is_nonvacuous,
    physical_incomplete_gauge_orbit_is_nonvacuous, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  all_goals norm_num [PhysicalFiniteGaugeSelectedOrbitAt,
    PhysicalIncompleteFiniteGaugeOrbitAt, PhysicalFiniteGaugeInvariantAt,
    physicalOrbitRepresentativeMissingControl,
    physicalOrbitCompletenessMissingControl,
    physicalIncompleteOrbitClaimedPhysicalControl,
    physicalSelectedOrbitClaimedGlobalControl,
    physicalIncompleteFiniteGaugeOrbitReadout,
    physicalCreutz1980SU2GaugeReadout,
    physicalWilson1974CompactGaugeReadout]

theorem finite_regulated_gauge_symmetry_does_not_prove_area_law_or_continuum :
    PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
      physicalCreutz1980SU2GaugeReadout.areaLawDerived = false ∧
        physicalCreutz1980SU2GaugeReadout.continuumLorentzInvarianceEstablished =
            false ∧
          physicalCreutz1980SU2GaugeReadout.continuumExistenceProved = false ∧
            physicalFiniteGaugePossibility.TentativeAt
                physicalFiniteGaugeEstablishment
                  .gaugeInvarianceAloneProvesConfinement
                    .creutz1980PureSU2 ∧
              physicalFiniteGaugePossibility.TentativeAt
                  physicalFiniteGaugeEstablishment
                    .finiteCutoffProvesContinuumExistence
                      .creutz1980PureSU2 := by
  refine ⟨physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [PossibilityStatusContext.TentativeAt,
      physicalFiniteGaugePossibility, physicalFiniteGaugeEstablishment]

theorem additive_u1_and_multiplicative_su2_transformations_remain_distinct :
    PhysicalWilsonEndpointPlaquetteGaugeAt
        physicalWilson1974CompactGaugeReadout ∧
      PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
        physicalWilson1974CompactGaugeReadout.gaugeGroup ≠
            physicalCreutz1980SU2GaugeReadout.gaugeGroup ∧
          physicalWilson1974CompactGaugeReadout.mechanism ≠
            physicalCreutz1980SU2GaugeReadout.mechanism := by
  exact ⟨physical_wilson_compact_endpoint_gauge_is_nonvacuous,
    physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    by decide, by decide⟩

theorem finite_regulator_gauge_source_overclaims_remain_epistemically_open :
    physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
        .openLinkIsGaugeInvariant .wilson1974CompactAbelian ∧
      physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
          .compactIntegrationRequiresGaugeFixing .wilson1974CompactAbelian ∧
        physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
            .incompleteOrbitGivesPhysicalValues .creutz1980PureSU2 ∧
          physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
              .selectedOrbitCompletenessIsGlobalClassification .creutz1980PureSU2 ∧
            physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
                .gaugeInvarianceAloneProvesConfinement .creutz1980PureSU2 ∧
              physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
                  .finiteCutoffRestoresContinuumLorentzSymmetry .creutz1980PureSU2 ∧
                physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
                    .finiteCutoffProvesContinuumExistence .wilson1974CompactAbelian ∧
                  physicalFiniteGaugePossibility.TentativeAt physicalFiniteGaugeEstablishment
                      .gaugeFixingAcceleratesHeatBathSampling .creutz1980PureSU2 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalFiniteGaugePossibility, physicalFiniteGaugeEstablishment]

theorem
    finite_gauge_distinguishes_compact_endpoint_transformations_plaquette_traces_haar_orbits_and_cutoff_scope :
    PhysicalWilsonEndpointPlaquetteGaugeAt
        physicalWilson1974CompactGaugeReadout ∧
      PhysicalCreutzSU2EndpointGaugeAt physicalCreutz1980SU2GaugeReadout ∧
        PhysicalCreutzUnfixedSamplingAt physicalCreutz1980SU2GaugeReadout ∧
          PhysicalFiniteGaugeSelectedOrbitAt physicalCreutz1980SU2GaugeReadout ∧
            PhysicalIncompleteFiniteGaugeOrbitAt
                physicalIncompleteFiniteGaugeOrbitReadout ∧
              physicalWilson1974CompactGaugeReadout.originalPlaquettePhase =
                  1 ∧
                physicalCreutz1980SU2GaugeReadout.openTraceAfter = -2 ∧
                  physicalCreutz1980SU2GaugeReadout.gaugeFixedIterations = 40 ∧
                    physicalCreutz1980SU2GaugeReadout.continuumExistenceProved =
                      false := by
  exact ⟨physical_wilson_compact_endpoint_gauge_is_nonvacuous,
    physical_creutz_su2_endpoint_gauge_is_nonvacuous,
    physical_creutz_unfixed_sampling_is_nonvacuous,
    physical_creutz_selected_orbit_is_nonvacuous,
    physical_incomplete_gauge_orbit_is_nonvacuous, rfl, rfl, rfl, rfl⟩

end Countermodels

end FiniteRegulatorGaugeInvarianceContext

end PhysicsLogic.Framework
