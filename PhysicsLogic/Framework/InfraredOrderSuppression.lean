import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Infrared Order Suppression

Mermin-Wagner 1966 and generalized global symmetries 2014 independently use
the same narrow logical route. A valid physical description selects a system,
symmetry, and charged order parameter. A paper-local infrared calculation
shows that a real expectation tends to zero in an explicitly selected limit.
A separate physical bridge interprets this suppression as absence of
spontaneous breaking for that symmetry. Other order channels need not vanish.

The neutral shared route deliberately does not identify those calculations.
Separate source-valued countermodels retain magnetic Bogoliubov bounds,
thermodynamic order, vortex energetics, surviving topological order, form
degree, and Wilson-loop suppression without adding them to that common route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open Filter Topology
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uSymmetry uOrder uRegime uTheory uWorld uDerivation

/-- The selected, proof-free physical data of one infrared no-order route. -/
structure InfraredOrderSuppressionModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  description : Description
  system : System
  symmetry : Symmetry
  orderParameter : OrderParameter
  regime : Regime
  limitFilter : Filter Real
  expectation : Real -> Real
  otherOrderValue : Real
  validAt : Description -> Regime -> Prop
  descriptionModelsSystemAt : Description -> System -> Regime -> Prop
  symmetryPresentAt : Symmetry -> System -> Regime -> Prop
  chargedUnderAt : OrderParameter -> Symmetry -> System -> Regime -> Prop
  symmetryBrokenAt : Symmetry -> System -> Regime -> Prop

/--
Proof-free physical indices selected by one infrared no-order route. The
expectation calculation and its interpretation bridge remain relations on the
model rather than fields of this constraint.
-/
structure InfraredOrderSuppressionConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  description : Description
  system : System
  symmetry : Symmetry
  orderParameter : OrderParameter
  regime : Regime
  limitFilter : Filter Real

/--
The shared physical constraint paired with one typed paper-local derivation.
The derivation token is proof-free; its realization relation is supplied by
the paper and is not reconstructed from the shared no-order endpoint.
-/
structure InfraredOrderSuppressionDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  infraredConstraint :
    InfraredOrderSuppressionConstraint
      Description System Symmetry OrderParameter Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The physical phenomenon explained by the route: the selected charged order is
infrared-suppressed and its selected symmetry is unbroken. The phenomenon
stores neither the paper-local calculation nor any claim about other order.
-/
structure InfraredSuppressedUnbrokenSymmetryPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  description : Description
  system : System
  symmetry : Symmetry
  orderParameter : OrderParameter
  regime : Regime
  limitFilter : Filter Real

/-- The containing theory is distinct from the selected calculation model. -/
structure InfraredOrderSuppressionTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    InfraredOrderSuppressionModel
      Description System Symmetry OrderParameter Regime

/-- The represented physical system is distinct from theory and model. -/
structure InfraredOrderSuppressionWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  world : World
  model :
    InfraredOrderSuppressionModel
      Description System Symmetry OrderParameter Regime

inductive InfraredOrderSuppressionClaim where
  | selectedSemantics
  | validDescription
  | representedSystem
  | selectedSymmetry
  | chargedOrderParameter
  | selectedInfraredSetup
  | expectationSuppressed
  | noBreakingBridge
  | routeApplicable
  | symmetryUnbroken
  | establishedNoOrder
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretations of the shared claims. -/
structure InfraredOrderSuppressionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  theoryUsesInfraredModel :
    Theory ->
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime -> Prop
  infraredModelRepresentsWorld :
    InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime ->
      InfraredOrderSuppressionClaim -> Prop
  physicalClaim :
    World ->
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime ->
      InfraredOrderSuppressionClaim -> Prop

/-- Neutral proposition-valued semantics for the selected no-order route. -/
structure InfraredOrderSuppressionContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OrderParameter : Type uOrder)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedSymmetry : Symmetry
  selectedOrderParameter : OrderParameter
  selectedRegime : Regime
  selectedLimitFilter : Filter Real
  selectedExpectation : Real -> Real
  selectedOtherOrderValue : Real
  validity : ValidityContext Description Regime
  descriptionModelsSystemAt : Description -> System -> Regime -> Prop
  symmetryPresentAt : Symmetry -> System -> Regime -> Prop
  chargedUnderAt : OrderParameter -> Symmetry -> System -> Regime -> Prop
  symmetryBrokenAt : Symmetry -> System -> Regime -> Prop

def infraredOrderSuppressionTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    {OrderParameter : Type uOrder}
    {Regime : Type uRegime}
    (theory : Theory)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) :
    InfraredOrderSuppressionTheory
      Theory Description System Symmetry OrderParameter Regime :=
  ⟨theory, model⟩

def infraredOrderSuppressionWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    {OrderParameter : Type uOrder}
    {Regime : Type uRegime}
    (world : World)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) :
    InfraredOrderSuppressionWorld
      World Description System Symmetry OrderParameter Regime :=
  ⟨world, model⟩

namespace InfraredOrderSuppressionModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Symmetry : Type uSymmetry}
  {OrderParameter : Type uOrder}
  {Regime : Type uRegime}

def SelectedInfraredSetupAt
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  model.validAt model.description model.regime /\
    model.descriptionModelsSystemAt
        model.description model.system model.regime /\
      model.symmetryPresentAt model.symmetry model.system model.regime /\
        model.chargedUnderAt model.orderParameter model.symmetry model.system
          model.regime

/-- The real order expectation tends to zero in the selected infrared limit. -/
def ExpectationSuppressedAt
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  Tendsto model.expectation model.limitFilter (nhds 0)

/-- The physical interpretation bridge is separate from the calculation. -/
def SuppressedOrderImpliesUnbrokenAt
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  model.SelectedInfraredSetupAt ->
    model.ExpectationSuppressedAt ->
      Not (model.symmetryBrokenAt model.symmetry model.system model.regime)

/-- Direct, inhabited output semantics, with other-order data left unconstrained. -/
def NonvacuousInfraredOrderSuppressionAt
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  model.SelectedInfraredSetupAt /\
    model.ExpectationSuppressedAt /\
      Not (model.symmetryBrokenAt model.symmetry model.system model.regime)

/-- The exact physical indices selected by this infrared no-order route. -/
def selectedInfraredOrderSuppressionConstraint
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) :
    InfraredOrderSuppressionConstraint
      Description System Symmetry OrderParameter Regime where
  description := model.description
  system := model.system
  symmetry := model.symmetry
  orderParameter := model.orderParameter
  regime := model.regime
  limitFilter := model.limitFilter

/-- The selected physical indices paired with one paper-local derivation. -/
def selectedInfraredOrderSuppressionDerivationConstraint
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    InfraredOrderSuppressionDerivationConstraint
      Description System Symmetry OrderParameter Regime Derivation where
  infraredConstraint := model.selectedInfraredOrderSuppressionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected infrared-suppressed, unbroken-symmetry phenomenon. -/
def selectedInfraredSuppressedUnbrokenSymmetryPhenomenon
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) :
    InfraredSuppressedUnbrokenSymmetryPhenomenon
      Description System Symmetry OrderParameter Regime where
  description := model.description
  system := model.system
  symmetry := model.symmetry
  orderParameter := model.orderParameter
  regime := model.regime
  limitFilter := model.limitFilter

end InfraredOrderSuppressionModel

namespace InfraredOrderSuppressionContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Symmetry : Type uSymmetry}
  {OrderParameter : Type uOrder}
  {Regime : Type uRegime}

def modelAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (description : Description) (system : System) (symmetry : Symmetry)
    (orderParameter : OrderParameter) (regime : Regime)
    (limitFilter : Filter Real) (expectation : Real -> Real)
    (otherOrderValue : Real) :
    InfraredOrderSuppressionModel
      Description System Symmetry OrderParameter Regime where
  description := description
  system := system
  symmetry := symmetry
  orderParameter := orderParameter
  regime := regime
  limitFilter := limitFilter
  expectation := expectation
  otherOrderValue := otherOrderValue
  validAt := context.validity.validAt
  descriptionModelsSystemAt := context.descriptionModelsSystemAt
  symmetryPresentAt := context.symmetryPresentAt
  chargedUnderAt := context.chargedUnderAt
  symmetryBrokenAt := context.symmetryBrokenAt

def selectedModel
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime) :
    InfraredOrderSuppressionModel
      Description System Symmetry OrderParameter Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedSymmetry context.selectedOrderParameter
      context.selectedRegime context.selectedLimitFilter
        context.selectedExpectation context.selectedOtherOrderValue

def SelectedInfraredOrderSuppressionSemanticsAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  model = context.selectedModel

def InfraredOrderSuppressionRouteApplicableAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  context.SelectedInfraredOrderSuppressionSemanticsAt model /\
    model.SelectedInfraredSetupAt /\
      model.ExpectationSuppressedAt /\
        model.SuppressedOrderImpliesUnbrokenAt

/-- The established result is output-led: it stores no calculation contract. -/
def EstablishedInfraredOrderSuppressionAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  context.SelectedInfraredOrderSuppressionSemanticsAt model /\
    model.NonvacuousInfraredOrderSuppressionAt

/--
Ordinary structural explanation keeps exactly the selected infrared route and
the resulting nonvacuous no-order phenomenon, without paper-local provenance.
-/
def toStructuralExplanationContext
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) :
    StructuralExplanationContext
      (InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
      (InfraredOrderSuppressionConstraint
        Description System Symmetry OrderParameter Regime)
      (InfraredSuppressedUnbrokenSymmetryPhenomenon
        Description System Symmetry OrderParameter Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = candidate.selectedInfraredOrderSuppressionConstraint /\
        regime = candidate.regime /\
          context.InfraredOrderSuppressionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon =
          candidate.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon /\
        regime = candidate.regime /\
          candidate.NonvacuousInfraredOrderSuppressionAt

/--
Source-sensitive explanation retains the ordinary route together with one
independently realized paper-local derivation token.
-/
def toSourceStructuralExplanationContext
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
      (InfraredOrderSuppressionDerivationConstraint
        Description System Symmetry OrderParameter Regime Derivation)
      (InfraredSuppressedUnbrokenSymmetryPhenomenon
        Description System Symmetry OrderParameter Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedInfraredOrderSuppressionDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedInfraredOrderSuppressionConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The complete shared route structurally explains the selected no-order result. -/
def DirectStructuralInfraredOrderSuppressionExplanationAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon model.regime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralInfraredOrderSuppressionExplanationAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains
      model model.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon model.regime

def InfraredOrderSuppressionClaimHoldsAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
    (claim : InfraredOrderSuppressionClaim) : Prop :=
  match claim with
  | .selectedSemantics =>
      context.SelectedInfraredOrderSuppressionSemanticsAt model
  | .validDescription =>
      model.validAt model.description model.regime
  | .representedSystem =>
      model.descriptionModelsSystemAt
        model.description model.system model.regime
  | .selectedSymmetry =>
      model.symmetryPresentAt model.symmetry model.system model.regime
  | .chargedOrderParameter =>
      model.chargedUnderAt model.orderParameter model.symmetry model.system
        model.regime
  | .selectedInfraredSetup =>
      model.SelectedInfraredSetupAt
  | .expectationSuppressed =>
      model.ExpectationSuppressedAt
  | .noBreakingBridge =>
      model.SuppressedOrderImpliesUnbrokenAt
  | .routeApplicable =>
      context.InfraredOrderSuppressionRouteApplicableAt model
  | .symmetryUnbroken =>
      Not (model.symmetryBrokenAt model.symmetry model.system model.regime)
  | .establishedNoOrder =>
      context.EstablishedInfraredOrderSuppressionAt model

def toTheoryModelContext
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime) :
    TheoryModelContext
      (InfraredOrderSuppressionWorld
        World Description System Symmetry OrderParameter Regime)
      (InfraredOrderSuppressionTheory
        Theory Description System Symmetry OrderParameter Regime)
      (InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
      InfraredOrderSuppressionClaim Unit where
  modelOf := fun model theory =>
    model = theory.model /\
      interpretation.theoryUsesInfraredModel theory.theory model
  represents := fun model world _ =>
    model = world.model /\
      interpretation.infraredModelRepresentsWorld model world.world
  modelEntails := fun model claim _ =>
    context.InfraredOrderSuppressionClaimHoldsAt model claim
  theoryEntails := fun theory claim _ =>
    interpretation.theoryClaim theory.theory theory.model claim
  trueIn := fun world claim _ =>
    interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime)
    (theory : Theory) (world : World)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  (context.toTheoryModelContext interpretation).ModelConclusionsTransferToTheory
      model (infraredOrderSuppressionTheoryAt theory model) () /\
    (context.toTheoryModelContext interpretation).ModelConclusionsAreWorldSound
      model (infraredOrderSuppressionWorldAt world model) ()

def TheoryModelGroundedInfraredOrderSuppressionAt
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime)
    (theory : Theory) (world : World)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime) : Prop :=
  context.EstablishedInfraredOrderSuppressionAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_suppression_and_bridge_make_infrared_route_applicable
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    (model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime)
    (selected : context.SelectedInfraredOrderSuppressionSemanticsAt model)
    (setup : model.SelectedInfraredSetupAt)
    (suppressed : model.ExpectationSuppressedAt)
    (bridge : model.SuppressedOrderImpliesUnbrokenAt) :
    context.InfraredOrderSuppressionRouteApplicableAt model :=
  ⟨selected, setup, suppressed, bridge⟩

theorem applicable_infrared_route_establishes_unbroken_symmetry
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (applicable : context.InfraredOrderSuppressionRouteApplicableAt model) :
    context.EstablishedInfraredOrderSuppressionAt model := by
  exact ⟨applicable.1, applicable.2.1, applicable.2.2.1,
    applicable.2.2.2 applicable.2.1 applicable.2.2.1⟩

/--
The complete shared infrared route gives an ordinary structural explanation
of the selected suppressed-order, unbroken-symmetry phenomenon.
-/
theorem
    applicable_infrared_route_realizes_structural_infrared_order_suppression_explanation
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (applicable : context.InfraredOrderSuppressionRouteApplicableAt model) :
    context.DirectStructuralInfraredOrderSuppressionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedInfraredOrderSuppressionConstraint
      model.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateApplicable⟩
    exact
      ⟨rfl, rfl, rfl,
        (context.applicable_infrared_route_establishes_unbroken_symmetry
          candidateApplicable).2⟩

/--
A realized source derivation and the raw applicable infrared route give the
source-sensitive explanation without consuming an established endpoint.
-/
theorem
    source_derivation_and_applicable_infrared_route_realize_source_structural_infrared_order_suppression_explanation
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.InfraredOrderSuppressionRouteApplicableAt model) :
    context.SourceStructuralInfraredOrderSuppressionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedInfraredOrderSuppressionDerivationConstraint
      sourceDerivation derivationObtains)
    model.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateApplicable⟩
    exact
      ⟨rfl, rfl, rfl,
        (context.applicable_infrared_route_establishes_unbroken_symmetry
          candidateApplicable).2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_infrared_order_suppression_explanation_exposes_derivation
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralInfraredOrderSuppressionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_infrared_order_suppression_explanation_entails_ordinary_explanation
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralInfraredOrderSuppressionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralInfraredOrderSuppressionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, applicable⟩
  exact
    context
      |>.applicable_infrared_route_realizes_structural_infrared_order_suppression_explanation
        applicable

/-- Structural explanation entails the nonvacuous no-order endpoint. -/
theorem
    structural_infrared_order_suppression_explanation_entails_nonvacuous_no_order
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (explanation :
      context.DirectStructuralInfraredOrderSuppressionExplanationAt model) :
    model.NonvacuousInfraredOrderSuppressionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedInfraredSuppressedUnbrokenSymmetryPhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem established_infrared_suppression_exhibits_nonvacuous_no_order
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (established : context.EstablishedInfraredOrderSuppressionAt model) :
    model.NonvacuousInfraredOrderSuppressionAt :=
  established.2

theorem established_infrared_suppression_realizes_every_shared_claim
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (established : context.EstablishedInfraredOrderSuppressionAt model) :
    forall claim,
      context.InfraredOrderSuppressionClaimHoldsAt model claim := by
  have setup := established.2.1
  have suppressed := established.2.2.1
  have unbroken := established.2.2.2
  have bridge : model.SuppressedOrderImpliesUnbrokenAt :=
    fun _setup _suppressed => unbroken
  have route : context.InfraredOrderSuppressionRouteApplicableAt model :=
    ⟨established.1, setup, suppressed, bridge⟩
  intro claim
  cases claim with
  | selectedSemantics => exact established.1
  | validDescription => exact setup.1
  | representedSystem => exact setup.2.1
  | selectedSymmetry => exact setup.2.2.1
  | chargedOrderParameter => exact setup.2.2.2
  | selectedInfraredSetup => exact setup
  | expectationSuppressed => exact suppressed
  | noBreakingBridge => exact bridge
  | routeApplicable => exact route
  | symmetryUnbroken => exact unbroken
  | establishedNoOrder => exact established

theorem infrared_model_inputs_establish_theory_model_grounding
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime)
    {theory : Theory} {world : World}
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (theoryUse : interpretation.theoryUsesInfraredModel theory model)
    (worldRepresentation :
      interpretation.infraredModelRepresentsWorld model world)
    (theoryTransfer : forall claim,
      context.InfraredOrderSuppressionClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (worldTransfer : forall claim,
      context.InfraredOrderSuppressionClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · exact ⟨⟨rfl, theoryUse⟩, theoryTransfer⟩
  · exact ⟨⟨rfl, worldRepresentation⟩, worldTransfer⟩

theorem established_infrared_suppression_and_grounding_establish_grounded_result
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime)
    {theory : Theory} {world : World}
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (established : context.EstablishedInfraredOrderSuppressionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedInfraredOrderSuppressionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_infrared_suppression_transfers_every_shared_claim
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      InfraredOrderSuppressionInterpretation
        Theory World Description System Symmetry OrderParameter Regime)
    {theory : Theory} {world : World}
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (grounded :
      context.TheoryModelGroundedInfraredOrderSuppressionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (infraredOrderSuppressionTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (infraredOrderSuppressionWorldAt world model) claim () := by
  intro claim
  have consequence :=
    context.established_infrared_suppression_realizes_every_shared_claim
      grounded.1 claim
  exact ⟨grounded.2.1.2 claim consequence,
    grounded.2.2.2 claim consequence⟩

/-- Whole-model equality retains every selected index and relation family. -/
theorem selected_infrared_order_suppression_components_are_not_semantically_inert
    (context :
      InfraredOrderSuppressionContext
        Description System Symmetry OrderParameter Regime)
    {model :
      InfraredOrderSuppressionModel
        Description System Symmetry OrderParameter Regime}
    (selected : context.SelectedInfraredOrderSuppressionSemanticsAt model) :
    model.description = context.selectedDescription /\
      model.system = context.selectedSystem /\
        model.symmetry = context.selectedSymmetry /\
          model.orderParameter = context.selectedOrderParameter /\
            model.regime = context.selectedRegime /\
              model.limitFilter = context.selectedLimitFilter /\
                model.expectation = context.selectedExpectation /\
                  model.otherOrderValue = context.selectedOtherOrderValue /\
                    model.validAt = context.validity.validAt /\
                      model.descriptionModelsSystemAt =
                          context.descriptionModelsSystemAt /\
                        model.symmetryPresentAt =
                            context.symmetryPresentAt /\
                          model.chargedUnderAt = context.chargedUnderAt /\
                            model.symmetryBrokenAt =
                              context.symmetryBrokenAt := by
  subst model
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Countermodels

def brokenWithSuppressedExpectation :
    InfraredOrderSuppressionContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedSymmetry := ()
  selectedOrderParameter := ()
  selectedRegime := ()
  selectedLimitFilter := atTop
  selectedExpectation := fun _ => 0
  selectedOtherOrderValue := 1
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystemAt := fun _ _ _ => True
  symmetryPresentAt := fun _ _ _ => True
  chargedUnderAt := fun _ _ _ _ => True
  symmetryBrokenAt := fun _ _ _ => True

theorem suppression_without_physical_bridge_does_not_forbid_breaking :
    let context := brokenWithSuppressedExpectation
    let model := context.selectedModel
    model.SelectedInfraredSetupAt /\ model.ExpectationSuppressedAt /\
      model.otherOrderValue = 1 /\
        model.symmetryBrokenAt model.symmetry model.system model.regime /\
          Not (model.SuppressedOrderImpliesUnbrokenAt) := by
  dsimp [brokenWithSuppressedExpectation, selectedModel, modelAt,
    InfraredOrderSuppressionModel.SelectedInfraredSetupAt,
    InfraredOrderSuppressionModel.ExpectationSuppressedAt,
    InfraredOrderSuppressionModel.SuppressedOrderImpliesUnbrokenAt]
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, tendsto_const_nhds,
    rfl, trivial, ?_⟩
  intro bridge
  exact bridge ⟨trivial, trivial, trivial, trivial⟩ tendsto_const_nhds trivial

def brokenWithUnsuppressedExpectation :
    InfraredOrderSuppressionContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedSymmetry := ()
  selectedOrderParameter := ()
  selectedRegime := ()
  selectedLimitFilter := atTop
  selectedExpectation := fun _ => 1
  selectedOtherOrderValue := 1
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystemAt := fun _ _ _ => True
  symmetryPresentAt := fun _ _ _ => True
  chargedUnderAt := fun _ _ _ _ => True
  symmetryBrokenAt := fun _ _ _ => True

theorem charged_scope_without_expectation_suppression_does_not_forbid_breaking :
    let context := brokenWithUnsuppressedExpectation
    let model := context.selectedModel
    model.SelectedInfraredSetupAt /\ model.otherOrderValue = 1 /\
      model.symmetryBrokenAt model.symmetry model.system model.regime /\
        Not (model.ExpectationSuppressedAt) := by
  dsimp [brokenWithUnsuppressedExpectation, selectedModel, modelAt,
    InfraredOrderSuppressionModel.SelectedInfraredSetupAt,
    InfraredOrderSuppressionModel.ExpectationSuppressedAt]
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, rfl, trivial, ?_⟩
  intro suppressed
  have equal : (1 : Real) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds suppressed
  norm_num at equal

inductive PhysicalInfraredDescription where
  | lowDimensionalHeisenbergMagnet
  | planarSpinWaveFilm
  | higherFormCoulombGaugeField
deriving DecidableEq, Repr

inductive PhysicalInfraredSystem where
  | isotropicHeisenbergSpinLattice
  | planarXYFilm
  | threeDimensionalOneFormGaugeField
deriving DecidableEq, Repr

inductive PhysicalInfraredSymmetry where
  | continuousSpinRotation
  | planarPhaseRotation
  | continuousElectricOneForm
deriving DecidableEq, Repr

inductive PhysicalInfraredOrderParameter where
  | ferromagneticMagnetization
  | antiferromagneticMagnetization
  | planarMagnetization
  | chargedWilsonLoop
deriving DecidableEq, Repr

inductive PhysicalInfraredRegime where
  | positiveTemperatureLowDimensionalSpin
  | twoDimensionalBoundVortexFilm
  | threeDimensionalContinuousOneFormInfrared
deriving DecidableEq, Repr

def physicalMerminWagnerInfraredContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime where
  selectedDescription := .lowDimensionalHeisenbergMagnet
  selectedSystem := .isotropicHeisenbergSpinLattice
  selectedSymmetry := .continuousSpinRotation
  selectedOrderParameter := .ferromagneticMagnetization
  selectedRegime := .positiveTemperatureLowDimensionalSpin
  selectedLimitFilter := nhdsWithin (0 : Real) (Set.Ioi 0)
  selectedExpectation := fun _ => 0
  selectedOtherOrderValue := 0
  validity :=
    { validAt := fun description regime =>
        match description, regime with
        | .lowDimensionalHeisenbergMagnet,
            .positiveTemperatureLowDimensionalSpin => True
        | .planarSpinWaveFilm, .twoDimensionalBoundVortexFilm => True
        | .higherFormCoulombGaugeField,
            .threeDimensionalContinuousOneFormInfrared => True
        | _, _ => False }
  descriptionModelsSystemAt := fun description system regime =>
    match description, system, regime with
    | .lowDimensionalHeisenbergMagnet, .isotropicHeisenbergSpinLattice,
        .positiveTemperatureLowDimensionalSpin => True
    | .planarSpinWaveFilm, .planarXYFilm,
        .twoDimensionalBoundVortexFilm => True
    | .higherFormCoulombGaugeField, .threeDimensionalOneFormGaugeField,
        .threeDimensionalContinuousOneFormInfrared => True
    | _, _, _ => False
  symmetryPresentAt := fun symmetry system regime =>
    match symmetry, system, regime with
    | .continuousSpinRotation, .isotropicHeisenbergSpinLattice,
        .positiveTemperatureLowDimensionalSpin => True
    | .planarPhaseRotation, .planarXYFilm,
        .twoDimensionalBoundVortexFilm => True
    | .continuousElectricOneForm, .threeDimensionalOneFormGaugeField,
        .threeDimensionalContinuousOneFormInfrared => True
    | _, _, _ => False
  chargedUnderAt := fun order symmetry system regime =>
    match order, symmetry, system, regime with
    | .ferromagneticMagnetization, .continuousSpinRotation,
        .isotropicHeisenbergSpinLattice,
        .positiveTemperatureLowDimensionalSpin => True
    | .antiferromagneticMagnetization, .continuousSpinRotation,
        .isotropicHeisenbergSpinLattice,
        .positiveTemperatureLowDimensionalSpin => True
    | .planarMagnetization, .planarPhaseRotation, .planarXYFilm,
        .twoDimensionalBoundVortexFilm => True
    | .chargedWilsonLoop, .continuousElectricOneForm,
        .threeDimensionalOneFormGaugeField,
        .threeDimensionalContinuousOneFormInfrared => True
    | _, _, _, _ => False
  symmetryBrokenAt := fun symmetry system regime =>
    match symmetry, system, regime with
    | .continuousSpinRotation, .isotropicHeisenbergSpinLattice,
        .positiveTemperatureLowDimensionalSpin => False
    | .planarPhaseRotation, .planarXYFilm,
        .twoDimensionalBoundVortexFilm => False
    | .continuousElectricOneForm, .threeDimensionalOneFormGaugeField,
        .threeDimensionalContinuousOneFormInfrared => False
    | _, _, _ => True

def physicalMerminWagnerInfraredModel :=
  physicalMerminWagnerInfraredContext.selectedModel

def antiferromagneticInfraredControlContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { physicalMerminWagnerInfraredContext with
    selectedOrderParameter := .antiferromagneticMagnetization }

def antiferromagneticInfraredControlModel :=
  antiferromagneticInfraredControlContext.selectedModel

def physicalUnchargedMagnetizationContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { physicalMerminWagnerInfraredContext with
    chargedUnderAt := fun order symmetry system regime =>
      match order, symmetry, system, regime with
      | .antiferromagneticMagnetization, .continuousSpinRotation,
          .isotropicHeisenbergSpinLattice,
          .positiveTemperatureLowDimensionalSpin => True
      | .planarMagnetization, .planarPhaseRotation, .planarXYFilm,
          .twoDimensionalBoundVortexFilm => True
      | .chargedWilsonLoop, .continuousElectricOneForm,
          .threeDimensionalOneFormGaugeField,
          .threeDimensionalContinuousOneFormInfrared => True
      | _, _, _, _ => False }

def physicalUnchargedMagnetizationModel :=
  physicalUnchargedMagnetizationContext.selectedModel

def physicalSuppressedButBrokenSpinContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { physicalMerminWagnerInfraredContext with
    symmetryBrokenAt := fun symmetry system regime =>
      match symmetry, system, regime with
      | .continuousSpinRotation, .isotropicHeisenbergSpinLattice,
          .positiveTemperatureLowDimensionalSpin => True
      | _, _, _ => False }

def physicalSuppressedButBrokenSpinModel :=
  physicalSuppressedButBrokenSpinContext.selectedModel

def boundVortexPlanarInfraredControlContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { physicalMerminWagnerInfraredContext with
    selectedDescription := .planarSpinWaveFilm
    selectedSystem := .planarXYFilm
    selectedSymmetry := .planarPhaseRotation
    selectedOrderParameter := .planarMagnetization
    selectedRegime := .twoDimensionalBoundVortexFilm
    selectedOtherOrderValue := 1 }

def boundVortexPlanarInfraredControlModel :=
  boundVortexPlanarInfraredControlContext.selectedModel

noncomputable def higherFormWilsonLoopInfraredControlContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { physicalMerminWagnerInfraredContext with
    selectedDescription := .higherFormCoulombGaugeField
    selectedSystem := .threeDimensionalOneFormGaugeField
    selectedSymmetry := .continuousElectricOneForm
    selectedOrderParameter := .chargedWilsonLoop
    selectedRegime := .threeDimensionalContinuousOneFormInfrared
    selectedLimitFilter := atTop
    selectedExpectation := fun separation => Real.exp (-separation)
    selectedOtherOrderValue := 1 }

noncomputable def higherFormWilsonLoopInfraredControlModel :=
  higherFormWilsonLoopInfraredControlContext.selectedModel

noncomputable def chargedLoopWithoutInfraredSuppressionContext :
    InfraredOrderSuppressionContext
      PhysicalInfraredDescription PhysicalInfraredSystem
      PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
      PhysicalInfraredRegime :=
  { higherFormWilsonLoopInfraredControlContext with
    selectedExpectation := fun _ => 1
    symmetryBrokenAt := fun symmetry system regime =>
      match symmetry, system, regime with
      | .continuousElectricOneForm, .threeDimensionalOneFormGaugeField,
          .threeDimensionalContinuousOneFormInfrared => True
      | _, _, _ => False }

noncomputable def chargedLoopWithoutInfraredSuppressionModel :=
  chargedLoopWithoutInfraredSuppressionContext.selectedModel

theorem
    infrared_order_distinguishes_magnets_vortices_wilson_loops_charge_and_surviving_order :
    physicalMerminWagnerInfraredModel.system ≠
        boundVortexPlanarInfraredControlModel.system ∧
      boundVortexPlanarInfraredControlModel.system ≠
          higherFormWilsonLoopInfraredControlModel.system ∧
        physicalMerminWagnerInfraredModel.symmetry ≠
            higherFormWilsonLoopInfraredControlModel.symmetry ∧
          physicalMerminWagnerInfraredModel.orderParameter ≠
              antiferromagneticInfraredControlModel.orderParameter ∧
            boundVortexPlanarInfraredControlModel.orderParameter ≠
                higherFormWilsonLoopInfraredControlModel.orderParameter ∧
              physicalUnchargedMagnetizationModel.ExpectationSuppressedAt ∧
                ¬physicalUnchargedMagnetizationModel.SelectedInfraredSetupAt ∧
                  physicalSuppressedButBrokenSpinModel.ExpectationSuppressedAt ∧
                    physicalSuppressedButBrokenSpinModel.symmetryBrokenAt
                      .continuousSpinRotation
                        .isotropicHeisenbergSpinLattice
                          .positiveTemperatureLowDimensionalSpin ∧
                      ¬physicalSuppressedButBrokenSpinModel.SuppressedOrderImpliesUnbrokenAt ∧
                        ¬chargedLoopWithoutInfraredSuppressionModel.ExpectationSuppressedAt ∧
                          boundVortexPlanarInfraredControlModel.otherOrderValue = 1 ∧
                            physicalMerminWagnerInfraredContext.EstablishedInfraredOrderSuppressionAt
                                physicalMerminWagnerInfraredModel ∧
                              antiferromagneticInfraredControlContext.EstablishedInfraredOrderSuppressionAt
                                  antiferromagneticInfraredControlModel ∧
                                boundVortexPlanarInfraredControlContext.EstablishedInfraredOrderSuppressionAt
                                    boundVortexPlanarInfraredControlModel ∧
                                  higherFormWilsonLoopInfraredControlContext.EstablishedInfraredOrderSuppressionAt
                                      higherFormWilsonLoopInfraredControlModel := by
  have unchargedSuppressed :
      physicalUnchargedMagnetizationModel.ExpectationSuppressedAt := by
    exact tendsto_const_nhds
  have unchargedSetupAbsent :
      ¬physicalUnchargedMagnetizationModel.SelectedInfraredSetupAt := by
    intro setup
    exact setup.2.2.2
  have suppressedBroken :
      physicalSuppressedButBrokenSpinModel.ExpectationSuppressedAt := by
    exact tendsto_const_nhds
  have noBreakingBridge :
      ¬physicalSuppressedButBrokenSpinModel.SuppressedOrderImpliesUnbrokenAt := by
    intro bridge
    exact bridge ⟨trivial, trivial, trivial, trivial⟩
      suppressedBroken trivial
  have noLoopSuppression :
      ¬chargedLoopWithoutInfraredSuppressionModel.ExpectationSuppressedAt := by
    intro suppressed
    have constantLimit :
        Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1) :=
      tendsto_const_nhds
    have equality : (1 : Real) = 0 :=
      tendsto_nhds_unique constantLimit suppressed
    norm_num at equality
  have merminWagnerEstablished :
      physicalMerminWagnerInfraredContext.EstablishedInfraredOrderSuppressionAt
        physicalMerminWagnerInfraredModel := by
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      tendsto_const_nhds, id⟩
  have antiferromagneticEstablished :
      antiferromagneticInfraredControlContext.EstablishedInfraredOrderSuppressionAt
        antiferromagneticInfraredControlModel := by
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      tendsto_const_nhds, id⟩
  have boundVortexEstablished :
      boundVortexPlanarInfraredControlContext.EstablishedInfraredOrderSuppressionAt
        boundVortexPlanarInfraredControlModel := by
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      tendsto_const_nhds, id⟩
  have higherFormEstablished :
      higherFormWilsonLoopInfraredControlContext.EstablishedInfraredOrderSuppressionAt
        higherFormWilsonLoopInfraredControlModel := by
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      Real.tendsto_exp_neg_atTop_nhds_zero, id⟩
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    unchargedSuppressed, unchargedSetupAbsent,
    suppressedBroken, trivial, noBreakingBridge, noLoopSuppression, rfl,
    merminWagnerEstablished, antiferromagneticEstablished,
    boundVortexEstablished, higherFormEstablished⟩

/-- A deliberately absent source token for the provenance countermodel. -/
inductive MissingInfraredOrderSuppressionDerivation where
  | absent
deriving DecidableEq, Repr

def missingInfraredOrderSuppressionDerivationObtains :
    MissingInfraredOrderSuppressionDerivation -> Prop
  | .absent => False

/--
Completing the shared infrared route and its ordinary explanation does not
manufacture a paper-local derivation.
-/
theorem
    completed_infrared_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    let context := physicalMerminWagnerInfraredContext
    let model := context.selectedModel
    context.EstablishedInfraredOrderSuppressionAt model /\
      context.DirectStructuralInfraredOrderSuppressionExplanationAt model /\
        ¬context.SourceStructuralInfraredOrderSuppressionExplanationAt
          model .absent missingInfraredOrderSuppressionDerivationObtains := by
  dsimp
  have applicable :
      physicalMerminWagnerInfraredContext.InfraredOrderSuppressionRouteApplicableAt
        physicalMerminWagnerInfraredModel := by
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      tendsto_const_nhds, ?_⟩
    intro _setup _suppressed broken
    exact broken
  refine ⟨?_, ?_, ?_⟩
  · exact
      physicalMerminWagnerInfraredContext
        |>.applicable_infrared_route_establishes_unbroken_symmetry
          applicable
  · exact
      physicalMerminWagnerInfraredContext
        |>.applicable_infrared_route_realizes_structural_infrared_order_suppression_explanation
          applicable
  · intro sourceExplanation
    have missing :=
      physicalMerminWagnerInfraredContext
        |>.source_structural_infrared_order_suppression_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalInfraredSource where
  | merminWagner1966
  | kosterlitzThouless1973
  | generalizedGlobalSymmetries2014
deriving DecidableEq, Repr

inductive PhysicalInfraredDerivation where
  | finiteVolumeBogoliubovAndOrderedThermodynamicLimit
  | logarithmicVortexEntropyNeutralPairsAndScreening
  | higherFormDimensionCoulombPotentialAndWardSelection
deriving DecidableEq, Repr

inductive PhysicalInfraredSourceBranch where
  | merminWagnerPositiveTemperatureIsotropicScope
  | merminWagnerUniformMagneticChannel
  | merminWagnerStaggeredMagneticChannel
  | merminWagnerFiniteBogoliubovMode
  | merminWagnerOrderedLimitAndOtherOrder
  | merminWagnerAxialAnisotropicException
  | kosterlitzThoulessBoundVortexFreeEnergy
  | kosterlitzThoulessFreeVortexFreeEnergy
  | kosterlitzThoulessNeutralTopologicalOrder
  | kosterlitzThoulessScreenedCriticalUpperBound
  | kosterlitzThoulessSourceApplicabilityScope
  | higherFormContinuousDimensionThreshold
  | higherFormDiscreteDimensionThreshold
  | higherFormCoulombWilsonExpectation
  | higherFormCompactWardSelection
deriving DecidableEq, Repr

inductive PhysicalInfraredOrderingChannel where
  | uniform
  | staggered
deriving DecidableEq, Repr

inductive PhysicalInfraredSymmetryContinuity where
  | continuous
  | discrete
deriving DecidableEq, Repr

inductive PhysicalInfraredFieldAxis where
  | x
  | y
  | z
deriving DecidableEq, Repr

inductive PhysicalInfraredScopeClaim where
  | isotropicPositiveTemperatureMagneticOrderIsSuppressed
  | uniformAndStaggeredMagnetizationsAreDistinct
  | boundVortexPhaseRetainsTopologicalOrder
  | screenedVortexTransitionHasOnlyABareUpperEstimate
  | continuousHigherFormDimensionThreshold
  | discreteHigherFormDimensionThreshold
  | infraredSuppressionCanCoexistWithDivergentSusceptibility
  | absenceOfMagneticOrderExcludesEveryPhaseTransition
  | arbitraryAnisotropicMagnetAutomaticallyObeysIsotropicTheorem
  | boundedVortexEnergyProtectsChargedSuperconductor
  | isotropicHeisenbergMagnetHasTheSameVortexTransition
  | bareVortexTemperatureIsAnExactCriticalTemperature
  | finiteWilsonLoopExpectationIsExactlyZero
  | divergentPotentialSuppressesAnUnrelatedOrderParameter
  | naturalSubtractionAllowsFormDegreeAboveDimension
  | compactWardSelectionFollowsFromPotentialDivergenceAlone
deriving DecidableEq, Repr

/-- Distinct source-valued magnetic, vortex, and higher-form observables. -/
structure PhysicalInfraredSourceReadout where
  source : PhysicalInfraredSource
  derivation : PhysicalInfraredDerivation
  branch : PhysicalInfraredSourceBranch
  model :
    InfraredOrderSuppressionModel
      PhysicalInfraredDescription PhysicalInfraredSystem
        PhysicalInfraredSymmetry PhysicalInfraredOrderParameter
          PhysicalInfraredRegime
  temperatureValue : Real
  boltzmannConstantValue : Real
  spatialDimensionValue : Nat
  spacetimeDimensionValue : Nat
  symmetryFormDegreeValue : Nat
  symmetryContinuity : PhysicalInfraredSymmetryContinuity
  spinValue : Real
  exchangeXValue : Real
  exchangeYValue : Real
  exchangeZValue : Real
  exchangeSecondMomentValue : Real
  fieldMagnitudeValue : Real
  waveNumberValue : Real
  selectedOrderingChannel : PhysicalInfraredOrderingChannel
  uniformOrderingWaveNumberValue : Real
  staggeredOrderingWaveNumberValue : Real
  firstSublatticeSignValue : Real
  secondSublatticeSignValue : Real
  finiteSpinCountValue : Real
  finiteFieldMagnetizationValue : Real
  modeDenominatorValue : Real
  transverseSpinWeightValue : Real
  thermodynamicZeroFieldMagnetizationValue : Real
  unrelatedOrderValue : Real
  selectedFieldAxis : PhysicalInfraredFieldAxis
  systemAreaValue : Real
  shortDistanceCutoffValue : Real
  logarithmicScaleValue : Real
  bareExchangeStiffnessValue : Real
  screenedStiffnessValue : Real
  vortexEnergyValue : Real
  positionalEntropyValue : Real
  vortexFreeEnergyValue : Real
  bareCriticalTemperatureValue : Real
  screenedCriticalUpperBoundValue : Real
  positiveDefectChargeValue : Int
  negativeDefectChargeValue : Int
  totalDefectChargeValue : Int
  freeVortexDensityValue : Real
  topologicalOrderValue : Real
  coreChemicalPotentialValue : Real
  wilsonLoopSeparationValue : Real
  coulombPotentialValue : Real
  finiteWilsonExpectationValue : Real
  compactWilsonExpectationValue : Real
  exchangeSecondMomentConverges : Bool
  finitePeriodicBoxUsed : Bool
  thermodynamicLimitPrecedesZeroFieldLimit : Bool
  susceptibilityDivergesAtZeroField : Bool
  axialExceptionCalculationSupplied : Bool
  diluteDipoleApproximationUsed : Bool
  exactCriticalTemperatureClaimed : Bool
  superconductingVortexCaseClaimed : Bool
  isotropicHeisenbergVortexCaseClaimed : Bool
  infraredLimitWilsonExpectationVanishes : Bool
  compactLoopChargedUnderSymmetry : Bool
  compactWardSelectionSupplied : Bool

def PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerPositiveTemperatureIsotropicScope ∧
        readout.model = physicalMerminWagnerInfraredModel ∧
          0 < readout.temperatureValue ∧
            (readout.spatialDimensionValue = 1 ∨
              readout.spatialDimensionValue = 2) ∧
              0 < readout.spinValue ∧
                readout.exchangeXValue = readout.exchangeYValue ∧
                  readout.exchangeYValue = readout.exchangeZValue ∧
                    0 ≤ readout.exchangeSecondMomentValue ∧
                      readout.exchangeSecondMomentConverges = true ∧
                        readout.finitePeriodicBoxUsed = true

def PhysicalMerminWagnerUniformMagneticChannelAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerUniformMagneticChannel ∧
        readout.model = physicalMerminWagnerInfraredModel ∧
          readout.selectedOrderingChannel = .uniform ∧
            readout.uniformOrderingWaveNumberValue = 0 ∧
              readout.firstSublatticeSignValue = 1

def PhysicalMerminWagnerStaggeredMagneticChannelAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerStaggeredMagneticChannel ∧
        readout.model = antiferromagneticInfraredControlModel ∧
          readout.selectedOrderingChannel = .staggered ∧
            0 < readout.staggeredOrderingWaveNumberValue ∧
              readout.firstSublatticeSignValue = 1 ∧
                readout.secondSublatticeSignValue = -1

def PhysicalMerminWagnerFiniteBogoliubovModeAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerFiniteBogoliubovMode ∧
        readout.model = physicalMerminWagnerInfraredModel ∧
          0 < readout.finiteSpinCountValue ∧
            0 < readout.modeDenominatorValue ∧
              readout.modeDenominatorValue =
                  readout.spinValue * (readout.spinValue + 1) *
                      readout.exchangeSecondMomentValue *
                        readout.waveNumberValue ^ 2 +
                    |readout.fieldMagnitudeValue *
                      readout.finiteFieldMagnetizationValue| ∧
                (1 / 2 : Real) * readout.transverseSpinWeightValue *
                    readout.modeDenominatorValue ≥
                  readout.finiteSpinCountValue ^ 2 *
                    readout.boltzmannConstantValue * readout.temperatureValue *
                      readout.finiteFieldMagnetizationValue ^ 2

def PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerOrderedLimitAndOtherOrder ∧
        readout.model = physicalMerminWagnerInfraredModel ∧
          readout.thermodynamicLimitPrecedesZeroFieldLimit = true ∧
            readout.thermodynamicZeroFieldMagnetizationValue = 0 ∧
              readout.susceptibilityDivergesAtZeroField = true ∧
                0 < readout.unrelatedOrderValue

def PhysicalMerminWagnerAxialAnisotropicExceptionAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .merminWagner1966 ∧
    readout.derivation = .finiteVolumeBogoliubovAndOrderedThermodynamicLimit ∧
      readout.branch = .merminWagnerAxialAnisotropicException ∧
        readout.model = physicalMerminWagnerInfraredModel ∧
          readout.exchangeYValue = readout.exchangeZValue ∧
            readout.exchangeZValue ≠ readout.exchangeXValue ∧
              readout.selectedFieldAxis = .z ∧
                readout.axialExceptionCalculationSupplied = true

def PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .kosterlitzThouless1973 ∧
    readout.derivation = .logarithmicVortexEntropyNeutralPairsAndScreening ∧
      readout.branch = .kosterlitzThoulessBoundVortexFreeEnergy ∧
        readout.model = boundVortexPlanarInfraredControlModel ∧
          0 < readout.temperatureValue ∧
            readout.shortDistanceCutoffValue ^ 2 < readout.systemAreaValue ∧
              readout.logarithmicScaleValue =
                  Real.log
                    (readout.systemAreaValue /
                      readout.shortDistanceCutoffValue ^ 2) ∧
                readout.vortexEnergyValue =
                    Real.pi * readout.bareExchangeStiffnessValue *
                      readout.logarithmicScaleValue ∧
                  readout.positionalEntropyValue =
                      readout.boltzmannConstantValue *
                        readout.logarithmicScaleValue ∧
                    readout.vortexFreeEnergyValue =
                        readout.vortexEnergyValue -
                          readout.temperatureValue *
                            readout.positionalEntropyValue ∧
                      0 < readout.vortexFreeEnergyValue ∧
                        readout.temperatureValue <
                          readout.bareCriticalTemperatureValue

def PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .kosterlitzThouless1973 ∧
    readout.derivation = .logarithmicVortexEntropyNeutralPairsAndScreening ∧
      readout.branch = .kosterlitzThoulessFreeVortexFreeEnergy ∧
        readout.model = boundVortexPlanarInfraredControlModel ∧
          readout.vortexFreeEnergyValue =
              readout.vortexEnergyValue -
                readout.temperatureValue * readout.positionalEntropyValue ∧
            readout.vortexFreeEnergyValue < 0 ∧
              readout.bareCriticalTemperatureValue < readout.temperatureValue ∧
                0 < readout.freeVortexDensityValue

def PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .kosterlitzThouless1973 ∧
    readout.derivation = .logarithmicVortexEntropyNeutralPairsAndScreening ∧
      readout.branch = .kosterlitzThoulessNeutralTopologicalOrder ∧
        readout.model = boundVortexPlanarInfraredControlModel ∧
          readout.positiveDefectChargeValue = 1 ∧
            readout.negativeDefectChargeValue = -1 ∧
              readout.totalDefectChargeValue =
                  readout.positiveDefectChargeValue +
                    readout.negativeDefectChargeValue ∧
                readout.freeVortexDensityValue = 0 ∧
                  readout.thermodynamicZeroFieldMagnetizationValue = 0 ∧
                    0 < readout.topologicalOrderValue ∧
                      0 < readout.screenedStiffnessValue

def PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .kosterlitzThouless1973 ∧
    readout.derivation = .logarithmicVortexEntropyNeutralPairsAndScreening ∧
      readout.branch = .kosterlitzThoulessScreenedCriticalUpperBound ∧
        readout.model = boundVortexPlanarInfraredControlModel ∧
          0 < readout.screenedStiffnessValue ∧
            readout.screenedStiffnessValue <
                readout.bareExchangeStiffnessValue ∧
              readout.bareCriticalTemperatureValue =
                  Real.pi * readout.bareExchangeStiffnessValue /
                    readout.boltzmannConstantValue ∧
                readout.screenedCriticalUpperBoundValue =
                    Real.pi * readout.screenedStiffnessValue /
                      readout.boltzmannConstantValue ∧
                  readout.screenedCriticalUpperBoundValue <
                      readout.bareCriticalTemperatureValue ∧
                    readout.diluteDipoleApproximationUsed = true ∧
                      readout.exactCriticalTemperatureClaimed = false

def PhysicalKosterlitzThoulessSourceApplicabilityScopeAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .kosterlitzThouless1973 ∧
    readout.derivation = .logarithmicVortexEntropyNeutralPairsAndScreening ∧
      readout.branch = .kosterlitzThoulessSourceApplicabilityScope ∧
        readout.model = boundVortexPlanarInfraredControlModel ∧
          0 < readout.shortDistanceCutoffValue ∧
            0 < readout.coreChemicalPotentialValue ∧
              readout.superconductingVortexCaseClaimed = false ∧
                readout.isotropicHeisenbergVortexCaseClaimed = false ∧
                  readout.exactCriticalTemperatureClaimed = false

def PhysicalHigherFormContinuousDimensionThresholdAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation =
        .higherFormDimensionCoulombPotentialAndWardSelection ∧
      readout.branch = .higherFormContinuousDimensionThreshold ∧
        readout.model = higherFormWilsonLoopInfraredControlModel ∧
          readout.symmetryContinuity = .continuous ∧
            readout.symmetryFormDegreeValue ≤
                readout.spacetimeDimensionValue ∧
              readout.spacetimeDimensionValue -
                  readout.symmetryFormDegreeValue < 3

def PhysicalHigherFormDiscreteDimensionThresholdAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation =
        .higherFormDimensionCoulombPotentialAndWardSelection ∧
      readout.branch = .higherFormDiscreteDimensionThreshold ∧
        readout.model = higherFormWilsonLoopInfraredControlModel ∧
          readout.symmetryContinuity = .discrete ∧
            readout.symmetryFormDegreeValue ≤
                readout.spacetimeDimensionValue ∧
              readout.spacetimeDimensionValue -
                  readout.symmetryFormDegreeValue < 2

def PhysicalHigherFormCoulombWilsonExpectationAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation =
        .higherFormDimensionCoulombPotentialAndWardSelection ∧
      readout.branch = .higherFormCoulombWilsonExpectation ∧
        readout.model = higherFormWilsonLoopInfraredControlModel ∧
          1 < readout.wilsonLoopSeparationValue ∧
            readout.coulombPotentialValue =
                Real.log readout.wilsonLoopSeparationValue ∧
              0 < readout.coulombPotentialValue ∧
                readout.finiteWilsonExpectationValue =
                    Real.exp (-readout.coulombPotentialValue) ∧
                  0 < readout.finiteWilsonExpectationValue ∧
                    readout.infraredLimitWilsonExpectationVanishes = true ∧
                      0 < readout.unrelatedOrderValue

def PhysicalHigherFormCompactWardSelectionAt
    (readout : PhysicalInfraredSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation =
        .higherFormDimensionCoulombPotentialAndWardSelection ∧
      readout.branch = .higherFormCompactWardSelection ∧
        readout.model = higherFormWilsonLoopInfraredControlModel ∧
          readout.compactLoopChargedUnderSymmetry = true ∧
            readout.compactWardSelectionSupplied = true ∧
              readout.compactWilsonExpectationValue = 0

def physicalMerminWagnerScopeReadout : PhysicalInfraredSourceReadout where
  source := .merminWagner1966
  derivation := .finiteVolumeBogoliubovAndOrderedThermodynamicLimit
  branch := .merminWagnerPositiveTemperatureIsotropicScope
  model := physicalMerminWagnerInfraredModel
  temperatureValue := 1
  boltzmannConstantValue := 1
  spatialDimensionValue := 2
  spacetimeDimensionValue := 3
  symmetryFormDegreeValue := 1
  symmetryContinuity := .continuous
  spinValue := 1
  exchangeXValue := 1
  exchangeYValue := 1
  exchangeZValue := 1
  exchangeSecondMomentValue := 1
  fieldMagnitudeValue := 1 / 4
  waveNumberValue := 1
  selectedOrderingChannel := .uniform
  uniformOrderingWaveNumberValue := 0
  staggeredOrderingWaveNumberValue := 1
  firstSublatticeSignValue := 1
  secondSublatticeSignValue := -1
  finiteSpinCountValue := 2
  finiteFieldMagnetizationValue := 1 / 2
  modeDenominatorValue := 17 / 8
  transverseSpinWeightValue := 4
  thermodynamicZeroFieldMagnetizationValue := 0
  unrelatedOrderValue := 1
  selectedFieldAxis := .z
  systemAreaValue := Real.exp 2
  shortDistanceCutoffValue := 1
  logarithmicScaleValue := 2
  bareExchangeStiffnessValue := 1
  screenedStiffnessValue := 1 / 2
  vortexEnergyValue := 2 * Real.pi
  positionalEntropyValue := 2
  vortexFreeEnergyValue := 2 * Real.pi - 2
  bareCriticalTemperatureValue := Real.pi
  screenedCriticalUpperBoundValue := Real.pi / 2
  positiveDefectChargeValue := 1
  negativeDefectChargeValue := -1
  totalDefectChargeValue := 0
  freeVortexDensityValue := 0
  topologicalOrderValue := 1
  coreChemicalPotentialValue := 5
  wilsonLoopSeparationValue := Real.exp 2
  coulombPotentialValue := 2
  finiteWilsonExpectationValue := Real.exp (-2)
  compactWilsonExpectationValue := 0
  exchangeSecondMomentConverges := true
  finitePeriodicBoxUsed := true
  thermodynamicLimitPrecedesZeroFieldLimit := true
  susceptibilityDivergesAtZeroField := true
  axialExceptionCalculationSupplied := true
  diluteDipoleApproximationUsed := true
  exactCriticalTemperatureClaimed := false
  superconductingVortexCaseClaimed := false
  isotropicHeisenbergVortexCaseClaimed := false
  infraredLimitWilsonExpectationVanishes := true
  compactLoopChargedUnderSymmetry := true
  compactWardSelectionSupplied := true

def physicalMerminWagnerUniformReadout :=
  { physicalMerminWagnerScopeReadout with
    branch := .merminWagnerUniformMagneticChannel }

def physicalMerminWagnerStaggeredReadout :=
  { physicalMerminWagnerScopeReadout with
    branch := .merminWagnerStaggeredMagneticChannel
    model := antiferromagneticInfraredControlModel
    selectedOrderingChannel := .staggered }

def physicalMerminWagnerBogoliubovReadout :=
  { physicalMerminWagnerScopeReadout with
    branch := .merminWagnerFiniteBogoliubovMode }

def physicalMerminWagnerOrderedLimitReadout :=
  { physicalMerminWagnerScopeReadout with
    branch := .merminWagnerOrderedLimitAndOtherOrder }

def physicalMerminWagnerAxialExceptionReadout :=
  { physicalMerminWagnerScopeReadout with
    branch := .merminWagnerAxialAnisotropicException
    exchangeXValue := 2 }

def physicalKosterlitzThoulessBoundFreeEnergyReadout :=
  { physicalMerminWagnerScopeReadout with
    source := .kosterlitzThouless1973
    derivation := .logarithmicVortexEntropyNeutralPairsAndScreening
    branch := .kosterlitzThoulessBoundVortexFreeEnergy
    model := boundVortexPlanarInfraredControlModel }

def physicalKosterlitzThoulessFreeVortexReadout :=
  { physicalKosterlitzThoulessBoundFreeEnergyReadout with
    branch := .kosterlitzThoulessFreeVortexFreeEnergy
    temperatureValue := 4
    vortexFreeEnergyValue := 2 * Real.pi - 8
    freeVortexDensityValue := 1
    screenedStiffnessValue := 0
    topologicalOrderValue := 0 }

def physicalKosterlitzThoulessNeutralOrderReadout :=
  { physicalKosterlitzThoulessBoundFreeEnergyReadout with
    branch := .kosterlitzThoulessNeutralTopologicalOrder }

def physicalKosterlitzThoulessScreenedUpperBoundReadout :=
  { physicalKosterlitzThoulessBoundFreeEnergyReadout with
    branch := .kosterlitzThoulessScreenedCriticalUpperBound }

def physicalKosterlitzThoulessScopeReadout :=
  { physicalKosterlitzThoulessBoundFreeEnergyReadout with
    branch := .kosterlitzThoulessSourceApplicabilityScope }

def physicalHigherFormContinuousThresholdReadout :=
  { physicalMerminWagnerScopeReadout with
    source := .generalizedGlobalSymmetries2014
    derivation := .higherFormDimensionCoulombPotentialAndWardSelection
    branch := .higherFormContinuousDimensionThreshold
    model := higherFormWilsonLoopInfraredControlModel }

def physicalHigherFormDiscreteThresholdReadout :=
  { physicalHigherFormContinuousThresholdReadout with
    branch := .higherFormDiscreteDimensionThreshold
    spacetimeDimensionValue := 2
    symmetryContinuity := .discrete }

def physicalHigherFormCoulombExpectationReadout :=
  { physicalHigherFormContinuousThresholdReadout with
    branch := .higherFormCoulombWilsonExpectation }

def physicalHigherFormCompactWardReadout :=
  { physicalHigherFormContinuousThresholdReadout with
    branch := .higherFormCompactWardSelection }

def physicalMerminWagnerZeroTemperatureControl :=
  { physicalMerminWagnerScopeReadout with temperatureValue := 0 }

def physicalMerminWagnerGenericAnisotropyControl :=
  { physicalMerminWagnerScopeReadout with exchangeZValue := 2 }

def physicalMerminWagnerDivergentExchangeMomentControl :=
  { physicalMerminWagnerScopeReadout with
    exchangeSecondMomentConverges := false }

def physicalMerminWagnerUniformWaveNumberChangedControl :=
  { physicalMerminWagnerUniformReadout with uniformOrderingWaveNumberValue := 1 }

def physicalMerminWagnerStaggeredSignErasedControl :=
  { physicalMerminWagnerStaggeredReadout with secondSublatticeSignValue := 1 }

def physicalMerminWagnerFieldTermErasedControl :=
  { physicalMerminWagnerBogoliubovReadout with modeDenominatorValue := 2 }

def physicalMerminWagnerLimitsReversedControl :=
  { physicalMerminWagnerOrderedLimitReadout with
    thermodynamicLimitPrecedesZeroFieldLimit := false }

def physicalMerminWagnerOtherOrderErasedControl :=
  { physicalMerminWagnerOrderedLimitReadout with unrelatedOrderValue := 0 }

def physicalMerminWagnerAxialCalculationErasedControl :=
  { physicalMerminWagnerAxialExceptionReadout with
    axialExceptionCalculationSupplied := false }

def physicalKosterlitzThoulessPositionalEntropyErasedControl :=
  { physicalKosterlitzThoulessBoundFreeEnergyReadout with
    positionalEntropyValue := 0 }

def physicalKosterlitzThoulessHotFreeEnergySignChangedControl :=
  { physicalKosterlitzThoulessFreeVortexReadout with
    vortexFreeEnergyValue := 1 }

def physicalKosterlitzThoulessUnneutralVortexControl :=
  { physicalKosterlitzThoulessNeutralOrderReadout with
    negativeDefectChargeValue := 0 }

def physicalKosterlitzThoulessTopologicalOrderErasedControl :=
  { physicalKosterlitzThoulessNeutralOrderReadout with
    topologicalOrderValue := 0 }

def physicalKosterlitzThoulessScreeningErasedControl :=
  { physicalKosterlitzThoulessScreenedUpperBoundReadout with
    screenedStiffnessValue := 1 }

def physicalKosterlitzThoulessExactCriticalTemperatureClaimedControl :=
  { physicalKosterlitzThoulessScreenedUpperBoundReadout with
    exactCriticalTemperatureClaimed := true }

def physicalKosterlitzThoulessSuperconductorIncludedControl :=
  { physicalKosterlitzThoulessScopeReadout with
    superconductingVortexCaseClaimed := true }

def physicalKosterlitzThoulessHeisenbergVortexIncludedControl :=
  { physicalKosterlitzThoulessScopeReadout with
    isotropicHeisenbergVortexCaseClaimed := true }

def physicalHigherFormContinuousThresholdExceededControl :=
  { physicalHigherFormContinuousThresholdReadout with
    spacetimeDimensionValue := 4 }

def physicalHigherFormDiscreteThresholdExceededControl :=
  { physicalHigherFormDiscreteThresholdReadout with
    spacetimeDimensionValue := 3 }

def physicalHigherFormDegreeAboveDimensionControl :=
  { physicalHigherFormContinuousThresholdReadout with
    symmetryFormDegreeValue := 4 }

def physicalHigherFormExponentialExpectationErasedControl :=
  { physicalHigherFormCoulombExpectationReadout with
    finiteWilsonExpectationValue := 0 }

def physicalHigherFormUnrelatedOrderSuppressedControl :=
  { physicalHigherFormCoulombExpectationReadout with unrelatedOrderValue := 0 }

def physicalHigherFormCompactWardBridgeErasedControl :=
  { physicalHigherFormCompactWardReadout with
    compactWardSelectionSupplied := false }

def physicalInfraredPossibility :
    PossibilityStatusContext PhysicalInfraredScopeClaim PhysicalInfraredSource where
  consideredPossibleAt
    | .infraredSuppressionCanCoexistWithDivergentSusceptibility,
        .merminWagner1966 => True
    | _, _ => False

def physicalInfraredEstablishment :
    EstablishmentStatusContext PhysicalInfraredScopeClaim PhysicalInfraredSource where
  establishedAt
    | .isotropicPositiveTemperatureMagneticOrderIsSuppressed,
        .merminWagner1966 => True
    | .uniformAndStaggeredMagnetizationsAreDistinct,
        .merminWagner1966 => True
    | .boundVortexPhaseRetainsTopologicalOrder,
        .kosterlitzThouless1973 => True
    | .screenedVortexTransitionHasOnlyABareUpperEstimate,
        .kosterlitzThouless1973 => True
    | .continuousHigherFormDimensionThreshold,
        .generalizedGlobalSymmetries2014 => True
    | .discreteHigherFormDimensionThreshold,
        .generalizedGlobalSymmetries2014 => True
    | _, _ => False

theorem physical_mermin_wagner_scope_retains_positive_temperature_isotropy_and_exchange :
    PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
        physicalMerminWagnerScopeReadout ∧
      physicalMerminWagnerScopeReadout.spatialDimensionValue = 2 := by
  norm_num [PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt,
    physicalMerminWagnerScopeReadout]

theorem physical_mermin_wagner_uniform_and_staggered_channels_remain_distinct :
    PhysicalMerminWagnerUniformMagneticChannelAt
        physicalMerminWagnerUniformReadout ∧
      PhysicalMerminWagnerStaggeredMagneticChannelAt
          physicalMerminWagnerStaggeredReadout ∧
        physicalMerminWagnerUniformReadout.selectedOrderingChannel ≠
          physicalMerminWagnerStaggeredReadout.selectedOrderingChannel := by
  norm_num [PhysicalMerminWagnerUniformMagneticChannelAt,
    PhysicalMerminWagnerStaggeredMagneticChannelAt,
    physicalMerminWagnerUniformReadout, physicalMerminWagnerStaggeredReadout,
    physicalMerminWagnerScopeReadout]
  decide

theorem physical_mermin_wagner_finite_mode_retains_exchange_and_field_denominator :
    PhysicalMerminWagnerFiniteBogoliubovModeAt
        physicalMerminWagnerBogoliubovReadout ∧
      physicalMerminWagnerBogoliubovReadout.modeDenominatorValue = 17 / 8 := by
  have modeBound : (1 : Real) ≤ 2 * (17 / 8) := by norm_num
  norm_num [PhysicalMerminWagnerFiniteBogoliubovModeAt,
    physicalMerminWagnerBogoliubovReadout, physicalMerminWagnerScopeReadout]
  exact modeBound

theorem physical_mermin_wagner_zero_magnetization_permits_other_order_and_susceptibility :
    PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
        physicalMerminWagnerOrderedLimitReadout ∧
      physicalMerminWagnerOrderedLimitReadout.unrelatedOrderValue = 1 := by
  norm_num [PhysicalMerminWagnerOrderedLimitAndOtherOrderAt,
    physicalMerminWagnerOrderedLimitReadout, physicalMerminWagnerScopeReadout]

theorem physical_mermin_wagner_axial_exception_requires_its_own_field_and_calculation :
    PhysicalMerminWagnerAxialAnisotropicExceptionAt
        physicalMerminWagnerAxialExceptionReadout ∧
      physicalMerminWagnerAxialExceptionReadout.exchangeXValue ≠
        physicalMerminWagnerAxialExceptionReadout.exchangeYValue := by
  norm_num [PhysicalMerminWagnerAxialAnisotropicExceptionAt,
    physicalMerminWagnerAxialExceptionReadout, physicalMerminWagnerScopeReadout]

theorem physical_kosterlitz_thouless_vortex_free_energy_changes_sign_across_bare_bound :
    PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt
        physicalKosterlitzThoulessBoundFreeEnergyReadout ∧
      PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt
          physicalKosterlitzThoulessFreeVortexReadout := by
  have expLarge : (1 : Real) < Real.exp 2 := by
    exact Real.one_lt_exp_iff.2 (by norm_num)
  have piLower := Real.pi_gt_three
  have piUpper := Real.pi_lt_four
  norm_num [PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt,
    PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt,
    physicalKosterlitzThoulessBoundFreeEnergyReadout,
    physicalKosterlitzThoulessFreeVortexReadout,
    physicalMerminWagnerScopeReadout, Real.log_exp]
  exact ⟨⟨by ring, by nlinarith, by nlinarith⟩,
    by nlinarith, piUpper⟩

theorem physical_kosterlitz_thouless_neutral_bound_vortices_retain_nonmagnetic_order :
    PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
        physicalKosterlitzThoulessNeutralOrderReadout ∧
      physicalKosterlitzThoulessNeutralOrderReadout.thermodynamicZeroFieldMagnetizationValue = 0 ∧
        physicalKosterlitzThoulessNeutralOrderReadout.topologicalOrderValue = 1 := by
  norm_num [PhysicalKosterlitzThoulessNeutralTopologicalOrderAt,
    physicalKosterlitzThoulessNeutralOrderReadout,
    physicalKosterlitzThoulessBoundFreeEnergyReadout,
    physicalMerminWagnerScopeReadout]

theorem physical_kosterlitz_thouless_screening_lowers_a_qualified_bare_temperature_bound :
    PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
        physicalKosterlitzThoulessScreenedUpperBoundReadout ∧
      physicalKosterlitzThoulessScreenedUpperBoundReadout.screenedCriticalUpperBoundValue <
        physicalKosterlitzThoulessScreenedUpperBoundReadout.bareCriticalTemperatureValue := by
  have piPositive := Real.pi_pos
  norm_num [PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt,
    physicalKosterlitzThoulessScreenedUpperBoundReadout,
    physicalKosterlitzThoulessBoundFreeEnergyReadout,
    physicalMerminWagnerScopeReadout]
  constructor <;> nlinarith

theorem physical_higher_form_continuous_and_discrete_dimension_thresholds_differ :
    PhysicalHigherFormContinuousDimensionThresholdAt
        physicalHigherFormContinuousThresholdReadout ∧
      PhysicalHigherFormDiscreteDimensionThresholdAt
          physicalHigherFormDiscreteThresholdReadout ∧
        physicalHigherFormContinuousThresholdReadout.spacetimeDimensionValue ≠
          physicalHigherFormDiscreteThresholdReadout.spacetimeDimensionValue := by
  norm_num [PhysicalHigherFormContinuousDimensionThresholdAt,
    PhysicalHigherFormDiscreteDimensionThresholdAt,
    physicalHigherFormContinuousThresholdReadout,
    physicalHigherFormDiscreteThresholdReadout,
    physicalMerminWagnerScopeReadout]

theorem physical_higher_form_finite_wilson_expectation_is_positive_before_infrared_limit :
    PhysicalHigherFormCoulombWilsonExpectationAt
        physicalHigherFormCoulombExpectationReadout ∧
      0 < physicalHigherFormCoulombExpectationReadout.finiteWilsonExpectationValue := by
  have expLarge : (1 : Real) < Real.exp 2 := by
    exact Real.one_lt_exp_iff.2 (by norm_num)
  have expectationPositive : (0 : Real) < Real.exp (-2) := Real.exp_pos _
  norm_num [PhysicalHigherFormCoulombWilsonExpectationAt,
    physicalHigherFormCoulombExpectationReadout,
    physicalHigherFormContinuousThresholdReadout,
    physicalMerminWagnerScopeReadout, Real.log_exp]
  exact expectationPositive

theorem mermin_wagner_temperature_isotropy_channels_bogoliubov_limits_and_exception_are_independent :
    PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
        physicalMerminWagnerScopeReadout ∧
      ¬PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
          physicalMerminWagnerZeroTemperatureControl ∧
        ¬PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
            physicalMerminWagnerGenericAnisotropyControl ∧
          ¬PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
              physicalMerminWagnerDivergentExchangeMomentControl ∧
            PhysicalMerminWagnerUniformMagneticChannelAt
                physicalMerminWagnerUniformReadout ∧
              ¬PhysicalMerminWagnerUniformMagneticChannelAt
                  physicalMerminWagnerUniformWaveNumberChangedControl ∧
                PhysicalMerminWagnerStaggeredMagneticChannelAt
                    physicalMerminWagnerStaggeredReadout ∧
                  ¬PhysicalMerminWagnerStaggeredMagneticChannelAt
                      physicalMerminWagnerStaggeredSignErasedControl ∧
                    PhysicalMerminWagnerFiniteBogoliubovModeAt
                        physicalMerminWagnerBogoliubovReadout ∧
                      ¬PhysicalMerminWagnerFiniteBogoliubovModeAt
                          physicalMerminWagnerFieldTermErasedControl ∧
                        PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
                            physicalMerminWagnerOrderedLimitReadout ∧
                          ¬PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
                              physicalMerminWagnerLimitsReversedControl ∧
                            ¬PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
                                physicalMerminWagnerOtherOrderErasedControl ∧
                              PhysicalMerminWagnerAxialAnisotropicExceptionAt
                                  physicalMerminWagnerAxialExceptionReadout ∧
                                ¬PhysicalMerminWagnerAxialAnisotropicExceptionAt
                                    physicalMerminWagnerAxialCalculationErasedControl := by
  have modeBound : (1 : Real) ≤ 2 * (17 / 8) := by norm_num
  norm_num [PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt,
    PhysicalMerminWagnerUniformMagneticChannelAt,
    PhysicalMerminWagnerStaggeredMagneticChannelAt,
    PhysicalMerminWagnerFiniteBogoliubovModeAt,
    PhysicalMerminWagnerOrderedLimitAndOtherOrderAt,
    PhysicalMerminWagnerAxialAnisotropicExceptionAt,
    physicalMerminWagnerZeroTemperatureControl,
    physicalMerminWagnerGenericAnisotropyControl,
    physicalMerminWagnerDivergentExchangeMomentControl,
    physicalMerminWagnerUniformWaveNumberChangedControl,
    physicalMerminWagnerStaggeredSignErasedControl,
    physicalMerminWagnerFieldTermErasedControl,
    physicalMerminWagnerLimitsReversedControl,
    physicalMerminWagnerOtherOrderErasedControl,
    physicalMerminWagnerAxialCalculationErasedControl,
    physicalMerminWagnerUniformReadout,
    physicalMerminWagnerStaggeredReadout,
    physicalMerminWagnerBogoliubovReadout,
    physicalMerminWagnerOrderedLimitReadout,
    physicalMerminWagnerAxialExceptionReadout,
    physicalMerminWagnerScopeReadout]
  exact modeBound

theorem vortex_entropy_neutrality_surviving_order_screening_and_source_exclusions_are_independent :
    PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt
        physicalKosterlitzThoulessBoundFreeEnergyReadout ∧
      ¬PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt
          physicalKosterlitzThoulessPositionalEntropyErasedControl ∧
        PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt
            physicalKosterlitzThoulessFreeVortexReadout ∧
          ¬PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt
              physicalKosterlitzThoulessHotFreeEnergySignChangedControl ∧
            PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
                physicalKosterlitzThoulessNeutralOrderReadout ∧
              ¬PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
                  physicalKosterlitzThoulessUnneutralVortexControl ∧
                ¬PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
                    physicalKosterlitzThoulessTopologicalOrderErasedControl ∧
                  PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
                      physicalKosterlitzThoulessScreenedUpperBoundReadout ∧
                    ¬PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
                        physicalKosterlitzThoulessScreeningErasedControl ∧
                      ¬PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
                          physicalKosterlitzThoulessExactCriticalTemperatureClaimedControl ∧
                        PhysicalKosterlitzThoulessSourceApplicabilityScopeAt
                            physicalKosterlitzThoulessScopeReadout ∧
                          ¬PhysicalKosterlitzThoulessSourceApplicabilityScopeAt
                              physicalKosterlitzThoulessSuperconductorIncludedControl ∧
                            ¬PhysicalKosterlitzThoulessSourceApplicabilityScopeAt
                                physicalKosterlitzThoulessHeisenbergVortexIncludedControl := by
  refine ⟨physical_kosterlitz_thouless_vortex_free_energy_changes_sign_across_bare_bound.1,
    ?_,
    physical_kosterlitz_thouless_vortex_free_energy_changes_sign_across_bare_bound.2,
    ?_,
    physical_kosterlitz_thouless_neutral_bound_vortices_retain_nonmagnetic_order.1,
    ?_, ?_,
    physical_kosterlitz_thouless_screening_lowers_a_qualified_bare_temperature_bound.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro vortex
    rcases vortex with ⟨_, _, _, _, _, _, _, _, entropy, _⟩
    norm_num [physicalKosterlitzThoulessPositionalEntropyErasedControl,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at entropy
  · intro vortex
    rcases vortex with ⟨_, _, _, _, _, sign, _⟩
    norm_num [physicalKosterlitzThoulessHotFreeEnergySignChangedControl,
      physicalKosterlitzThoulessFreeVortexReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at sign
  · intro vortex
    rcases vortex with ⟨_, _, _, _, _, negative, _⟩
    norm_num [physicalKosterlitzThoulessUnneutralVortexControl,
      physicalKosterlitzThoulessNeutralOrderReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at negative
  · intro vortex
    rcases vortex with ⟨_, _, _, _, _, _, _, _, _, order, _⟩
    norm_num [physicalKosterlitzThoulessTopologicalOrderErasedControl,
      physicalKosterlitzThoulessNeutralOrderReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at order
  · intro screened
    rcases screened with ⟨_, _, _, _, _, stiffness, _⟩
    norm_num [physicalKosterlitzThoulessScreeningErasedControl,
      physicalKosterlitzThoulessScreenedUpperBoundReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at stiffness
  · intro screened
    rcases screened with ⟨_, _, _, _, _, _, _, _, _, _, exactCritical⟩
    norm_num [physicalKosterlitzThoulessExactCriticalTemperatureClaimedControl,
      physicalKosterlitzThoulessScreenedUpperBoundReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at exactCritical
  · norm_num [PhysicalKosterlitzThoulessSourceApplicabilityScopeAt,
      physicalKosterlitzThoulessScopeReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout]
  · intro scope
    rcases scope with ⟨_, _, _, _, _, _, superconductor, _⟩
    norm_num [physicalKosterlitzThoulessSuperconductorIncludedControl,
      physicalKosterlitzThoulessScopeReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at superconductor
  · intro scope
    rcases scope with ⟨_, _, _, _, _, _, _, heisenberg, _⟩
    norm_num [physicalKosterlitzThoulessHeisenbergVortexIncludedControl,
      physicalKosterlitzThoulessScopeReadout,
      physicalKosterlitzThoulessBoundFreeEnergyReadout,
      physicalMerminWagnerScopeReadout] at heisenberg

theorem higher_form_thresholds_degree_domain_wilson_exponential_other_order_and_ward_bridge_are_independent :
    PhysicalHigherFormContinuousDimensionThresholdAt
        physicalHigherFormContinuousThresholdReadout ∧
      ¬PhysicalHigherFormContinuousDimensionThresholdAt
          physicalHigherFormContinuousThresholdExceededControl ∧
        ¬PhysicalHigherFormContinuousDimensionThresholdAt
            physicalHigherFormDegreeAboveDimensionControl ∧
          PhysicalHigherFormDiscreteDimensionThresholdAt
              physicalHigherFormDiscreteThresholdReadout ∧
            ¬PhysicalHigherFormDiscreteDimensionThresholdAt
                physicalHigherFormDiscreteThresholdExceededControl ∧
              PhysicalHigherFormCoulombWilsonExpectationAt
                  physicalHigherFormCoulombExpectationReadout ∧
                ¬PhysicalHigherFormCoulombWilsonExpectationAt
                    physicalHigherFormExponentialExpectationErasedControl ∧
                  ¬PhysicalHigherFormCoulombWilsonExpectationAt
                      physicalHigherFormUnrelatedOrderSuppressedControl ∧
                    PhysicalHigherFormCompactWardSelectionAt
                        physicalHigherFormCompactWardReadout ∧
                      ¬PhysicalHigherFormCompactWardSelectionAt
                          physicalHigherFormCompactWardBridgeErasedControl := by
  have expectationPositive : (0 : Real) < Real.exp (-2) := Real.exp_pos _
  refine ⟨physical_higher_form_continuous_and_discrete_dimension_thresholds_differ.1,
    ?_, ?_,
    physical_higher_form_continuous_and_discrete_dimension_thresholds_differ.2.1,
    ?_,
    physical_higher_form_finite_wilson_expectation_is_positive_before_infrared_limit.1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalHigherFormContinuousDimensionThresholdAt,
      physicalHigherFormContinuousThresholdExceededControl,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout]
  · norm_num [PhysicalHigherFormContinuousDimensionThresholdAt,
      physicalHigherFormDegreeAboveDimensionControl,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout]
  · norm_num [PhysicalHigherFormDiscreteDimensionThresholdAt,
      physicalHigherFormDiscreteThresholdExceededControl,
      physicalHigherFormDiscreteThresholdReadout,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout]
  · intro expectation
    rcases expectation with ⟨_, _, _, _, _, _, _, exponential, _⟩
    norm_num [physicalHigherFormExponentialExpectationErasedControl,
      physicalHigherFormCoulombExpectationReadout,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout] at exponential
    nlinarith
  · intro expectation
    rcases expectation with ⟨_, _, _, _, _, _, _, _, _, _, otherOrder⟩
    norm_num [physicalHigherFormUnrelatedOrderSuppressedControl,
      physicalHigherFormCoulombExpectationReadout,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout] at otherOrder
  · norm_num [PhysicalHigherFormCompactWardSelectionAt,
      physicalHigherFormCompactWardReadout,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout]
  · norm_num [PhysicalHigherFormCompactWardSelectionAt,
      physicalHigherFormCompactWardBridgeErasedControl,
      physicalHigherFormCompactWardReadout,
      physicalHigherFormContinuousThresholdReadout,
      physicalMerminWagnerScopeReadout]

theorem infrared_source_overclaims_remain_epistemically_unestablished :
    ¬physicalInfraredEstablishment.establishedAt
        .absenceOfMagneticOrderExcludesEveryPhaseTransition
          .merminWagner1966 ∧
      ¬physicalInfraredEstablishment.establishedAt
          .arbitraryAnisotropicMagnetAutomaticallyObeysIsotropicTheorem
            .merminWagner1966 ∧
        ¬physicalInfraredEstablishment.establishedAt
            .boundedVortexEnergyProtectsChargedSuperconductor
              .kosterlitzThouless1973 ∧
          ¬physicalInfraredEstablishment.establishedAt
              .isotropicHeisenbergMagnetHasTheSameVortexTransition
                .kosterlitzThouless1973 ∧
            ¬physicalInfraredEstablishment.establishedAt
                .bareVortexTemperatureIsAnExactCriticalTemperature
                  .kosterlitzThouless1973 ∧
              ¬physicalInfraredEstablishment.establishedAt
                  .finiteWilsonLoopExpectationIsExactlyZero
                    .generalizedGlobalSymmetries2014 ∧
                ¬physicalInfraredEstablishment.establishedAt
                    .divergentPotentialSuppressesAnUnrelatedOrderParameter
                      .generalizedGlobalSymmetries2014 ∧
                  ¬physicalInfraredEstablishment.establishedAt
                      .naturalSubtractionAllowsFormDegreeAboveDimension
                        .generalizedGlobalSymmetries2014 ∧
                    ¬physicalInfraredEstablishment.establishedAt
                        .compactWardSelectionFollowsFromPotentialDivergenceAlone
                          .generalizedGlobalSymmetries2014 ∧
                      physicalInfraredPossibility.TentativeAt
                        physicalInfraredEstablishment
                          .infraredSuppressionCanCoexistWithDivergentSusceptibility
                            .merminWagner1966 := by
  simp [physicalInfraredPossibility, physicalInfraredEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    infrared_sources_distinguish_magnetic_bogoliubov_vortex_topology_higher_forms_and_scope :
    PhysicalMerminWagnerPositiveTemperatureIsotropicScopeAt
        physicalMerminWagnerScopeReadout ∧
      PhysicalMerminWagnerUniformMagneticChannelAt
          physicalMerminWagnerUniformReadout ∧
        PhysicalMerminWagnerStaggeredMagneticChannelAt
            physicalMerminWagnerStaggeredReadout ∧
          PhysicalMerminWagnerFiniteBogoliubovModeAt
              physicalMerminWagnerBogoliubovReadout ∧
            PhysicalMerminWagnerOrderedLimitAndOtherOrderAt
                physicalMerminWagnerOrderedLimitReadout ∧
              PhysicalMerminWagnerAxialAnisotropicExceptionAt
                  physicalMerminWagnerAxialExceptionReadout ∧
                PhysicalKosterlitzThoulessBoundVortexFreeEnergyAt
                    physicalKosterlitzThoulessBoundFreeEnergyReadout ∧
                  PhysicalKosterlitzThoulessFreeVortexFreeEnergyAt
                      physicalKosterlitzThoulessFreeVortexReadout ∧
                    PhysicalKosterlitzThoulessNeutralTopologicalOrderAt
                        physicalKosterlitzThoulessNeutralOrderReadout ∧
                      PhysicalKosterlitzThoulessScreenedCriticalUpperBoundAt
                          physicalKosterlitzThoulessScreenedUpperBoundReadout ∧
                        PhysicalHigherFormContinuousDimensionThresholdAt
                            physicalHigherFormContinuousThresholdReadout ∧
                          PhysicalHigherFormDiscreteDimensionThresholdAt
                              physicalHigherFormDiscreteThresholdReadout ∧
                            PhysicalHigherFormCoulombWilsonExpectationAt
                                physicalHigherFormCoulombExpectationReadout ∧
                              PhysicalHigherFormCompactWardSelectionAt
                                  physicalHigherFormCompactWardReadout ∧
                                physicalMerminWagnerScopeReadout.source ≠
                                    physicalKosterlitzThoulessBoundFreeEnergyReadout.source ∧
                                  physicalKosterlitzThoulessBoundFreeEnergyReadout.source ≠
                                      physicalHigherFormContinuousThresholdReadout.source ∧
                                    ¬physicalInfraredEstablishment.establishedAt
                                        .absenceOfMagneticOrderExcludesEveryPhaseTransition
                                          .merminWagner1966 := by
  refine ⟨physical_mermin_wagner_scope_retains_positive_temperature_isotropy_and_exchange.1,
    physical_mermin_wagner_uniform_and_staggered_channels_remain_distinct.1,
    physical_mermin_wagner_uniform_and_staggered_channels_remain_distinct.2.1,
    physical_mermin_wagner_finite_mode_retains_exchange_and_field_denominator.1,
    physical_mermin_wagner_zero_magnetization_permits_other_order_and_susceptibility.1,
    physical_mermin_wagner_axial_exception_requires_its_own_field_and_calculation.1,
    physical_kosterlitz_thouless_vortex_free_energy_changes_sign_across_bare_bound.1,
    physical_kosterlitz_thouless_vortex_free_energy_changes_sign_across_bare_bound.2,
    physical_kosterlitz_thouless_neutral_bound_vortices_retain_nonmagnetic_order.1,
    physical_kosterlitz_thouless_screening_lowers_a_qualified_bare_temperature_bound.1,
    physical_higher_form_continuous_and_discrete_dimension_thresholds_differ.1,
    physical_higher_form_continuous_and_discrete_dimension_thresholds_differ.2.1,
    physical_higher_form_finite_wilson_expectation_is_positive_before_infrared_limit.1,
    higher_form_thresholds_degree_domain_wilson_exponential_other_order_and_ward_bridge_are_independent.2.2.2.2.2.2.2.2.1,
    ?_, ?_, infrared_source_overclaims_remain_epistemically_unestablished.1⟩
  · decide
  · decide

end

end Countermodels

end InfraredOrderSuppressionContext

end PhysicsLogic.Framework
