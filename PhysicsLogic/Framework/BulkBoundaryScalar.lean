import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bulk-Boundary Scalar Mass-Dimension Semantics

Gubser-Klebanov-Polyakov 1998 and Witten 1998 independently use the same
narrow scalar-spectrum inference. A selected scalar bulk field is paired with
a boundary operator, a paper-local wave calculation fixes the scalar
mass-dimension equation, and a separate physical-branch condition selects the
boundary scaling dimension.

The established proposition is output-led: it stores exact semantic
selection and the directly inhabited scalar/operator mass-dimension result.
The complete implication-valued wave route remains reconstructible from
those outputs. Here `PhysicalBranch` means the larger-root branch selected by
these two papers for their regular bulk solutions; it is not a claim that
every later AdS scalar quantization must use that branch.

The proof-free model retains the selected field and operator, the boundary
dimension, both numerical maps, and both route-used physical relation
families. The context owns the selected field/operator pair, so exact model
selection preserves the paper-local meanings of scalar status,
field/operator pairing, bulk mass, and operator dimension.

This module does not define anti-de Sitter geometry, conformal field theory,
Kaluza-Klein reduction, string levels, boundary sources, wave equations, or
functional differentiation. Those meanings and calculations remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uField uOperator uTheory uWorld uDerivation

/--
Proof-free data for one selected scalar-spectrum calculation. No field carries
a proof of scalar status, pairing, a wave equation, a branch choice, theory
use, physical representation, or the desired mass-dimension conclusion.
-/
structure BulkBoundaryScalarModel
    (BulkField : Type uField) (Operator : Type uOperator) where
  field : BulkField
  operator : Operator
  boundaryDimension : Real
  dimensionlessMassSquared : BulkField → Real
  operatorDimension : Operator → Real
  scalarBulkField : BulkField → Prop
  fieldPairedWithOperator : BulkField → Operator → Prop

/--
Proof-free constraint selecting one exact bulk-boundary scalar model. It
stores no scalar status, pairing, wave bridge, route, or endpoint proof.
-/
structure BulkBoundaryScalarConstraint
    (BulkField : Type uField) (Operator : Type uOperator) where
  model : BulkBoundaryScalarModel BulkField Operator

/--
The selected constraint together with one typed paper-local scalar
derivation. The source relation stores no proof and prevents massless-flux
and massive-asymptotic routes from becoming anonymous.
-/
structure BulkBoundaryScalarDerivationConstraint
    (BulkField : Type uField)
    (Operator : Type uOperator)
    (Derivation : Type uDerivation) where
  scalarConstraint : BulkBoundaryScalarConstraint BulkField Operator
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated mass-dimension dictionary explained by one complete scalar
route. Its fields retain selected physical and numerical data, not proofs.
-/
structure BulkBoundaryScalarDictionaryPhenomenon
    (BulkField : Type uField) (Operator : Type uOperator) where
  field : BulkField
  operator : Operator
  boundaryDimension : Real
  dimensionlessMassSquared : Real
  operatorDimension : Real

/-- The containing theory is distinct from the selected scalar model. -/
structure BulkBoundaryScalarTheory
    (Theory : Type uTheory)
    (BulkField : Type uField) (Operator : Type uOperator) where
  theory : Theory
  model : BulkBoundaryScalarModel BulkField Operator

/-- The represented physical sector is distinct from model and theory. -/
structure BulkBoundaryScalarWorld
    (World : Type uWorld)
    (BulkField : Type uField) (Operator : Type uOperator) where
  world : World
  model : BulkBoundaryScalarModel BulkField Operator

/-- Exactly the claims established by the repeated scalar-spectrum route. -/
inductive BulkBoundaryScalarClaim where
  | selectedBulkBoundaryScalarSemantics
  | scalarBulkField
  | fieldPairedWithOperator
  | massDimensionEquation
  | physicalBranch
  | scalarWaveCalculationBridge
  | routeApplicable
  | massDimensionRelation
  | establishedBulkBoundaryScalar
deriving DecidableEq, Repr

/-- Paper-local grounding of the selected technical model. -/
structure BulkBoundaryScalarInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  theoryUsesBulkBoundaryScalarModel :
    Theory → BulkBoundaryScalarModel BulkField Operator → Prop
  bulkBoundaryScalarModelRepresentsWorld :
    BulkBoundaryScalarModel BulkField Operator → World → Prop
  theoryClaim :
    Theory → BulkBoundaryScalarModel BulkField Operator →
      BulkBoundaryScalarClaim → Prop
  physicalClaim :
    World → BulkBoundaryScalarModel BulkField Operator →
      BulkBoundaryScalarClaim → Prop

/-- Mass equation plus the larger-root branch selected in the source papers. -/
def ScalarMassDimensionRelation
    (boundaryDimension massSquared operatorDimension : Real) : Prop :=
  operatorDimension * (operatorDimension - boundaryDimension) =
      massSquared ∧
    boundaryDimension / 2 ≤ operatorDimension

theorem scalar_mass_dimension_relation_is_unique_on_physical_branch
    {boundaryDimension massSquared left right : Real}
    (leftRelation :
      ScalarMassDimensionRelation boundaryDimension massSquared left)
    (rightRelation :
      ScalarMassDimensionRelation boundaryDimension massSquared right) :
    left = right := by
  rcases leftRelation with ⟨leftEquation, leftBranch⟩
  rcases rightRelation with ⟨rightEquation, rightBranch⟩
  by_contra unequal
  have factor :
      (left - right) * (left + right - boundaryDimension) = 0 := by
    nlinarith
  have sumZero : left + right - boundaryDimension = 0 :=
    (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr unequal)
  have leftAtMidpoint : left = boundaryDimension / 2 := by
    linarith
  have rightAtMidpoint : right = boundaryDimension / 2 := by
    linarith
  exact unequal (leftAtMidpoint.trans rightAtMidpoint.symm)

/-- Paper-local relational vocabulary for the repeated scalar route. -/
structure BulkBoundaryScalarContext
    (BulkField : Type uField) (Operator : Type uOperator) where
  selectedField : BulkField
  selectedOperator : Operator
  boundaryDimension : Real
  dimensionlessMassSquared : BulkField → Real
  operatorDimension : Operator → Real
  scalarBulkField : BulkField → Prop
  fieldPairedWithOperator : BulkField → Operator → Prop

namespace BulkBoundaryScalarModel

variable
  {BulkField : Type uField}
  {Operator : Type uOperator}
  (model : BulkBoundaryScalarModel BulkField Operator)

def ScalarPairSetup : Prop :=
  model.scalarBulkField model.field ∧
    model.fieldPairedWithOperator model.field model.operator

def MassDimensionEquation : Prop :=
  model.operatorDimension model.operator *
      (model.operatorDimension model.operator - model.boundaryDimension) =
    model.dimensionlessMassSquared model.field

/-- Larger-root branch used for the selected regular bulk solution. -/
def PhysicalBranch : Prop :=
  model.boundaryDimension / 2 ≤ model.operatorDimension model.operator

/-- The exact output expected from the paper-local scalar wave calculation. -/
def ScalarWaveCalculationBridge : Prop :=
  model.scalarBulkField model.field →
    model.fieldPairedWithOperator model.field model.operator →
      model.MassDimensionEquation ∧ model.PhysicalBranch

def TechnicalRouteApplicable : Prop :=
  model.ScalarPairSetup ∧ model.ScalarWaveCalculationBridge

/--
The complete inhabited scalar-spectrum route at one selected bulk field and
boundary operator. Unlike the implication-valued wave bridge, scalar status,
pairing, the mass-dimension equation, and the physical branch all hold
directly on one model.
-/
def NonvacuousBulkBoundaryScalarAt : Prop :=
  model.scalarBulkField model.field ∧
    model.fieldPairedWithOperator model.field model.operator ∧
      model.MassDimensionEquation ∧ model.PhysicalBranch

/-- The proof-free exact model constraint selected by one scalar model. -/
def selectedBulkBoundaryScalarConstraint :
    BulkBoundaryScalarConstraint BulkField Operator where
  model := model

/-- The selected scalar constraint together with one typed paper source. -/
def selectedBulkBoundaryScalarDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BulkBoundaryScalarDerivationConstraint BulkField Operator Derivation where
  scalarConstraint := model.selectedBulkBoundaryScalarConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated scalar dictionary selected by one model. -/
def selectedBulkBoundaryScalarDictionaryPhenomenon :
    BulkBoundaryScalarDictionaryPhenomenon BulkField Operator where
  field := model.field
  operator := model.operator
  boundaryDimension := model.boundaryDimension
  dimensionlessMassSquared := model.dimensionlessMassSquared model.field
  operatorDimension := model.operatorDimension model.operator

end BulkBoundaryScalarModel

namespace BulkBoundaryScalarContext

variable
  {BulkField : Type uField}
  {Operator : Type uOperator}
  (context : BulkBoundaryScalarContext BulkField Operator)

/-- The complete context-induced proof-free model at two selected objects. -/
def modelAt
    (field : BulkField) (operator : Operator) :
    BulkBoundaryScalarModel BulkField Operator :=
  {
    field := field
    operator := operator
    boundaryDimension := context.boundaryDimension
    dimensionlessMassSquared := context.dimensionlessMassSquared
    operatorDimension := context.operatorDimension
    scalarBulkField := context.scalarBulkField
    fieldPairedWithOperator := context.fieldPairedWithOperator
  }

/-- The unique scalar field/operator model selected by one paper route. -/
def selectedModel : BulkBoundaryScalarModel BulkField Operator :=
  context.modelAt context.selectedField context.selectedOperator

/--
The selected model is exactly the context-induced model at its two declared
objects. Equality retains the boundary dimension and all four route-used
function or relation families.
-/
def SelectedBulkBoundaryScalarSemanticsAt
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  model = context.selectedModel

/-- Exact selected semantics together with an inhabited scalar/operator pair. -/
def SelectedBulkBoundaryScalarSetupAt
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  context.SelectedBulkBoundaryScalarSemanticsAt model ∧
    model.ScalarPairSetup

def MassDimensionEquationAt
    (_context : BulkBoundaryScalarContext BulkField Operator)
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  model.MassDimensionEquation

def PhysicalBranchAt
    (_context : BulkBoundaryScalarContext BulkField Operator)
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  model.PhysicalBranch

def ScalarWaveCalculationBridgeAt
    (_context : BulkBoundaryScalarContext BulkField Operator)
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  model.ScalarWaveCalculationBridge

def ScalarSpectrumRouteApplicableAt
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  context.SelectedBulkBoundaryScalarSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-- Direct selected scalar/operator output; the wave route is reconstructible. -/
def EstablishedBulkBoundaryScalarAt
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  context.SelectedBulkBoundaryScalarSemanticsAt model ∧
    model.NonvacuousBulkBoundaryScalarAt

/-!
Ordinary structural semantics for one complete scalar-spectrum route. The
constraint is proof-free and satisfaction requires the raw selected pair and
wave bridge; the phenomenon retains the selected mass-dimension data.
-/
def toStructuralExplanationContext
    (model : BulkBoundaryScalarModel BulkField Operator) :
    StructuralExplanationContext
      (BulkBoundaryScalarModel BulkField Operator)
      (BulkBoundaryScalarConstraint BulkField Operator)
      (BulkBoundaryScalarDictionaryPhenomenon BulkField Operator)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedBulkBoundaryScalarConstraint ∧
        scope = () ∧
          context.ScalarSpectrumRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedBulkBoundaryScalarDictionaryPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousBulkBoundaryScalarAt

/-- Ordinary structural explanation of one selected scalar dictionary. -/
def DirectStructuralBulkBoundaryScalarExplanationAt
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedBulkBoundaryScalarDictionaryPhenomenon ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
scalar derivation while retaining the same ordinary route and phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : BulkBoundaryScalarModel BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BulkBoundaryScalarModel BulkField Operator)
      (BulkBoundaryScalarDerivationConstraint
        BulkField Operator Derivation)
      (BulkBoundaryScalarDictionaryPhenomenon BulkField Operator)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedBulkBoundaryScalarDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedBulkBoundaryScalarConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected scalar dictionary. -/
def DirectSourceStructuralBulkBoundaryScalarExplanationAt
    (model : BulkBoundaryScalarModel BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedBulkBoundaryScalarDictionaryPhenomenon ()

def BulkBoundaryScalarClaimHoldsAt
    (model : BulkBoundaryScalarModel BulkField Operator) :
    BulkBoundaryScalarClaim → Prop
  | .selectedBulkBoundaryScalarSemantics =>
      context.SelectedBulkBoundaryScalarSemanticsAt model
  | .scalarBulkField => model.scalarBulkField model.field
  | .fieldPairedWithOperator =>
      model.fieldPairedWithOperator model.field model.operator
  | .massDimensionEquation => model.MassDimensionEquation
  | .physicalBranch => model.PhysicalBranch
  | .scalarWaveCalculationBridge => model.ScalarWaveCalculationBridge
  | .routeApplicable => context.ScalarSpectrumRouteApplicableAt model
  | .massDimensionRelation =>
      ScalarMassDimensionRelation
        model.boundaryDimension
        (model.dimensionlessMassSquared model.field)
        (model.operatorDimension model.operator)
  | .establishedBulkBoundaryScalar =>
      context.EstablishedBulkBoundaryScalarAt model

def bulkBoundaryScalarTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : BulkBoundaryScalarModel BulkField Operator) :
    BulkBoundaryScalarTheory Theory BulkField Operator :=
  ⟨theory, model⟩

def bulkBoundaryScalarWorldAt
    {World : Type uWorld}
    (world : World)
    (model : BulkBoundaryScalarModel BulkField Operator) :
    BulkBoundaryScalarWorld World BulkField Operator :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BulkBoundaryScalarInterpretation
        Theory World BulkField Operator) :
    TheoryModelContext
      (BulkBoundaryScalarWorld World BulkField Operator)
      (BulkBoundaryScalarTheory Theory BulkField Operator)
      (BulkBoundaryScalarModel BulkField Operator)
      BulkBoundaryScalarClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedBulkBoundaryScalarSetupAt model ∧
        interpretation.theoryUsesBulkBoundaryScalarModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedBulkBoundaryScalarSetupAt model ∧
        interpretation.bulkBoundaryScalarModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedBulkBoundaryScalarSemanticsAt model ∧
      context.BulkBoundaryScalarClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBulkBoundaryScalarModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.bulkBoundaryScalarModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator)
    (theory : Theory)
    (world : World)
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (bulkBoundaryScalarTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (bulkBoundaryScalarWorldAt world model) ()

def TheoryModelGroundedBulkBoundaryScalarAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator)
    (theory : Theory)
    (world : World)
    (model : BulkBoundaryScalarModel BulkField Operator) : Prop :=
  context.EstablishedBulkBoundaryScalarAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem scalar_pair_and_wave_bridge_make_route_applicable
    {model : BulkBoundaryScalarModel BulkField Operator}
    (selectedSetup : context.SelectedBulkBoundaryScalarSetupAt model)
    (calculation : context.ScalarWaveCalculationBridgeAt model) :
    context.ScalarSpectrumRouteApplicableAt model :=
  ⟨selectedSetup.1, selectedSetup.2, calculation⟩

theorem applicable_scalar_route_establishes_mass_dimension_dictionary
    {model : BulkBoundaryScalarModel BulkField Operator}
    (applicable : context.ScalarSpectrumRouteApplicableAt model) :
    context.EstablishedBulkBoundaryScalarAt model := by
  have outputs := applicable.2.2 applicable.2.1.1 applicable.2.1.2
  exact
    ⟨applicable.1,
      applicable.2.1.1, applicable.2.1.2, outputs.1, outputs.2⟩

/-!
The complete raw scalar route structurally explains the selected
mass-dimension dictionary without consuming an established endpoint. The
proof executes the implication-valued wave bridge on the actual scalar pair.
-/
theorem
    applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
    {model : BulkBoundaryScalarModel BulkField Operator}
    (applicable : context.ScalarSpectrumRouteApplicableAt model) :
    context.DirectStructuralBulkBoundaryScalarExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedBulkBoundaryScalarConstraint
      model.selectedBulkBoundaryScalarDictionaryPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, pairSetup, waveBridge⟩
    have outputs := waveBridge pairSetup.1 pairSetup.2
    exact
      ⟨rfl, rfl, rfl,
        ⟨pairSetup.1, pairSetup.2, outputs.1, outputs.2⟩⟩

/-!
A realized typed paper-local scalar derivation and complete raw route
source-sensitively explain the selected dictionary without consuming an
endpoint or ordinary explanation wrapper.
-/
theorem
    source_derivation_and_applicable_scalar_route_realize_source_structural_bulk_boundary_scalar_explanation
    (model : BulkBoundaryScalarModel BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ScalarSpectrumRouteApplicableAt model) :
    context.DirectSourceStructuralBulkBoundaryScalarExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedBulkBoundaryScalarDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedBulkBoundaryScalarDictionaryPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, pairSetup, waveBridge⟩
    have outputs := waveBridge pairSetup.1 pairSetup.2
    exact
      ⟨rfl, rfl, rfl,
        ⟨pairSetup.1, pairSetup.2, outputs.1, outputs.2⟩⟩

/-- Source-sensitive scalar explanation exposes its typed paper derivation. -/
theorem
    source_structural_bulk_boundary_scalar_explanation_exposes_derivation
    (model : BulkBoundaryScalarModel BulkField Operator)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBulkBoundaryScalarExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary scalar explanation. -/
theorem
    source_structural_bulk_boundary_scalar_explanation_entails_ordinary_explanation
    (model : BulkBoundaryScalarModel BulkField Operator)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBulkBoundaryScalarExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBulkBoundaryScalarExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural scalar explanation exposes the direct selected dictionary. -/
theorem
    structural_bulk_boundary_scalar_explanation_exposes_nonvacuous_dictionary
    {model : BulkBoundaryScalarModel BulkField Operator}
    (explanation :
      context.DirectStructuralBulkBoundaryScalarExplanationAt model) :
    model.NonvacuousBulkBoundaryScalarAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedBulkBoundaryScalarDictionaryPhenomenon ()
        explanation
  exact obtains.2.2.2

/-- Structural scalar explanation retains enough route data to establish it. -/
theorem
    structural_bulk_boundary_scalar_explanation_entails_established_dictionary
    {model : BulkBoundaryScalarModel BulkField Operator}
    (explanation :
      context.DirectStructuralBulkBoundaryScalarExplanationAt model) :
    context.EstablishedBulkBoundaryScalarAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_scalar_route_establishes_mass_dimension_dictionary
      satisfies.2.2.2

theorem established_scalar_iff_selected_and_nonvacuous
    {model : BulkBoundaryScalarModel BulkField Operator} :
    context.EstablishedBulkBoundaryScalarAt model ↔
      context.SelectedBulkBoundaryScalarSemanticsAt model ∧
        model.NonvacuousBulkBoundaryScalarAt :=
  Iff.rfl

/--
An established scalar dictionary exposes one actual selected scalar/operator
pair whose setup, mass equation, and physical branch all hold directly.
-/
theorem established_scalar_exhibits_nonvacuous_bulk_boundary_scalar
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    model.NonvacuousBulkBoundaryScalarAt :=
  established.2

theorem established_scalar_exposes_pairing_and_mass_dimension_relation
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    model.scalarBulkField model.field ∧
      model.fieldPairedWithOperator model.field model.operator ∧
      ScalarMassDimensionRelation
        model.boundaryDimension
        (model.dimensionlessMassSquared model.field)
        (model.operatorDimension model.operator) :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2⟩

theorem established_scalar_exposes_complete_setup
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    model.ScalarPairSetup :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_scalar_exposes_wave_calculation_bridge
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    context.ScalarWaveCalculationBridgeAt model :=
  fun _scalar _pairing =>
    ⟨established.2.2.2.1, established.2.2.2.2⟩

theorem established_scalar_exposes_complete_route
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    context.ScalarSpectrumRouteApplicableAt model :=
  ⟨established.1,
    context.established_scalar_exposes_complete_setup established,
    context.established_scalar_exposes_wave_calculation_bridge established⟩

theorem established_scalar_exposes_selected_semantics
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    context.SelectedBulkBoundaryScalarSemanticsAt model :=
  established.1

theorem established_scalar_and_grounding_establish_theory_model_grounded_scalar
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedBulkBoundaryScalarAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_scalar_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (grounded :
      context.TheoryModelGroundedBulkBoundaryScalarAt
        interpretation theory world model) :
    context.ScalarSpectrumRouteApplicableAt model :=
  context.established_scalar_exposes_complete_route grounded.1

theorem grounded_scalar_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (grounded :
      context.TheoryModelGroundedBulkBoundaryScalarAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_scalar_exposes_mass_dimension_relation
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (grounded :
      context.TheoryModelGroundedBulkBoundaryScalarAt
        interpretation theory world model) :
    ScalarMassDimensionRelation
      model.boundaryDimension
      (model.dimensionlessMassSquared model.field)
      (model.operatorDimension model.operator) :=
  (context.established_scalar_exposes_pairing_and_mass_dimension_relation
    grounded.1).2.2

theorem established_scalar_realizes_every_shared_claim
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    ∀ claim, context.BulkBoundaryScalarClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedBulkBoundaryScalarSemantics => exact established.1
  | scalarBulkField => exact established.2.1
  | fieldPairedWithOperator => exact established.2.2.1
  | massDimensionEquation => exact established.2.2.2.1
  | physicalBranch => exact established.2.2.2.2
  | scalarWaveCalculationBridge =>
      exact context.established_scalar_exposes_wave_calculation_bridge established
  | routeApplicable =>
      exact context.established_scalar_exposes_complete_route established
  | massDimensionRelation =>
      exact ⟨established.2.2.2.1, established.2.2.2.2⟩
  | establishedBulkBoundaryScalar => exact established

/--
Ground an exact selected model from paper-local theory use, world
representation, and explicit conditional claim transfers. Scalar setup and
selection are required by grounding; the wave calculation remains exclusive
to the independent technical route.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator)
    (theory : Theory)
    (world : World)
    (model : BulkBoundaryScalarModel BulkField Operator)
    (selectedSetup : context.SelectedBulkBoundaryScalarSetupAt model)
    (theoryUses :
      interpretation.theoryUsesBulkBoundaryScalarModel theory model)
    (represents :
      interpretation.bulkBoundaryScalarModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.BulkBoundaryScalarClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.BulkBoundaryScalarClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedBulkBoundaryScalarSetupAt model :=
  grounding.1.1.2.1

theorem grounded_scalar_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BulkBoundaryScalarInterpretation Theory World BulkField Operator}
    {theory : Theory}
    {world : World}
    {model : BulkBoundaryScalarModel BulkField Operator}
    (grounded :
      context.TheoryModelGroundedBulkBoundaryScalarAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (bulkBoundaryScalarTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (bulkBoundaryScalarWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_scalar_realizes_every_shared_claim
        grounded.1 claim⟩
  exact ⟨grounded.2.1.2 claim modelClaim, grounded.2.2.2 claim modelClaim⟩

inductive ScalarDescription where
  | bulk
  | boundary
deriving DecidableEq, Repr

def dimensionPredictionContext
    (model : BulkBoundaryScalarModel BulkField Operator) :
    PredictionContext
      ScalarDescription Unit (BulkField × Operator) Real where
  observableIn pair _ :=
    model.scalarBulkField pair.1 ∧
      model.fieldPairedWithOperator pair.1 pair.2
  predicts
    | .bulk, pair, value =>
        ScalarMassDimensionRelation model.boundaryDimension
          (model.dimensionlessMassSquared pair.1) value
    | .boundary, pair, value =>
        model.operatorDimension pair.2 = value

theorem established_scalar_realizes_dimension_prediction_equivalence
    {model : BulkBoundaryScalarModel BulkField Operator}
    (established : context.EstablishedBulkBoundaryScalarAt model) :
    (dimensionPredictionContext model).EmpiricallyEquivalent
      .bulk .boundary ()
      (fun pair => pair = (model.field, model.operator)) := by
  refine ⟨?_, ?_⟩
  · exact
      ⟨(model.field, model.operator),
        model.operatorDimension model.operator,
        rfl, ⟨established.2.1, established.2.2.1⟩,
        ⟨established.2.2.2.1, established.2.2.2.2⟩, rfl⟩
  intro pair inSector _observableIn value
  subst pair
  constructor
  · intro relation
    exact
      scalar_mass_dimension_relation_is_unique_on_physical_branch
        ⟨established.2.2.2.1, established.2.2.2.2⟩ relation
  · intro boundaryPrediction
    rw [← boundaryPrediction]
    exact ⟨established.2.2.2.1, established.2.2.2.2⟩

namespace Countermodels

def pairedScalarWithoutMassRelation :
    BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 3
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => True

def pairedScalarWithoutMassRelationModel :
    BulkBoundaryScalarModel Unit Unit :=
  pairedScalarWithoutMassRelation.selectedModel

theorem scalar_pairing_does_not_supply_mass_dimension_equation :
    pairedScalarWithoutMassRelationModel.ScalarPairSetup ∧
      ¬pairedScalarWithoutMassRelationModel.MassDimensionEquation := by
  norm_num [BulkBoundaryScalarModel.ScalarPairSetup,
    BulkBoundaryScalarModel.MassDimensionEquation,
    pairedScalarWithoutMassRelationModel, pairedScalarWithoutMassRelation,
    selectedModel, modelAt]

def lowerRootPair : BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 0
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => True

def lowerRootPairModel : BulkBoundaryScalarModel Unit Unit :=
  lowerRootPair.selectedModel

theorem mass_dimension_equation_does_not_select_physical_branch :
    lowerRootPairModel.MassDimensionEquation ∧
      ¬lowerRootPairModel.PhysicalBranch := by
  constructor
  · simp [BulkBoundaryScalarModel.MassDimensionEquation,
      lowerRootPairModel, lowerRootPair, selectedModel, modelAt]
  · change ¬((4 : Real) / 2 ≤ 0)
    norm_num

def relationWithoutPairing : BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 4
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => False

def relationWithoutPairingModel : BulkBoundaryScalarModel Unit Unit :=
  relationWithoutPairing.selectedModel

theorem correct_dimension_relation_does_not_identify_field_operator_pair :
    ScalarMassDimensionRelation
        relationWithoutPairingModel.boundaryDimension
        (relationWithoutPairingModel.dimensionlessMassSquared ())
        (relationWithoutPairingModel.operatorDimension ()) ∧
      ¬relationWithoutPairingModel.fieldPairedWithOperator () () := by
  constructor
  · constructor
    · norm_num [relationWithoutPairingModel, relationWithoutPairing,
        selectedModel, modelAt]
    · change (4 : Real) / 2 ≤ 4
      norm_num
  · simp [relationWithoutPairingModel, relationWithoutPairing,
      selectedModel, modelAt]

def vacuousWaveBridgeWithoutScalarSetup :
    BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 3
  scalarBulkField := fun _ => False
  fieldPairedWithOperator := fun _ _ => False

def vacuousWaveBridgeWithoutScalarSetupModel :
    BulkBoundaryScalarModel Unit Unit :=
  vacuousWaveBridgeWithoutScalarSetup.selectedModel

theorem implication_valued_wave_bridge_without_setup_is_not_applicable :
    vacuousWaveBridgeWithoutScalarSetupModel.ScalarWaveCalculationBridge ∧
      ¬vacuousWaveBridgeWithoutScalarSetupModel.scalarBulkField () ∧
      ¬vacuousWaveBridgeWithoutScalarSetupModel.fieldPairedWithOperator () () ∧
      ¬vacuousWaveBridgeWithoutScalarSetup.ScalarSpectrumRouteApplicableAt
        vacuousWaveBridgeWithoutScalarSetupModel ∧
      ¬vacuousWaveBridgeWithoutScalarSetup.EstablishedBulkBoundaryScalarAt
        vacuousWaveBridgeWithoutScalarSetupModel := by
  refine ⟨?_, id, id, ?_, ?_⟩
  · intro scalar
    exact False.elim scalar
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1

/--
The wave bridge can hold with no scalar/pair setup, so it does not by itself
exhibit a direct bulk-boundary scalar dictionary.
-/
theorem implication_valued_wave_bridge_without_setup_is_not_directly_nonvacuous :
    vacuousWaveBridgeWithoutScalarSetupModel.ScalarWaveCalculationBridge ∧
      ¬vacuousWaveBridgeWithoutScalarSetupModel.NonvacuousBulkBoundaryScalarAt := by
  constructor
  · intro scalar
    exact False.elim scalar
  · intro nonvacuous
    exact nonvacuous.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedScalarContext : BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 4
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => True

def completedScalar : BulkBoundaryScalarModel Unit Unit :=
  completedScalarContext.selectedModel

theorem completed_scalar_result :
    completedScalarContext.EstablishedBulkBoundaryScalarAt
      completedScalar := by
  apply
    completedScalarContext
      |>.applicable_scalar_route_establishes_mass_dimension_dictionary
  apply completedScalarContext.scalar_pair_and_wave_bridge_make_route_applicable
  · exact ⟨rfl, trivial, trivial⟩
  · intro _scalar _pairing
    constructor
    · norm_num [BulkBoundaryScalarModel.MassDimensionEquation,
        completedScalar, completedScalarContext, selectedModel, modelAt]
    · change (4 : Real) / 2 ≤ 4
      norm_num

theorem completed_scalar_route_realizes_structural_explanation :
    completedScalarContext.DirectStructuralBulkBoundaryScalarExplanationAt
      completedScalar := by
  apply
    completedScalarContext
      |>.applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
  exact
    completedScalarContext.established_scalar_exposes_complete_route
      completed_scalar_result

/-!
A completed scalar dictionary, reconstructed route, and ordinary explanation
do not manufacture the paper-local wave derivation that produced the selected
mass equation and physical branch.
-/
theorem
    completed_scalar_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedScalarContext.EstablishedBulkBoundaryScalarAt completedScalar ∧
      completedScalarContext.ScalarSpectrumRouteApplicableAt completedScalar ∧
        completedScalarContext.DirectStructuralBulkBoundaryScalarExplanationAt
            completedScalar ∧
          ¬(completedScalarContext
            |>.DirectSourceStructuralBulkBoundaryScalarExplanationAt
              completedScalar () (fun _ : Unit => False)) := by
  have route :=
    completedScalarContext.established_scalar_exposes_complete_route
      completed_scalar_result
  have ordinary :=
    completedScalarContext
      |>.applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
        route
  refine ⟨completed_scalar_result, route, ordinary, ?_⟩
  intro sourced
  exact
    completedScalarContext
      |>.source_structural_bulk_boundary_scalar_explanation_exposes_derivation
        completedScalar sourced

def theoryRejectsCompletedScalar :
    BulkBoundaryScalarInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesBulkBoundaryScalarModel := fun _ _ => True
  bulkBoundaryScalarModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedBulkBoundaryScalar
  physicalClaim := fun _ _ _ => True

theorem completed_scalar_does_not_supply_theory_model_grounding :
    completedScalarContext.EstablishedBulkBoundaryScalarAt completedScalar ∧
      ¬completedScalarContext.TheoryModelGroundingAt
        theoryRejectsCompletedScalar
        .selected .selected completedScalar := by
  refine ⟨completed_scalar_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      BulkBoundaryScalarClaim.establishedBulkBoundaryScalar
      ⟨completed_scalar_result.1,
        completedScalarContext.established_scalar_realizes_every_shared_claim
          completed_scalar_result .establishedBulkBoundaryScalar⟩
  exact transferred.2 rfl

def noScalarRoute : BulkBoundaryScalarContext Unit Unit where
  selectedField := ()
  selectedOperator := ()
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 3
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => True

def noScalarRouteModel : BulkBoundaryScalarModel Unit Unit :=
  noScalarRoute.selectedModel

def allScalarClaimsDeclaredTrue :
    BulkBoundaryScalarInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesBulkBoundaryScalarModel := fun _ _ => True
  bulkBoundaryScalarModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_scalar_pair_setup_cannot_be_theory_model_grounded :
    ¬vacuousWaveBridgeWithoutScalarSetup.TheoryModelGroundingAt
      allScalarClaimsDeclaredTrue .selected .selected
        vacuousWaveBridgeWithoutScalarSetupModel := by
  intro grounding
  exact grounding.1.1.2.1.2.1

/-- Grounded scalar/pair setup with no valid wave-calculation output. -/
def declaredGroundingWithoutScalarRoute :
    noScalarRoute.TheoryModelGroundingAt
      allScalarClaimsDeclaredTrue .selected .selected noScalarRouteModel := by
  apply
    noScalarRoute.theory_model_inputs_establish_grounding
      allScalarClaimsDeclaredTrue .selected .selected noScalarRouteModel
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_scalar_route :
    noScalarRoute.TheoryModelGroundingAt
        allScalarClaimsDeclaredTrue .selected .selected noScalarRouteModel ∧
      ¬noScalarRoute.ScalarSpectrumRouteApplicableAt
        noScalarRouteModel := by
  refine ⟨declaredGroundingWithoutScalarRoute, ?_⟩
  intro route
  have outputs := route.2.2 trivial trivial
  norm_num [BulkBoundaryScalarModel.MassDimensionEquation,
    noScalarRouteModel, noScalarRoute, selectedModel, modelAt] at outputs

theorem theory_and_world_scalar_claims_do_not_reconstruct_technical_route :
    (noScalarRoute.toTheoryModelContext allScalarClaimsDeclaredTrue).theoryEntails
        (bulkBoundaryScalarTheoryAt TestTheory.selected noScalarRouteModel)
        .routeApplicable () ∧
      (noScalarRoute.toTheoryModelContext allScalarClaimsDeclaredTrue).trueIn
        (bulkBoundaryScalarWorldAt TestWorld.selected noScalarRouteModel)
        .routeApplicable () ∧
      ¬(noScalarRoute.toTheoryModelContext
          allScalarClaimsDeclaredTrue).modelEntails
        noScalarRouteModel .routeApplicable () := by
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro modelClaim
  have outputs := modelClaim.2.2.2 trivial trivial
  norm_num [BulkBoundaryScalarModel.MassDimensionEquation,
    noScalarRouteModel, noScalarRoute, selectedModel, modelAt] at outputs

/-- Finite audit context for every component retained by exact equality. -/
def selectedSemanticsContext :
    BulkBoundaryScalarContext Bool Bool where
  selectedField := false
  selectedOperator := false
  boundaryDimension := 4
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 4
  scalarBulkField := fun _ => False
  fieldPairedWithOperator := fun _ _ => False

def selectedSemanticsModel : BulkBoundaryScalarModel Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedFieldModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with field := true }

def changedOperatorModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with operator := true }

def changedBoundaryDimensionModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with boundaryDimension := 5 }

def changedMassSquaredModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with dimensionlessMassSquared := fun _ => 1 }

def changedOperatorDimensionModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with operatorDimension := fun _ => 5 }

def changedScalarStatusModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with scalarBulkField := fun _ => True }

def changedPairingModel : BulkBoundaryScalarModel Bool Bool :=
  { selectedSemanticsModel with fieldPairedWithOperator := fun _ _ => True }

theorem selected_bulk_boundary_scalar_indices_are_distinct :
    selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedFieldModel) ∧
      ¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedOperatorModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.field) equal
    simp [changedFieldModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.operator) equal
    simp [changedOperatorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_bulk_boundary_scalar_components_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedBoundaryDimensionModel) ∧
      (¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedMassSquaredModel) ∧
      (¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedOperatorDimensionModel) ∧
      (¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedScalarStatusModel) ∧
      ¬selectedSemanticsContext.SelectedBulkBoundaryScalarSemanticsAt
        changedPairingModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.boundaryDimension) selected
    norm_num [changedBoundaryDimensionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.dimensionlessMassSquared false) selected
    norm_num [changedMassSquaredModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.operatorDimension false) selected
    norm_num [changedOperatorDimensionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.scalarBulkField false) selected
    simp [changedScalarStatusModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.fieldPairedWithOperator false false) selected
    simp [changedPairingModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

/--
Finite witness for the direct scalar dictionary itself. The selected field and
operator are both false, but their role-sensitive predicates reject the other
Boolean values; the numerical maps likewise make the selected mass equation
hold only at the retained data.
-/
def directContext :
    BulkBoundaryScalarContext Bool Bool where
  selectedField := false
  selectedOperator := false
  boundaryDimension := 4
  dimensionlessMassSquared := fun field => if field then 1 else 0
  operatorDimension := fun operator => if operator then 3 else 4
  scalarBulkField := fun field => field = false
  fieldPairedWithOperator :=
    fun field operator => field = false ∧ operator = false

def directModel : BulkBoundaryScalarModel Bool Bool :=
  directContext.selectedModel

def changedDirectFieldModel : BulkBoundaryScalarModel Bool Bool :=
  { directModel with field := true }

def changedDirectOperatorModel : BulkBoundaryScalarModel Bool Bool :=
  { directModel with operator := true }

def changedDirectBoundaryDimensionModel :
    BulkBoundaryScalarModel Bool Bool :=
  { directModel with boundaryDimension := 5 }

def changedDirectMassSquaredModel :
    BulkBoundaryScalarModel Bool Bool :=
  { directModel with dimensionlessMassSquared := fun _ => 1 }

def changedDirectOperatorDimensionModel :
    BulkBoundaryScalarModel Bool Bool :=
  { directModel with operatorDimension := fun _ => 3 }

def changedDirectScalarStatusModel :
    BulkBoundaryScalarModel Bool Bool :=
  { directModel with scalarBulkField := fun _ => False }

def changedDirectPairingModel :
    BulkBoundaryScalarModel Bool Bool :=
  { directModel with fieldPairedWithOperator := fun _ _ => False }

theorem direct_model_realizes_nonvacuous_bulk_boundary_scalar :
    directModel.NonvacuousBulkBoundaryScalarAt := by
  norm_num [
    BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
    BulkBoundaryScalarModel.MassDimensionEquation,
    BulkBoundaryScalarModel.PhysicalBranch,
    directModel, directContext, selectedModel, modelAt]
  change (2 : Real) ≤ 4
  norm_num

inductive SelectedBulkBoundaryScalarIndex where
  | field
  | operator
deriving DecidableEq, Repr

def mutateSelectedBulkBoundaryScalarIndex :
    SelectedBulkBoundaryScalarIndex →
      BulkBoundaryScalarModel Bool Bool
  | .field => changedDirectFieldModel
  | .operator => changedDirectOperatorModel

inductive BulkBoundaryScalarRetainedFamily where
  | boundaryDimension
  | dimensionlessMassSquared
  | operatorDimension
  | scalarBulkField
  | fieldPairedWithOperator
deriving DecidableEq, Repr

def mutateBulkBoundaryScalarRetainedFamily :
    BulkBoundaryScalarRetainedFamily →
      BulkBoundaryScalarModel Bool Bool
  | .boundaryDimension => changedDirectBoundaryDimensionModel
  | .dimensionlessMassSquared => changedDirectMassSquaredModel
  | .operatorDimension => changedDirectOperatorDimensionModel
  | .scalarBulkField => changedDirectScalarStatusModel
  | .fieldPairedWithOperator => changedDirectPairingModel

theorem both_selected_bulk_boundary_scalar_indices_change_direct_semantics
    (index : SelectedBulkBoundaryScalarIndex) :
    directModel.NonvacuousBulkBoundaryScalarAt ∧
      ¬((mutateSelectedBulkBoundaryScalarIndex index)
        |>.NonvacuousBulkBoundaryScalarAt) := by
  refine ⟨direct_model_realizes_nonvacuous_bulk_boundary_scalar, ?_⟩
  cases index <;>
    norm_num [
      mutateSelectedBulkBoundaryScalarIndex,
      changedDirectFieldModel, changedDirectOperatorModel,
      BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
      BulkBoundaryScalarModel.MassDimensionEquation,
      BulkBoundaryScalarModel.PhysicalBranch,
      directModel, directContext, selectedModel, modelAt]

theorem all_five_bulk_boundary_scalar_retained_families_change_direct_semantics
    (family : BulkBoundaryScalarRetainedFamily) :
    directModel.NonvacuousBulkBoundaryScalarAt ∧
      ¬((mutateBulkBoundaryScalarRetainedFamily family)
        |>.NonvacuousBulkBoundaryScalarAt) := by
  refine ⟨direct_model_realizes_nonvacuous_bulk_boundary_scalar, ?_⟩
  cases family <;>
    norm_num [
      mutateBulkBoundaryScalarRetainedFamily,
      changedDirectBoundaryDimensionModel,
      changedDirectMassSquaredModel,
      changedDirectOperatorDimensionModel,
      changedDirectScalarStatusModel,
      changedDirectPairingModel,
      BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
      BulkBoundaryScalarModel.MassDimensionEquation,
      BulkBoundaryScalarModel.PhysicalBranch,
      directModel, directContext, selectedModel, modelAt]

inductive PhysicalBulkBoundaryScalarSource where
  | gubserKlebanovPolyakov1998MasslessScalar
  | witten1998MassiveProtectedScalar
deriving DecidableEq, Repr

structure PhysicalBulkBoundaryScalarReadout where
  source : PhysicalBulkBoundaryScalarSource
  boundaryDimension : Int
  bulkDimension : Int
  bulkMassSquared : Int
  operatorDimension : Int
  alternateOperatorDimension : Int
  largerRadialExponent : Int
  sourceWeylWeight : Int
  positionSpaceTwoPointPower : Int
  breitenlohnerFreedmanMassBound : Int
  standardPhysicalBranchSelected : Bool
  bulkBoundaryPairIdentified : Bool
  nonnormalizableBoundarySourceSpecified : Bool
  exactFiniteRankDictionaryEstablished : Bool

def physicalGKPMasslessBulkBoundaryScalar :
    PhysicalBulkBoundaryScalarReadout where
  source := .gubserKlebanovPolyakov1998MasslessScalar
  boundaryDimension := 4
  bulkDimension := 5
  bulkMassSquared := 0
  operatorDimension := 4
  alternateOperatorDimension := 0
  largerRadialExponent := 0
  sourceWeylWeight := 0
  positionSpaceTwoPointPower := 8
  breitenlohnerFreedmanMassBound := -4
  standardPhysicalBranchSelected := true
  bulkBoundaryPairIdentified := true
  nonnormalizableBoundarySourceSpecified := true
  exactFiniteRankDictionaryEstablished := false

def physicalWittenMassiveBulkBoundaryScalar :
    PhysicalBulkBoundaryScalarReadout where
  source := .witten1998MassiveProtectedScalar
  boundaryDimension := 4
  bulkDimension := 5
  bulkMassSquared := -3
  operatorDimension := 3
  alternateOperatorDimension := 1
  largerRadialExponent := -1
  sourceWeylWeight := 1
  positionSpaceTwoPointPower := 6
  breitenlohnerFreedmanMassBound := -4
  standardPhysicalBranchSelected := true
  bulkBoundaryPairIdentified := true
  nonnormalizableBoundarySourceSpecified := true
  exactFiniteRankDictionaryEstablished := false

def PhysicalGKPMasslessBulkBoundaryScalarAt
    (readout : PhysicalBulkBoundaryScalarReadout) : Prop :=
  readout.source = .gubserKlebanovPolyakov1998MasslessScalar ∧
    readout.boundaryDimension = 4 ∧
      readout.bulkDimension = readout.boundaryDimension + 1 ∧
        readout.bulkMassSquared = 0 ∧
          readout.operatorDimension = 4 ∧
            readout.alternateOperatorDimension = 0 ∧
              readout.operatorDimension *
                  (readout.operatorDimension - readout.boundaryDimension) =
                readout.bulkMassSquared ∧
                2 * readout.operatorDimension ≥ readout.boundaryDimension ∧
                  readout.largerRadialExponent = 0 ∧
                    readout.positionSpaceTwoPointPower =
                        2 * readout.operatorDimension ∧
                      readout.bulkBoundaryPairIdentified = true ∧
                        readout.nonnormalizableBoundarySourceSpecified = true ∧
                          readout.exactFiniteRankDictionaryEstablished = false

def PhysicalWittenMassiveBulkBoundaryScalarAt
    (readout : PhysicalBulkBoundaryScalarReadout) : Prop :=
  readout.source = .witten1998MassiveProtectedScalar ∧
    readout.boundaryDimension = 4 ∧
      readout.bulkDimension = readout.boundaryDimension + 1 ∧
        readout.bulkMassSquared = -3 ∧
          readout.operatorDimension = 3 ∧
            readout.alternateOperatorDimension = 1 ∧
              readout.operatorDimension *
                  (readout.operatorDimension - readout.boundaryDimension) =
                readout.bulkMassSquared ∧
                readout.alternateOperatorDimension *
                    (readout.alternateOperatorDimension -
                      readout.boundaryDimension) =
                  readout.bulkMassSquared ∧
                  2 * readout.operatorDimension ≥ readout.boundaryDimension ∧
                    readout.bulkMassSquared ≥
                        readout.breitenlohnerFreedmanMassBound ∧
                      readout.largerRadialExponent *
                          (readout.largerRadialExponent +
                            readout.boundaryDimension) =
                        readout.bulkMassSquared ∧
                        readout.operatorDimension =
                            readout.boundaryDimension +
                              readout.largerRadialExponent ∧
                          readout.sourceWeylWeight =
                              readout.boundaryDimension -
                                readout.operatorDimension ∧
                            readout.positionSpaceTwoPointPower =
                                2 * readout.operatorDimension ∧
                              readout.standardPhysicalBranchSelected = true ∧
                                readout.bulkBoundaryPairIdentified = true ∧
                                  readout.exactFiniteRankDictionaryEstablished =
                                    false

theorem physical_gkp_massless_bulk_boundary_scalar_is_nonvacuous :
    PhysicalGKPMasslessBulkBoundaryScalarAt
      physicalGKPMasslessBulkBoundaryScalar := by
  norm_num [PhysicalGKPMasslessBulkBoundaryScalarAt,
    physicalGKPMasslessBulkBoundaryScalar]

theorem physical_witten_massive_bulk_boundary_scalar_is_nonvacuous :
    PhysicalWittenMassiveBulkBoundaryScalarAt
      physicalWittenMassiveBulkBoundaryScalar := by
  norm_num [PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalWittenMassiveBulkBoundaryScalar]

def physicalGKPMasslessScalarWrongDimension :
    PhysicalBulkBoundaryScalarReadout :=
  { physicalGKPMasslessBulkBoundaryScalar with operatorDimension := 3 }

def physicalWittenMassiveScalarWrongBranch :
    PhysicalBulkBoundaryScalarReadout :=
  { physicalWittenMassiveBulkBoundaryScalar with operatorDimension := 1 }

def physicalWittenMassiveScalarWrongRadialExponent :
    PhysicalBulkBoundaryScalarReadout :=
  { physicalWittenMassiveBulkBoundaryScalar with largerRadialExponent := -3 }

def physicalWittenMassiveScalarExactFiniteRankOverclaim :
    PhysicalBulkBoundaryScalarReadout :=
  { physicalWittenMassiveBulkBoundaryScalar with
    exactFiniteRankDictionaryEstablished := true }

theorem physical_bulk_boundary_scalars_reject_wrong_branches_and_scope :
    ¬PhysicalGKPMasslessBulkBoundaryScalarAt
        physicalGKPMasslessScalarWrongDimension ∧
      ¬PhysicalWittenMassiveBulkBoundaryScalarAt
        physicalWittenMassiveScalarWrongBranch ∧
        ¬PhysicalWittenMassiveBulkBoundaryScalarAt
          physicalWittenMassiveScalarWrongRadialExponent ∧
          ¬PhysicalWittenMassiveBulkBoundaryScalarAt
            physicalWittenMassiveScalarExactFiniteRankOverclaim := by
  norm_num [PhysicalGKPMasslessBulkBoundaryScalarAt,
    PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalGKPMasslessScalarWrongDimension,
    physicalWittenMassiveScalarWrongBranch,
    physicalWittenMassiveScalarWrongRadialExponent,
    physicalWittenMassiveScalarExactFiniteRankOverclaim,
    physicalGKPMasslessBulkBoundaryScalar,
    physicalWittenMassiveBulkBoundaryScalar]

theorem
    bulk_boundary_scalars_distinguish_gkp_massless_modes_witten_massive_roots_and_bf_scope :
    PhysicalGKPMasslessBulkBoundaryScalarAt
        physicalGKPMasslessBulkBoundaryScalar ∧
      PhysicalWittenMassiveBulkBoundaryScalarAt
        physicalWittenMassiveBulkBoundaryScalar ∧
        physicalGKPMasslessBulkBoundaryScalar.bulkMassSquared = 0 ∧
          physicalGKPMasslessBulkBoundaryScalar.operatorDimension = 4 ∧
            physicalWittenMassiveBulkBoundaryScalar.bulkMassSquared = -3 ∧
              physicalWittenMassiveBulkBoundaryScalar.operatorDimension = 3 ∧
                physicalWittenMassiveBulkBoundaryScalar.alternateOperatorDimension =
                    1 ∧
                  physicalWittenMassiveBulkBoundaryScalar.largerRadialExponent =
                      -1 ∧
                    ¬PhysicalWittenMassiveBulkBoundaryScalarAt
                      physicalWittenMassiveScalarWrongBranch ∧
                      ¬PhysicalWittenMassiveBulkBoundaryScalarAt
                        physicalWittenMassiveScalarExactFiniteRankOverclaim := by
  norm_num [PhysicalGKPMasslessBulkBoundaryScalarAt,
    PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalWittenMassiveScalarWrongBranch,
    physicalWittenMassiveScalarExactFiniteRankOverclaim,
    physicalGKPMasslessBulkBoundaryScalar,
    physicalWittenMassiveBulkBoundaryScalar]

end Countermodels

end BulkBoundaryScalarContext

end PhysicsLogic.Framework
