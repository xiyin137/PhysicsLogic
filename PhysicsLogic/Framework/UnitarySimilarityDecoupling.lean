import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic

/-!
# Unitary Similarity Decoupling of Hamiltonians

Głazek-Wilson 1993 and Bogner-Furnstahl-Perry 2007 independently require the
same narrow inference. A paper selects an initial Hamiltonian, a transformed
Hamiltonian, a unitary similarity transformation, an off-diagonal sector, and
physical content to be preserved. A paper-local calculation suppresses the
selected off-diagonal sector, a separate bridge interprets that suppression as
band diagonalization, and a paper-local preservation calculation retains the
selected physical content.

The selected transformation constructions remain different. Głazek-Wilson
construct a finite similarity matrix whose far-off-diagonal elements vanish.
Bogner-Furnstahl-Perry select a parameterized unitary flow whose
anti-Hermitian generator exponentially suppresses far-off-diagonal momentum
matrix elements. Construction applicability and scope are indexed by the
actual selected transformation, not by a second nominal route tag. This module
does not identify the paper-local calculations and does not contain their
generators, counterterms, momentum equations, perturbative estimates, nuclear
phase shifts, or convergence claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uHamiltonian uTransformation uSector uContent uRegime uTheory uWorld
  uDerivation

/-- A Hamiltonian description with its selected physical content and scope. -/
structure UnitaryHamiltonianDescription
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  system : System
  hamiltonian : Hamiltonian
  selectedContent : Content
  regime : Regime

/--
The selected data constrained by one complete unitary band-decoupling route.
This proof-free type contains no unitarity, suppression, band-diagonal, or
content-preservation proposition.
-/
structure UnitaryDecouplingStructuralConstraint
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  system : System
  initialHamiltonian : Hamiltonian
  transformedHamiltonian : Hamiltonian
  transformation : Transformation
  offDiagonalSector : Sector
  invariantContent : Content
  regime : Regime

/--
The selected band-decoupling and content-preservation phenomenon obtained by
the complete route. Its type is distinct from the structural constraint so a
Hamiltonian named as band diagonal cannot explain itself.
-/
structure QualifiedBandDecouplingPhenomenon
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  system : System
  initialHamiltonian : Hamiltonian
  transformedHamiltonian : Hamiltonian
  transformation : Transformation
  offDiagonalSector : Sector
  invariantContent : Content
  regime : Regime

/--
Proof-free data selecting one unitary Hamiltonian-decoupling argument.

All route-used relations are retained as proposition-valued fields. No field
stores a proof that the transformation is unitary, that suppression occurs, or
that physical content is preserved.
-/
structure UnitarySimilarityDecouplingModel
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  system : System
  initialHamiltonian : Hamiltonian
  transformedHamiltonian : Hamiltonian
  transformation : Transformation
  offDiagonalSector : Sector
  invariantContent : Content
  regime : Regime
  validAt : System -> Regime -> Prop
  describesAt : Hamiltonian -> System -> Regime -> Prop
  transformationConstructionAppliesAt :
    Transformation -> System -> Regime -> Prop
  transformsAt :
    Transformation -> Hamiltonian -> Hamiltonian -> System -> Regime -> Prop
  unitaryAt : Transformation -> System -> Regime -> Prop
  offDiagonalSectorSelectedAt :
    Sector -> Hamiltonian -> System -> Regime -> Prop
  suppressionCalculatedAt :
    Sector -> Hamiltonian -> Hamiltonian -> Transformation -> System ->
      Regime -> Prop
  offDiagonalSuppressedAt :
    Sector -> Hamiltonian -> System -> Regime -> Prop
  bandDiagonalAt : Hamiltonian -> Sector -> System -> Regime -> Prop
  invariantContentSelectedAt :
    Content -> Hamiltonian -> System -> Regime -> Prop
  contentPreservationCalculatedAt :
    Content -> Hamiltonian -> Hamiltonian -> Transformation -> System ->
      Regime -> Prop
  contentPreservedAt :
    Content -> Hamiltonian -> Hamiltonian -> System -> Regime -> Prop
  scopeQualifiedAt : Transformation -> System -> Regime -> Prop

/--
Proof-free source constraint for one paper-local unitary-decoupling
derivation. It retains the exact model and a typed derivation token, but no
proof that the derivation obtains and no suppression or preservation output.
-/
structure UnitaryDecouplingSourceConstraint
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    UnitarySimilarityDecouplingModel
      System Hamiltonian Transformation Sector Content Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace UnitarySimilarityDecouplingModel

variable
  {System : Type uSystem}
  {Hamiltonian : Type uHamiltonian}
  {Transformation : Type uTransformation}
  {Sector : Type uSector}
  {Content : Type uContent}
  {Regime : Type uRegime}
  (model :
    UnitarySimilarityDecouplingModel
      System Hamiltonian Transformation Sector Content Regime)

/-- The exact model and typed derivation selected as the source constraint. -/
def selectedUnitaryDecouplingSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    UnitaryDecouplingSourceConstraint
      System Hamiltonian Transformation Sector Content Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedUnitaryDecouplingStructuralConstraint :
    UnitaryDecouplingStructuralConstraint
      System Hamiltonian Transformation Sector Content Regime where
  system := model.system
  initialHamiltonian := model.initialHamiltonian
  transformedHamiltonian := model.transformedHamiltonian
  transformation := model.transformation
  offDiagonalSector := model.offDiagonalSector
  invariantContent := model.invariantContent
  regime := model.regime

def selectedQualifiedBandDecouplingPhenomenon :
    QualifiedBandDecouplingPhenomenon
      System Hamiltonian Transformation Sector Content Regime where
  system := model.system
  initialHamiltonian := model.initialHamiltonian
  transformedHamiltonian := model.transformedHamiltonian
  transformation := model.transformation
  offDiagonalSector := model.offDiagonalSector
  invariantContent := model.invariantContent
  regime := model.regime

/--
The direct selected phenomenon, without setup or implication-valued
calculation and interpretation contracts.
-/
def SelectedQualifiedBandDecouplingPhenomenonAt : Prop :=
  model.offDiagonalSuppressedAt model.offDiagonalSector
      model.transformedHamiltonian model.system model.regime ∧
    model.bandDiagonalAt model.transformedHamiltonian model.offDiagonalSector
        model.system model.regime ∧
      model.contentPreservedAt model.invariantContent model.initialHamiltonian
          model.transformedHamiltonian model.system model.regime ∧
        model.scopeQualifiedAt model.transformation model.system model.regime

/--
The realized paper-local Hamiltonian and transformation setup at one
proof-free model.
-/
def TransformationSetup : Prop :=
  model.validAt model.system model.regime ∧
    model.describesAt model.initialHamiltonian model.system model.regime ∧
      model.describesAt model.transformedHamiltonian model.system model.regime ∧
        model.transformationConstructionAppliesAt model.transformation
            model.system model.regime ∧
          model.transformsAt model.transformation model.initialHamiltonian
              model.transformedHamiltonian model.system model.regime ∧
            model.unitaryAt model.transformation model.system model.regime ∧
              model.offDiagonalSectorSelectedAt model.offDiagonalSector
                  model.initialHamiltonian model.system model.regime ∧
                model.invariantContentSelectedAt model.invariantContent
                  model.initialHamiltonian model.system model.regime

/--
The complete realized selected-channel decoupling result at one proof-free
model.

This direct proposition removes only the context-equality certificate and the
implication-valued calculation wrappers. It keeps the actual Hamiltonian and
transformation setup, selected-sector suppression calculation and output,
band-diagonal interpretation, selected-content preservation calculation and
output, and qualified scope. It deliberately does not claim universal
renormalizability, convergence, or many-body preservation.
-/
def NonvacuousUnitarySimilarityDecouplingAt : Prop :=
  model.TransformationSetup ∧
    model.suppressionCalculatedAt model.offDiagonalSector
        model.initialHamiltonian model.transformedHamiltonian
        model.transformation model.system model.regime ∧
      model.offDiagonalSuppressedAt model.offDiagonalSector
          model.transformedHamiltonian model.system model.regime ∧
        model.bandDiagonalAt model.transformedHamiltonian
            model.offDiagonalSector model.system model.regime ∧
          model.contentPreservationCalculatedAt model.invariantContent
              model.initialHamiltonian model.transformedHamiltonian
              model.transformation model.system model.regime ∧
            model.contentPreservedAt model.invariantContent
                model.initialHamiltonian model.transformedHamiltonian
                model.system model.regime ∧
              model.scopeQualifiedAt model.transformation model.system
                model.regime

/-- The initial Hamiltonian description in the selected content scope. -/
def selectedInitialDescription :
    UnitaryHamiltonianDescription System Hamiltonian Content Regime where
  system := model.system
  hamiltonian := model.initialHamiltonian
  selectedContent := model.invariantContent
  regime := model.regime

/-- The transformed Hamiltonian description in the same selected scope. -/
def selectedTransformedDescription :
    UnitaryHamiltonianDescription System Hamiltonian Content Regime where
  system := model.system
  hamiltonian := model.transformedHamiltonian
  selectedContent := model.invariantContent
  regime := model.regime

/--
Interpretation semantics for the selected unitary pair. Mathematical
isomorphism records the actual unitary transformation. Physical equivalence is
narrower than an unrestricted identity claim: it additionally records the
paper-local preservation calculation, its selected-content output, and the
qualified scope.
-/
def toSelectedContentInterpretationContext :
    InterpretationContext
      (UnitaryHamiltonianDescription System Hamiltonian Content Regime)
      (UnitaryHamiltonianDescription System Hamiltonian Content Regime)
      Regime where
  modelOf := id
  mathematicallyIsomorphic := fun initial transformed =>
    initial = model.selectedInitialDescription ∧
      transformed = model.selectedTransformedDescription ∧
        model.transformsAt model.transformation model.initialHamiltonian
            model.transformedHamiltonian model.system model.regime ∧
          model.unitaryAt model.transformation model.system model.regime
  physicallyEquivalent := fun initial transformed regime =>
    initial = model.selectedInitialDescription ∧
      transformed = model.selectedTransformedDescription ∧
        regime = model.regime ∧
          model.contentPreservationCalculatedAt model.invariantContent
              model.initialHamiltonian model.transformedHamiltonian
                model.transformation model.system model.regime ∧
            model.contentPreservedAt model.invariantContent
                model.initialHamiltonian model.transformedHamiltonian
                  model.system model.regime ∧
              model.scopeQualifiedAt model.transformation model.system
                model.regime

/--
The selected interpretation bridge is deliberately pointwise. It does not
claim that every mathematical isomorphism preserves every physical meaning.
-/
def SelectedContentInterpretationBridgeAt : Prop :=
  model.toSelectedContentInterpretationContext.mathematicallyIsomorphic
      model.selectedInitialDescription model.selectedTransformedDescription →
    model.toSelectedContentInterpretationContext.physicallyEquivalent
      model.selectedInitialDescription model.selectedTransformedDescription
        model.regime

/--
One actual unitary pair, its selected-content interpretation bridge, and the
resulting scoped physical equivalence. Requiring the actual pair prevents the
pointwise bridge from succeeding vacuously.
-/
def DirectSelectedContentPhysicalEquivalenceAt : Prop :=
  model.toSelectedContentInterpretationContext.mathematicallyIsomorphic
      model.selectedInitialDescription model.selectedTransformedDescription ∧
    model.SelectedContentInterpretationBridgeAt ∧
      model.toSelectedContentInterpretationContext.physicallyEquivalent
        model.selectedInitialDescription model.selectedTransformedDescription
          model.regime

theorem nonvacuous_unitary_decoupling_realizes_selected_content_equivalence
    (result : model.NonvacuousUnitarySimilarityDecouplingAt) :
    model.DirectSelectedContentPhysicalEquivalenceAt := by
  rcases result with
    ⟨setup, _suppressionCalculation, _suppressed, _band,
      preservationCalculation, preserved, scope⟩
  rcases setup with
    ⟨_valid, _initialDescription, _transformedDescription, _construction,
      transforms, unitary, _sector, _content⟩
  have isomorphic :
      model.toSelectedContentInterpretationContext.mathematicallyIsomorphic
        model.selectedInitialDescription
          model.selectedTransformedDescription :=
    ⟨rfl, rfl, transforms, unitary⟩
  have physicallyEquivalent :
      model.toSelectedContentInterpretationContext.physicallyEquivalent
        model.selectedInitialDescription model.selectedTransformedDescription
          model.regime :=
    ⟨rfl, rfl, rfl, preservationCalculation, preserved, scope⟩
  exact ⟨isomorphic, fun _ => physicallyEquivalent, physicallyEquivalent⟩

end UnitarySimilarityDecouplingModel

structure UnitarySimilarityDecouplingTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    UnitarySimilarityDecouplingModel
      System Hamiltonian Transformation Sector Content Regime

structure UnitarySimilarityDecouplingWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  world : World
  model :
    UnitarySimilarityDecouplingModel
      System Hamiltonian Transformation Sector Content Regime

inductive UnitarySimilarityDecouplingClaim where
  | selectedUnitarySimilaritySemantics
  | selectedTransformationSetup
  | suppressionCalculation
  | offDiagonalSuppression
  | bandDiagonalInterpretation
  | bandDiagonalHamiltonian
  | contentPreservationCalculation
  | preservedContent
  | qualifiedScope
  | routeApplicable
  | establishedUnitarySimilarityDecoupling
deriving DecidableEq, Repr

structure UnitarySimilarityDecouplingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  theoryUsesUnitarySimilarityModel :
    Theory ->
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime -> Prop
  unitarySimilarityModelRepresentsWorld :
    UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      UnitarySimilarityDecouplingModel
          System Hamiltonian Transformation Sector Content Regime ->
        UnitarySimilarityDecouplingClaim -> Prop
  physicalClaim :
    World ->
      UnitarySimilarityDecouplingModel
          System Hamiltonian Transformation Sector Content Regime ->
        UnitarySimilarityDecouplingClaim -> Prop

structure UnitarySimilarityDecouplingContext
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Transformation : Type uTransformation)
    (Sector : Type uSector)
    (Content : Type uContent)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedInitialHamiltonian : Hamiltonian
  selectedTransformedHamiltonian : Hamiltonian
  selectedTransformation : Transformation
  selectedOffDiagonalSector : Sector
  selectedInvariantContent : Content
  selectedRegime : Regime
  validity : ValidityContext System Regime
  describesAt : Hamiltonian -> System -> Regime -> Prop
  transformationConstructionAppliesAt :
    Transformation -> System -> Regime -> Prop
  transformsAt :
    Transformation -> Hamiltonian -> Hamiltonian -> System -> Regime -> Prop
  unitaryAt : Transformation -> System -> Regime -> Prop
  offDiagonalSectorSelectedAt :
    Sector -> Hamiltonian -> System -> Regime -> Prop
  suppressionCalculatedAt :
    Sector -> Hamiltonian -> Hamiltonian -> Transformation -> System ->
      Regime -> Prop
  offDiagonalSuppressedAt :
    Sector -> Hamiltonian -> System -> Regime -> Prop
  bandDiagonalAt : Hamiltonian -> Sector -> System -> Regime -> Prop
  invariantContentSelectedAt :
    Content -> Hamiltonian -> System -> Regime -> Prop
  contentPreservationCalculatedAt :
    Content -> Hamiltonian -> Hamiltonian -> Transformation -> System ->
      Regime -> Prop
  contentPreservedAt :
    Content -> Hamiltonian -> Hamiltonian -> System -> Regime -> Prop
  scopeQualifiedAt : Transformation -> System -> Regime -> Prop

namespace UnitarySimilarityDecouplingContext

variable
  {System : Type uSystem}
  {Hamiltonian : Type uHamiltonian}
  {Transformation : Type uTransformation}
  {Sector : Type uSector}
  {Content : Type uContent}
  {Regime : Type uRegime}
  (context :
    UnitarySimilarityDecouplingContext
      System Hamiltonian Transformation Sector Content Regime)

def modelAt :
    UnitarySimilarityDecouplingModel
      System Hamiltonian Transformation Sector Content Regime :=
  { system := context.selectedSystem
    initialHamiltonian := context.selectedInitialHamiltonian
    transformedHamiltonian := context.selectedTransformedHamiltonian
    transformation := context.selectedTransformation
    offDiagonalSector := context.selectedOffDiagonalSector
    invariantContent := context.selectedInvariantContent
    regime := context.selectedRegime
    validAt := context.validity.validAt
    describesAt := context.describesAt
    transformationConstructionAppliesAt :=
      context.transformationConstructionAppliesAt
    transformsAt := context.transformsAt
    unitaryAt := context.unitaryAt
    offDiagonalSectorSelectedAt := context.offDiagonalSectorSelectedAt
    suppressionCalculatedAt := context.suppressionCalculatedAt
    offDiagonalSuppressedAt := context.offDiagonalSuppressedAt
    bandDiagonalAt := context.bandDiagonalAt
    invariantContentSelectedAt := context.invariantContentSelectedAt
    contentPreservationCalculatedAt :=
      context.contentPreservationCalculatedAt
    contentPreservedAt := context.contentPreservedAt
    scopeQualifiedAt := context.scopeQualifiedAt }

def SelectedUnitarySimilaritySemanticsAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model = context.modelAt

def TransformationSetupDataAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.TransformationSetup

def SelectedTransformationSetupAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedUnitarySimilaritySemanticsAt model ∧
    context.TransformationSetupDataAt model

def SuppressionCalculationAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedTransformationSetupAt model ->
    model.suppressionCalculatedAt model.offDiagonalSector
        model.initialHamiltonian model.transformedHamiltonian
        model.transformation model.system model.regime ∧
      model.offDiagonalSuppressedAt model.offDiagonalSector
        model.transformedHamiltonian model.system model.regime

def OffDiagonalSuppressionAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.offDiagonalSuppressedAt model.offDiagonalSector
    model.transformedHamiltonian model.system model.regime

def BandDiagonalInterpretationAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.offDiagonalSuppressedAt model.offDiagonalSector
      model.transformedHamiltonian model.system model.regime ->
    model.bandDiagonalAt model.transformedHamiltonian
      model.offDiagonalSector model.system model.regime

def BandDiagonalHamiltonianAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.bandDiagonalAt model.transformedHamiltonian
    model.offDiagonalSector model.system model.regime

def ContentPreservationCalculationAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedTransformationSetupAt model ->
    model.contentPreservationCalculatedAt model.invariantContent
        model.initialHamiltonian model.transformedHamiltonian
        model.transformation model.system model.regime ∧
      model.contentPreservedAt model.invariantContent model.initialHamiltonian
        model.transformedHamiltonian model.system model.regime

def PreservedContentAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.contentPreservedAt model.invariantContent model.initialHamiltonian
    model.transformedHamiltonian model.system model.regime

def QualifiedScopeAt
    (_context :
      UnitarySimilarityDecouplingContext
        System Hamiltonian Transformation Sector Content Regime)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  model.scopeQualifiedAt model.transformation model.system model.regime

/--
The exact pre-output setup shared by the two source adapters. It selects a
realized unitary transformation setup and retains the paper's qualified scope,
but assumes no suppression calculation, band interpretation, preservation
calculation, or decoupling output.
-/
def SelectedQualifiedTransformationSetupAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedTransformationSetupAt model ∧
    context.QualifiedScopeAt model

def UnitarySimilarityDecouplingRouteApplicableAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedTransformationSetupAt model ∧
    context.SuppressionCalculationAt model ∧
      context.BandDiagonalInterpretationAt model ∧
        context.ContentPreservationCalculationAt model ∧
          context.QualifiedScopeAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, realized unitary-transformation setup, suppression
calculation, band interpretation, content-preservation calculation, and
qualified paper scope. The projection is confined to the selected sector and
selected content; it says nothing about omitted sectors or induced many-body
operators.
-/
def toStructuralExplanationContext
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) :
    StructuralExplanationContext
      (UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
      (UnitaryDecouplingStructuralConstraint
        System Hamiltonian Transformation Sector Content Regime)
      (QualifiedBandDecouplingPhenomenon
        System Hamiltonian Transformation Sector Content Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedUnitaryDecouplingStructuralConstraint ∧
        regime = model.regime ∧
          context.UnitarySimilarityDecouplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedQualifiedBandDecouplingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedQualifiedBandDecouplingPhenomenonAt

/--
The complete selected unitary-similarity route structurally explains its
qualified band decoupling with preserved selected content.
-/
def RouteStructuralUnitaryBandDecouplingExplanationAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedQualifiedBandDecouplingPhenomenon model.regime

/--
Source-sensitive structural semantics. Satisfaction requires an independently
realized typed paper derivation as well as the complete shared route.
-/
def toSourceStructuralExplanationContext
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
      (UnitaryDecouplingSourceConstraint
        System Hamiltonian Transformation Sector Content Regime Derivation)
      (QualifiedBandDecouplingPhenomenon
        System Hamiltonian Transformation Sector Content Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedUnitaryDecouplingSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.UnitarySimilarityDecouplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedQualifiedBandDecouplingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedQualifiedBandDecouplingPhenomenonAt

/-- Source-sensitive explanation of selected unitary band decoupling. -/
def DirectSourceStructuralUnitaryBandDecouplingExplanationAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedQualifiedBandDecouplingPhenomenon model.regime

def EstablishedUnitarySimilarityDecouplingAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.SelectedUnitarySimilaritySemanticsAt model ∧
    model.NonvacuousUnitarySimilarityDecouplingAt

def SharedClaimHoldsAt
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) :
    UnitarySimilarityDecouplingClaim -> Prop
  | .selectedUnitarySimilaritySemantics =>
      context.SelectedUnitarySimilaritySemanticsAt model
  | .selectedTransformationSetup => context.SelectedTransformationSetupAt model
  | .suppressionCalculation => context.SuppressionCalculationAt model
  | .offDiagonalSuppression => context.OffDiagonalSuppressionAt model
  | .bandDiagonalInterpretation => context.BandDiagonalInterpretationAt model
  | .bandDiagonalHamiltonian => context.BandDiagonalHamiltonianAt model
  | .contentPreservationCalculation =>
      context.ContentPreservationCalculationAt model
  | .preservedContent => context.PreservedContentAt model
  | .qualifiedScope => context.QualifiedScopeAt model
  | .routeApplicable =>
      context.UnitarySimilarityDecouplingRouteApplicableAt model
  | .establishedUnitarySimilarityDecoupling =>
      context.EstablishedUnitarySimilarityDecouplingAt model

def unitarySimilarityTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) :
    UnitarySimilarityDecouplingTheory
      Theory System Hamiltonian Transformation Sector Content Regime :=
  ⟨theory, model⟩

def unitarySimilarityWorldAt
    {World : Type uWorld} (world : World)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) :
    UnitarySimilarityDecouplingWorld
      World System Hamiltonian Transformation Sector Content Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime) :
    TheoryModelContext
      (UnitarySimilarityDecouplingWorld
        World System Hamiltonian Transformation Sector Content Regime)
      (UnitarySimilarityDecouplingTheory
        Theory System Hamiltonian Transformation Sector Content Regime)
      (UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
      UnitarySimilarityDecouplingClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedQualifiedTransformationSetupAt model ∧
        interpretation.theoryUsesUnitarySimilarityModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedQualifiedTransformationSetupAt model ∧
        interpretation.unitarySimilarityModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesUnitarySimilarityModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.unitarySimilarityModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime)
    (theory : Theory) (world : World)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  let theoryUse := unitarySimilarityTheoryAt theory model
  let representedWorld := unitarySimilarityWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedUnitarySimilarityDecouplingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime)
    (theory : Theory) (world : World)
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime) : Prop :=
  context.EstablishedUnitarySimilarityDecouplingAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_unitary_similarity_route_applicable
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (setup : context.SelectedTransformationSetupAt model)
    (suppression : context.SuppressionCalculationAt model)
    (bandInterpretation : context.BandDiagonalInterpretationAt model)
    (preservation : context.ContentPreservationCalculationAt model)
    (scope : context.QualifiedScopeAt model) :
    context.UnitarySimilarityDecouplingRouteApplicableAt model :=
  ⟨setup, suppression, bandInterpretation, preservation, scope⟩

/--
The source-ordered route performs suppression, applies the band
interpretation, and separately checks selected-content preservation. It does
not consume the output-led established or nonvacuous endpoint.
-/
theorem applicable_route_establishes_selected_qualified_band_decoupling_phenomenon
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (applicable :
      context.UnitarySimilarityDecouplingRouteApplicableAt model) :
    model.SelectedQualifiedBandDecouplingPhenomenonAt := by
  rcases applicable with
    ⟨setup, suppressionCalculation, bandInterpretation,
      preservationCalculation, scope⟩
  have suppression := suppressionCalculation setup
  have band := bandInterpretation suppression.2
  have preservation := preservationCalculation setup
  exact ⟨suppression.2, band, preservation.2, scope⟩

/--
The exact unitary-similarity route is a satisfied structural constraint that
necessitates the selected qualified band-decoupling phenomenon.
-/
theorem applicable_route_realizes_structural_unitary_band_decoupling_explanation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (applicable :
      context.UnitarySimilarityDecouplingRouteApplicableAt model) :
    context.RouteStructuralUnitaryBandDecouplingExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedUnitaryDecouplingStructuralConstraint
        model.selectedQualifiedBandDecouplingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_qualified_band_decoupling_phenomenon
            candidateRoute⟩

/--
A realized paper-local derivation and complete shared route structurally
explain the selected decoupling phenomenon without a terminal endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_unitary_band_decoupling_explanation
    (model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.UnitarySimilarityDecouplingRouteApplicableAt model) :
    context.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedUnitaryDecouplingSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedQualifiedBandDecouplingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        _sourceRealized, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_qualified_band_decoupling_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation entails its selected phenomenon. -/
theorem source_structural_unitary_band_decoupling_explanation_entails_phenomenon
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
        model sourceDerivation derivationObtains) :
    model.SelectedQualifiedBandDecouplingPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model model.selectedQualifiedBandDecouplingPhenomenon model.regime
        explanation
  exact obtains.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_unitary_band_decoupling_explanation_exposes_derivation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary qualified
band-decoupling explanation. The selected route and bounded phenomenon remain
fixed; only the independently realized source derivation is discarded.
-/
theorem
    source_structural_unitary_band_decoupling_explanation_entails_ordinary_explanation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralUnitaryBandDecouplingExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_unitary_band_decoupling_explanation
        satisfied.2.2.2.2

/-- Structural explanation entails the exact selected decoupling phenomenon. -/
theorem structural_unitary_band_decoupling_explanation_entails_phenomenon
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (explanation :
      context.RouteStructuralUnitaryBandDecouplingExplanationAt model) :
    model.SelectedQualifiedBandDecouplingPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedQualifiedBandDecouplingPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_unitary_similarity_decoupling
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (applicable :
      context.UnitarySimilarityDecouplingRouteApplicableAt model) :
    context.EstablishedUnitarySimilarityDecouplingAt model := by
  rcases applicable with
    ⟨setup, suppressionCalculation, bandInterpretation,
      preservationCalculation, scope⟩
  have suppression := suppressionCalculation setup
  have band := bandInterpretation suppression.2
  have preservation := preservationCalculation setup
  exact
    ⟨setup.1, setup.2, suppression.1, suppression.2, band,
      preservation.1, preservation.2, scope⟩

theorem established_unitary_similarity_decoupling_iff_selected_nonvacuous
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime} :
    context.EstablishedUnitarySimilarityDecouplingAt model ↔
      context.SelectedUnitarySimilaritySemanticsAt model ∧
        model.NonvacuousUnitarySimilarityDecouplingAt :=
  Iff.rfl

/--
An established selected-channel route projects to its direct model-native
result without importing the context's equality certificate or strengthening
the qualified paper scope.
-/
theorem
    established_unitary_similarity_decoupling_exhibits_nonvacuous_unitary_similarity_decoupling
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established :
      context.EstablishedUnitarySimilarityDecouplingAt model) :
    model.NonvacuousUnitarySimilarityDecouplingAt :=
  established.2

/--
An established shared route also realizes the interpretation-level conclusion
for the actual unitary pair and its selected preserved content.
-/
theorem
    established_unitary_decoupling_realizes_selected_content_equivalence
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established :
      context.EstablishedUnitarySimilarityDecouplingAt model) :
    model.DirectSelectedContentPhysicalEquivalenceAt :=
  model.nonvacuous_unitary_decoupling_realizes_selected_content_equivalence
    established.2

theorem established_unitary_similarity_decoupling_exposes_selected_semantics
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.SelectedUnitarySimilaritySemanticsAt model :=
  established.1

theorem established_unitary_similarity_decoupling_exposes_qualified_setup
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.SelectedQualifiedTransformationSetupAt model :=
  ⟨⟨established.1, established.2.1⟩,
    established.2.2.2.2.2.2.2⟩

theorem established_unitary_similarity_decoupling_exposes_suppression_calculation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.SuppressionCalculationAt model :=
  fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_unitary_similarity_decoupling_exposes_band_interpretation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.BandDiagonalInterpretationAt model :=
  fun _suppressed => established.2.2.2.2.1

theorem established_unitary_similarity_decoupling_exposes_preservation_calculation
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.ContentPreservationCalculationAt model :=
  fun _setup =>
    ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩

theorem established_unitary_similarity_decoupling_exposes_complete_route
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.UnitarySimilarityDecouplingRouteApplicableAt model :=
  ⟨(context
      |>.established_unitary_similarity_decoupling_exposes_qualified_setup
        established).1,
    context
      |>.established_unitary_similarity_decoupling_exposes_suppression_calculation
        established,
    context
      |>.established_unitary_similarity_decoupling_exposes_band_interpretation
        established,
    context
      |>.established_unitary_similarity_decoupling_exposes_preservation_calculation
        established,
    (context
      |>.established_unitary_similarity_decoupling_exposes_qualified_setup
        established).2⟩

theorem established_unitary_similarity_decoupling_exposes_outputs
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    context.OffDiagonalSuppressionAt model ∧
      context.BandDiagonalHamiltonianAt model ∧
        context.PreservedContentAt model :=
  ⟨established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.2.1⟩

theorem established_unitary_similarity_decoupling_realizes_every_shared_claim
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have qualifiedSetup :=
    context
      |>.established_unitary_similarity_decoupling_exposes_qualified_setup
        established
  have suppressionCalculation :=
    context
      |>.established_unitary_similarity_decoupling_exposes_suppression_calculation
        established
  have bandInterpretation :=
    context
      |>.established_unitary_similarity_decoupling_exposes_band_interpretation
        established
  have preservationCalculation :=
    context
      |>.established_unitary_similarity_decoupling_exposes_preservation_calculation
        established
  have route :=
    context
      |>.established_unitary_similarity_decoupling_exposes_complete_route
        established
  intro claim
  cases claim with
  | selectedUnitarySimilaritySemantics => exact established.1
  | selectedTransformationSetup => exact qualifiedSetup.1
  | suppressionCalculation => exact suppressionCalculation
  | offDiagonalSuppression => exact established.2.2.2.1
  | bandDiagonalInterpretation => exact bandInterpretation
  | bandDiagonalHamiltonian => exact established.2.2.2.2.1
  | contentPreservationCalculation => exact preservationCalculation
  | preservedContent => exact established.2.2.2.2.2.2.1
  | qualifiedScope => exact qualifiedSetup.2
  | routeApplicable => exact route
  | establishedUnitarySimilarityDecoupling => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime)
    {theory : Theory} {world : World}
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (selectedSetup : context.SelectedQualifiedTransformationSetupAt model)
    (theoryUse :
      interpretation.theoryUsesUnitarySimilarityModel theory model)
    (worldRepresentation :
      interpretation.unitarySimilarityModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (unitarySimilarityTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (unitarySimilarityWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_qualified_transformation_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime}
    {theory : Theory} {world : World}
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedQualifiedTransformationSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime)
    {theory : Theory} {world : World}
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (established : context.EstablishedUnitarySimilarityDecouplingAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedUnitarySimilarityDecouplingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_unitary_similarity_decoupling_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      UnitarySimilarityDecouplingInterpretation
        Theory World System Hamiltonian Transformation Sector Content Regime)
    {theory : Theory} {world : World}
    {model :
      UnitarySimilarityDecouplingModel
        System Hamiltonian Transformation Sector Content Regime}
    (grounded :
      context.TheoryModelGroundedUnitarySimilarityDecouplingAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (unitarySimilarityTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (unitarySimilarityWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context
      |>.established_unitary_similarity_decoupling_realizes_every_shared_claim
        grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def completedContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialHamiltonian := ()
  selectedTransformedHamiltonian := ()
  selectedTransformation := ()
  selectedOffDiagonalSector := ()
  selectedInvariantContent := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  describesAt := fun _ _ _ => True
  transformationConstructionAppliesAt := fun _ _ _ => True
  transformsAt := fun _ _ _ _ _ => True
  unitaryAt := fun _ _ _ => True
  offDiagonalSectorSelectedAt := fun _ _ _ _ => True
  suppressionCalculatedAt := fun _ _ _ _ _ _ => True
  offDiagonalSuppressedAt := fun _ _ _ _ => True
  bandDiagonalAt := fun _ _ _ _ => True
  invariantContentSelectedAt := fun _ _ _ _ => True
  contentPreservationCalculatedAt := fun _ _ _ _ _ _ => True
  contentPreservedAt := fun _ _ _ _ _ => True
  scopeQualifiedAt := fun _ _ _ => True

def completedModel := completedContext.modelAt

def unitaryWithoutSuppressionContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      suppressionCalculatedAt := fun _ _ _ _ _ _ => False
      offDiagonalSuppressedAt := fun _ _ _ _ => False }

def unitaryWithoutSuppressionModel :=
  unitaryWithoutSuppressionContext.modelAt

/--
An actual selected unitary transformation setup does not calculate or exhibit
off-diagonal suppression. This finite model keeps the complete qualified
transformation setup while deleting only the suppression stage.
-/
theorem unitarity_does_not_supply_off_diagonal_suppression :
    unitaryWithoutSuppressionContext.SelectedQualifiedTransformationSetupAt
        unitaryWithoutSuppressionModel ∧
      unitaryWithoutSuppressionModel.unitaryAt
          unitaryWithoutSuppressionModel.transformation
          unitaryWithoutSuppressionModel.system
          unitaryWithoutSuppressionModel.regime ∧
        ¬unitaryWithoutSuppressionContext.OffDiagonalSuppressionAt
            unitaryWithoutSuppressionModel ∧
          ¬unitaryWithoutSuppressionContext.UnitarySimilarityDecouplingRouteApplicableAt
              unitaryWithoutSuppressionModel ∧
            ¬unitaryWithoutSuppressionContext.EstablishedUnitarySimilarityDecouplingAt
              unitaryWithoutSuppressionModel := by
  have setup :
      unitaryWithoutSuppressionContext.SelectedQualifiedTransformationSetupAt
        unitaryWithoutSuppressionModel := by
    simp [SelectedQualifiedTransformationSetupAt,
      SelectedTransformationSetupAt, SelectedUnitarySimilaritySemanticsAt,
      TransformationSetupDataAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      QualifiedScopeAt, unitaryWithoutSuppressionModel,
      unitaryWithoutSuppressionContext, completedContext, modelAt]
  have unitary :
      unitaryWithoutSuppressionModel.unitaryAt
        unitaryWithoutSuppressionModel.transformation
        unitaryWithoutSuppressionModel.system
        unitaryWithoutSuppressionModel.regime := by
    trivial
  have noSuppression :
      ¬unitaryWithoutSuppressionContext.OffDiagonalSuppressionAt
        unitaryWithoutSuppressionModel := by
    intro suppressed
    exact suppressed
  have noRoute :
      ¬unitaryWithoutSuppressionContext.UnitarySimilarityDecouplingRouteApplicableAt
        unitaryWithoutSuppressionModel := by
    intro route
    exact noSuppression (route.2.1 route.1).2
  refine ⟨setup, unitary, noSuppression, noRoute, ?_⟩
  intro established
  exact noRoute
    (unitaryWithoutSuppressionContext
      |>.established_unitary_similarity_decoupling_exposes_complete_route
        established)

def suppressedWithoutInterpretationContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      bandDiagonalAt := fun _ _ _ _ => False }

def suppressedWithoutInterpretationModel :=
  suppressedWithoutInterpretationContext.modelAt

/--
A selected-sector suppression calculation and output do not supply the
separate bridge to a band-diagonal Hamiltonian. The model keeps suppression
true while making only the band interpretation false.
-/
theorem suppression_does_not_supply_a_band_diagonal_interpretation :
    suppressedWithoutInterpretationContext.SelectedQualifiedTransformationSetupAt
        suppressedWithoutInterpretationModel ∧
      suppressedWithoutInterpretationContext.SuppressionCalculationAt
          suppressedWithoutInterpretationModel ∧
        suppressedWithoutInterpretationContext.OffDiagonalSuppressionAt
            suppressedWithoutInterpretationModel ∧
          ¬suppressedWithoutInterpretationContext.BandDiagonalInterpretationAt
              suppressedWithoutInterpretationModel ∧
            ¬suppressedWithoutInterpretationContext.UnitarySimilarityDecouplingRouteApplicableAt
                suppressedWithoutInterpretationModel ∧
              ¬suppressedWithoutInterpretationContext.EstablishedUnitarySimilarityDecouplingAt
                suppressedWithoutInterpretationModel := by
  have setup :
      suppressedWithoutInterpretationContext.SelectedQualifiedTransformationSetupAt
        suppressedWithoutInterpretationModel := by
    simp [SelectedQualifiedTransformationSetupAt,
      SelectedTransformationSetupAt, SelectedUnitarySimilaritySemanticsAt,
      TransformationSetupDataAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      QualifiedScopeAt, suppressedWithoutInterpretationModel,
      suppressedWithoutInterpretationContext, completedContext, modelAt]
  have suppression :
      suppressedWithoutInterpretationContext.SuppressionCalculationAt
        suppressedWithoutInterpretationModel := by
    intro _setup
    exact ⟨trivial, trivial⟩
  have suppressed :
      suppressedWithoutInterpretationContext.OffDiagonalSuppressionAt
        suppressedWithoutInterpretationModel := by
    trivial
  have noInterpretation :
      ¬suppressedWithoutInterpretationContext.BandDiagonalInterpretationAt
        suppressedWithoutInterpretationModel := by
    intro interpretation
    exact interpretation suppressed
  have noRoute :
      ¬suppressedWithoutInterpretationContext.UnitarySimilarityDecouplingRouteApplicableAt
        suppressedWithoutInterpretationModel := by
    intro route
    exact noInterpretation route.2.2.1
  refine ⟨setup, suppression, suppressed, noInterpretation, noRoute, ?_⟩
  intro established
  exact noRoute
    (suppressedWithoutInterpretationContext
      |>.established_unitary_similarity_decoupling_exposes_complete_route
        established)

def bandDiagonalWithoutPreservationContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      contentPreservationCalculatedAt := fun _ _ _ _ _ _ => False
      contentPreservedAt := fun _ _ _ _ _ => False }

def bandDiagonalWithoutPreservationModel :=
  bandDiagonalWithoutPreservationContext.modelAt

/--
A complete selected suppression and band-interpretation stage does not
preserve the selected physical content. This finite model keeps the
band-diagonal Hamiltonian while deleting only the preservation calculation and
output.
-/
theorem band_diagonalization_does_not_supply_content_preservation :
    bandDiagonalWithoutPreservationContext.SelectedQualifiedTransformationSetupAt
        bandDiagonalWithoutPreservationModel ∧
      bandDiagonalWithoutPreservationContext.SuppressionCalculationAt
          bandDiagonalWithoutPreservationModel ∧
        bandDiagonalWithoutPreservationContext.BandDiagonalInterpretationAt
            bandDiagonalWithoutPreservationModel ∧
          bandDiagonalWithoutPreservationContext.BandDiagonalHamiltonianAt
              bandDiagonalWithoutPreservationModel ∧
            ¬bandDiagonalWithoutPreservationContext.PreservedContentAt
                bandDiagonalWithoutPreservationModel ∧
              ¬bandDiagonalWithoutPreservationContext.ContentPreservationCalculationAt
                  bandDiagonalWithoutPreservationModel ∧
                ¬bandDiagonalWithoutPreservationContext.UnitarySimilarityDecouplingRouteApplicableAt
                    bandDiagonalWithoutPreservationModel ∧
                  ¬bandDiagonalWithoutPreservationContext.EstablishedUnitarySimilarityDecouplingAt
                    bandDiagonalWithoutPreservationModel := by
  have setup :
      bandDiagonalWithoutPreservationContext.SelectedQualifiedTransformationSetupAt
        bandDiagonalWithoutPreservationModel := by
    simp [SelectedQualifiedTransformationSetupAt,
      SelectedTransformationSetupAt, SelectedUnitarySimilaritySemanticsAt,
      TransformationSetupDataAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      QualifiedScopeAt, bandDiagonalWithoutPreservationModel,
      bandDiagonalWithoutPreservationContext, completedContext, modelAt]
  have suppression :
      bandDiagonalWithoutPreservationContext.SuppressionCalculationAt
        bandDiagonalWithoutPreservationModel := by
    intro _setup
    exact ⟨trivial, trivial⟩
  have interpretation :
      bandDiagonalWithoutPreservationContext.BandDiagonalInterpretationAt
        bandDiagonalWithoutPreservationModel := by
    intro _suppressed
    trivial
  have band :
      bandDiagonalWithoutPreservationContext.BandDiagonalHamiltonianAt
        bandDiagonalWithoutPreservationModel := by
    trivial
  have noPreserved :
      ¬bandDiagonalWithoutPreservationContext.PreservedContentAt
        bandDiagonalWithoutPreservationModel := by
    intro preserved
    exact preserved
  have noPreservationCalculation :
      ¬bandDiagonalWithoutPreservationContext.ContentPreservationCalculationAt
        bandDiagonalWithoutPreservationModel := by
    intro calculation
    exact (calculation setup.1).1
  have noRoute :
      ¬bandDiagonalWithoutPreservationContext.UnitarySimilarityDecouplingRouteApplicableAt
        bandDiagonalWithoutPreservationModel := by
    intro route
    exact noPreservationCalculation route.2.2.2.1
  refine
    ⟨setup, suppression, interpretation, band, noPreserved,
      noPreservationCalculation, noRoute, ?_⟩
  intro established
  exact noRoute
    (bandDiagonalWithoutPreservationContext
      |>.established_unitary_similarity_decoupling_exposes_complete_route
        established)

def completedResult :
    completedContext.EstablishedUnitarySimilarityDecouplingAt
      completedModel :=
  completedContext.applicable_route_establishes_unitary_similarity_decoupling
    (by
      simp [UnitarySimilarityDecouplingRouteApplicableAt,
        SelectedTransformationSetupAt, SelectedUnitarySimilaritySemanticsAt,
        TransformationSetupDataAt,
        UnitarySimilarityDecouplingModel.TransformationSetup,
        SuppressionCalculationAt,
        BandDiagonalInterpretationAt, ContentPreservationCalculationAt,
        QualifiedScopeAt, completedModel, completedContext, modelAt])

theorem
    completed_result_exhibits_nonvacuous_unitary_similarity_decoupling :
    completedModel.NonvacuousUnitarySimilarityDecouplingAt :=
  completedContext
    |>.established_unitary_similarity_decoupling_exhibits_nonvacuous_unitary_similarity_decoupling
      completedResult

/--
Established outputs, a reconstructed complete route, and the full selected
phenomenon do not reconstruct an independent paper-local derivation.
-/
theorem
    completed_outputs_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedUnitarySimilarityDecouplingAt
        completedModel ∧
      ((completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedQualifiedBandDecouplingPhenomenon
            completedModel.regime) ∧
        completedContext.UnitarySimilarityDecouplingRouteApplicableAt
            completedModel ∧
          ¬(completedContext
            |>.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  have route :
      completedContext.UnitarySimilarityDecouplingRouteApplicableAt
        completedModel :=
    completedContext
      |>.established_unitary_similarity_decoupling_exposes_complete_route
        completedResult
  have phenomenonAt :
      completedModel.SelectedQualifiedBandDecouplingPhenomenonAt :=
    completedContext
      |>.applicable_route_establishes_selected_qualified_band_decoupling_phenomenon
        route
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedQualifiedBandDecouplingPhenomenon
            completedModel.regime :=
    ⟨rfl, rfl, rfl, phenomenonAt⟩
  have noExplanation :
      ¬(completedContext
        |>.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
          completedModel () (fun _ : Unit => False)) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.1
  exact ⟨completedResult, phenomenon, route, noExplanation⟩

def rejectingInterpretation :
    UnitarySimilarityDecouplingInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesUnitarySimilarityModel := fun _ _ => False
  unitarySimilarityModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completedContext.EstablishedUnitarySimilarityDecouplingAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  have rejected := grounding.1.1
  simp [toTheoryModelContext, rejectingInterpretation,
    unitarySimilarityTheoryAt] at rejected

def groundingWithoutRouteContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      suppressionCalculatedAt := fun _ _ _ _ _ _ => False
      offDiagonalSuppressedAt := fun _ _ _ _ => False
      bandDiagonalAt := fun _ _ _ _ => False
      contentPreservationCalculatedAt := fun _ _ _ _ _ _ => False
      contentPreservedAt := fun _ _ _ _ _ => False }

def groundingWithoutRouteModel := groundingWithoutRouteContext.modelAt

def acceptingInterpretation :
    UnitarySimilarityDecouplingInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesUnitarySimilarityModel := fun _ _ => True
  unitarySimilarityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      acceptingInterpretation () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    acceptingInterpretation
      (by
        simp [SelectedQualifiedTransformationSetupAt,
          SelectedTransformationSetupAt, SelectedUnitarySimilaritySemanticsAt,
          TransformationSetupDataAt,
          UnitarySimilarityDecouplingModel.TransformationSetup,
          QualifiedScopeAt, groundingWithoutRouteModel,
          groundingWithoutRouteContext, completedContext, modelAt])
      trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_the_technical_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext
        |>.UnitarySimilarityDecouplingRouteApplicableAt
          groundingWithoutRouteModel) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.1 route.1).1

theorem
    grounding_without_technical_route_does_not_exhibit_nonvacuous_unitary_similarity_decoupling :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteModel.NonvacuousUnitarySimilarityDecouplingAt := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro direct
  exact direct.2.1

/--
An actual selected unitary pair is not enough for physical equivalence when
the selected-content preservation calculation and output are absent.
-/
theorem
    selected_unitary_isomorphism_without_preservation_is_not_physical_equivalence :
    (groundingWithoutRouteModel.toSelectedContentInterpretationContext
      |>.mathematicallyIsomorphic
        groundingWithoutRouteModel.selectedInitialDescription
        groundingWithoutRouteModel.selectedTransformedDescription) ∧
      ¬(groundingWithoutRouteModel.toSelectedContentInterpretationContext
        |>.physicallyEquivalent
          groundingWithoutRouteModel.selectedInitialDescription
          groundingWithoutRouteModel.selectedTransformedDescription ()) ∧
        ¬groundingWithoutRouteModel.DirectSelectedContentPhysicalEquivalenceAt := by
  have isomorphic :
      groundingWithoutRouteModel.toSelectedContentInterpretationContext
        |>.mathematicallyIsomorphic
          groundingWithoutRouteModel.selectedInitialDescription
          groundingWithoutRouteModel.selectedTransformedDescription :=
    ⟨rfl, rfl, trivial, trivial⟩
  have notPhysical :
      ¬(groundingWithoutRouteModel.toSelectedContentInterpretationContext
        |>.physicallyEquivalent
          groundingWithoutRouteModel.selectedInitialDescription
          groundingWithoutRouteModel.selectedTransformedDescription ()) := by
    intro physical
    exact physical.2.2.2.1
  exact ⟨isomorphic, notPhysical, fun direct => notPhysical direct.2.2⟩

/--
A preservation output can be stipulated while the selected pair is not
unitary.
-/
def preservationWithoutUnitarityContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      unitaryAt := fun _ _ _ => False }

def preservationWithoutUnitarityModel :=
  preservationWithoutUnitarityContext.modelAt

/--
Selected-content preservation alone does not reconstruct the mathematical
unitary equivalence required by the direct interpretation-level result.
-/
theorem
    selected_preservation_without_unitarity_is_not_selected_equivalence :
    (preservationWithoutUnitarityModel.toSelectedContentInterpretationContext
      |>.physicallyEquivalent
        preservationWithoutUnitarityModel.selectedInitialDescription
        preservationWithoutUnitarityModel.selectedTransformedDescription ()) ∧
      ¬(preservationWithoutUnitarityModel.toSelectedContentInterpretationContext
        |>.mathematicallyIsomorphic
          preservationWithoutUnitarityModel.selectedInitialDescription
          preservationWithoutUnitarityModel.selectedTransformedDescription) ∧
        ¬preservationWithoutUnitarityModel.DirectSelectedContentPhysicalEquivalenceAt := by
  have physical :
      preservationWithoutUnitarityModel.toSelectedContentInterpretationContext
        |>.physicallyEquivalent
          preservationWithoutUnitarityModel.selectedInitialDescription
          preservationWithoutUnitarityModel.selectedTransformedDescription () :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  have notIsomorphic :
      ¬(preservationWithoutUnitarityModel.toSelectedContentInterpretationContext
        |>.mathematicallyIsomorphic
          preservationWithoutUnitarityModel.selectedInitialDescription
          preservationWithoutUnitarityModel.selectedTransformedDescription) := by
    intro isomorphic
    exact isomorphic.2.2.2
  exact ⟨physical, notIsomorphic, fun direct => notIsomorphic direct.1⟩

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      acceptingInterpretation.theoryClaim
          () groundingWithoutRouteModel claim ∧
        acceptingInterpretation.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬(groundingWithoutRouteContext
        |>.UnitarySimilarityDecouplingRouteApplicableAt
          groundingWithoutRouteModel) := by
  refine ⟨fun _ => ⟨trivial, trivial⟩, ?_⟩
  exact theory_model_grounding_does_not_supply_the_technical_route.2

def absentQualifiedSetupContext :
    UnitarySimilarityDecouplingContext Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      validity := { validAt := fun _ _ => False } }

def absentQualifiedSetupModel := absentQualifiedSetupContext.modelAt

/-- Exact model selection cannot replace a realized transformation setup. -/
theorem exact_selection_without_qualified_transformation_setup_cannot_ground :
    absentQualifiedSetupContext.SelectedUnitarySimilaritySemanticsAt
        absentQualifiedSetupModel ∧
      ¬absentQualifiedSetupContext.SelectedQualifiedTransformationSetupAt
        absentQualifiedSetupModel ∧
      ¬absentQualifiedSetupContext.TheoryModelGroundingAt
        acceptingInterpretation () () absentQualifiedSetupModel := by
  have absent :
      ¬absentQualifiedSetupContext.SelectedQualifiedTransformationSetupAt
        absentQualifiedSetupModel := by
    simp [SelectedQualifiedTransformationSetupAt,
      SelectedTransformationSetupAt, TransformationSetupDataAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      absentQualifiedSetupModel, absentQualifiedSetupContext,
      completedContext, modelAt]
  refine ⟨rfl, absent, ?_⟩
  intro grounding
  exact absent
    (absentQualifiedSetupContext
      |>.theory_model_grounding_exposes_qualified_transformation_setup
        grounding)

def transformationActivityContext :
    UnitarySimilarityDecouplingContext Unit Unit Bool Unit Unit Unit where
  selectedSystem := ()
  selectedInitialHamiltonian := ()
  selectedTransformedHamiltonian := ()
  selectedTransformation := false
  selectedOffDiagonalSector := ()
  selectedInvariantContent := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  describesAt := fun _ _ _ => True
  transformationConstructionAppliesAt :=
    fun transformation _ _ => transformation = false
  transformsAt := fun _ _ _ _ _ => True
  unitaryAt := fun _ _ _ => True
  offDiagonalSectorSelectedAt := fun _ _ _ _ => True
  suppressionCalculatedAt := fun _ _ _ _ _ _ => True
  offDiagonalSuppressedAt := fun _ _ _ _ => True
  bandDiagonalAt := fun _ _ _ _ => True
  invariantContentSelectedAt := fun _ _ _ _ => True
  contentPreservationCalculatedAt := fun _ _ _ _ _ _ => True
  contentPreservedAt := fun _ _ _ _ _ => True
  scopeQualifiedAt := fun transformation _ _ => transformation = false

def transformationActivityModel := transformationActivityContext.modelAt

def changedTransformationModel :
    UnitarySimilarityDecouplingModel Unit Unit Bool Unit Unit Unit :=
  { transformationActivityModel with transformation := true }

theorem selected_transformation_construction_is_semantically_active :
    transformationActivityContext.TransformationSetupDataAt
        transformationActivityModel ∧
      transformationActivityContext.QualifiedScopeAt
        transformationActivityModel ∧
        ¬transformationActivityContext.TransformationSetupDataAt
          changedTransformationModel ∧
          ¬transformationActivityContext.QualifiedScopeAt
            changedTransformationModel := by
  simp [TransformationSetupDataAt,
    UnitarySimilarityDecouplingModel.TransformationSetup, QualifiedScopeAt,
    transformationActivityModel, changedTransformationModel,
    transformationActivityContext, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    UnitarySimilarityDecouplingContext Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedInitialHamiltonian := false
  selectedTransformedHamiltonian := false
  selectedTransformation := false
  selectedOffDiagonalSector := false
  selectedInvariantContent := false
  selectedRegime := false
  validity :=
    { validAt := fun system regime => system = false ∧ regime = false }
  describesAt :=
    fun hamiltonian system regime =>
      hamiltonian = false ∧ system = false ∧ regime = false
  transformationConstructionAppliesAt :=
    fun transformation system regime =>
      transformation = false ∧ system = false ∧ regime = false
  transformsAt :=
    fun transformation initial transformed system regime =>
      transformation = false ∧ initial = false ∧ transformed = false ∧
        system = false ∧ regime = false
  unitaryAt :=
    fun transformation system regime =>
      transformation = false ∧ system = false ∧ regime = false
  offDiagonalSectorSelectedAt :=
    fun sector initial system regime =>
      sector = false ∧ initial = false ∧ system = false ∧ regime = false
  suppressionCalculatedAt :=
    fun sector initial transformed transformation system regime =>
      sector = false ∧ initial = false ∧ transformed = false ∧
        transformation = false ∧ system = false ∧ regime = false
  offDiagonalSuppressedAt :=
    fun sector transformed system regime =>
      sector = false ∧ transformed = false ∧ system = false ∧
        regime = false
  bandDiagonalAt :=
    fun transformed sector system regime =>
      transformed = false ∧ sector = false ∧ system = false ∧
        regime = false
  invariantContentSelectedAt :=
    fun content initial system regime =>
      content = false ∧ initial = false ∧ system = false ∧ regime = false
  contentPreservationCalculatedAt :=
    fun content initial transformed transformation system regime =>
      content = false ∧ initial = false ∧ transformed = false ∧
        transformation = false ∧ system = false ∧ regime = false
  contentPreservedAt :=
    fun content initial transformed system regime =>
      content = false ∧ initial = false ∧ transformed = false ∧
        system = false ∧ regime = false
  scopeQualifiedAt :=
    fun transformation system regime =>
      transformation = false ∧ system = false ∧ regime = false

def sensitivityModel := sensitivityContext.modelAt

inductive IndexMutation where
  | system
  | initialHamiltonian
  | transformedHamiltonian
  | transformation
  | offDiagonalSector
  | invariantContent
  | regime
deriving DecidableEq, Repr

def mutateIndex : IndexMutation ->
    UnitarySimilarityDecouplingModel Bool Bool Bool Bool Bool Bool
  | .system => { sensitivityModel with system := true }
  | .initialHamiltonian =>
      { sensitivityModel with initialHamiltonian := true }
  | .transformedHamiltonian =>
      { sensitivityModel with transformedHamiltonian := true }
  | .transformation => { sensitivityModel with transformation := true }
  | .offDiagonalSector => { sensitivityModel with offDiagonalSector := true }
  | .invariantContent => { sensitivityModel with invariantContent := true }
  | .regime => { sensitivityModel with regime := true }

theorem every_selected_index_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedUnitarySimilaritySemanticsAt
        (mutateIndex mutation) := by
  intro mutation selected
  change mutateIndex mutation = sensitivityModel at selected
  cases mutation with
  | system =>
      have h := congrArg UnitarySimilarityDecouplingModel.system selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | initialHamiltonian =>
      have h :=
        congrArg UnitarySimilarityDecouplingModel.initialHamiltonian selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | transformedHamiltonian =>
      have h :=
        congrArg UnitarySimilarityDecouplingModel.transformedHamiltonian
          selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | transformation =>
      have h :=
        congrArg UnitarySimilarityDecouplingModel.transformation selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | offDiagonalSector =>
      have h :=
        congrArg UnitarySimilarityDecouplingModel.offDiagonalSector selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | invariantContent =>
      have h :=
        congrArg UnitarySimilarityDecouplingModel.invariantContent selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | regime =>
      have h := congrArg UnitarySimilarityDecouplingModel.regime selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h

inductive RelationMutation where
  | validAt
  | describesAt
  | transformationConstructionAppliesAt
  | transformsAt
  | unitaryAt
  | offDiagonalSectorSelectedAt
  | suppressionCalculatedAt
  | offDiagonalSuppressedAt
  | bandDiagonalAt
  | invariantContentSelectedAt
  | contentPreservationCalculatedAt
  | contentPreservedAt
  | scopeQualifiedAt
deriving DecidableEq, Repr

def mutateRelation : RelationMutation ->
    UnitarySimilarityDecouplingModel Bool Bool Bool Bool Bool Bool
  | .validAt => { sensitivityModel with validAt := fun _ _ => False }
  | .describesAt =>
      { sensitivityModel with describesAt := fun _ _ _ => False }
  | .transformationConstructionAppliesAt =>
      { sensitivityModel with
          transformationConstructionAppliesAt := fun _ _ _ => False }
  | .transformsAt =>
      { sensitivityModel with transformsAt := fun _ _ _ _ _ => False }
  | .unitaryAt => { sensitivityModel with unitaryAt := fun _ _ _ => False }
  | .offDiagonalSectorSelectedAt =>
      { sensitivityModel with
          offDiagonalSectorSelectedAt := fun _ _ _ _ => False }
  | .suppressionCalculatedAt =>
      { sensitivityModel with
          suppressionCalculatedAt := fun _ _ _ _ _ _ => False }
  | .offDiagonalSuppressedAt =>
      { sensitivityModel with
          offDiagonalSuppressedAt := fun _ _ _ _ => False }
  | .bandDiagonalAt =>
      { sensitivityModel with bandDiagonalAt := fun _ _ _ _ => False }
  | .invariantContentSelectedAt =>
      { sensitivityModel with
          invariantContentSelectedAt := fun _ _ _ _ => False }
  | .contentPreservationCalculatedAt =>
      { sensitivityModel with
          contentPreservationCalculatedAt := fun _ _ _ _ _ _ => False }
  | .contentPreservedAt =>
      { sensitivityModel with contentPreservedAt := fun _ _ _ _ _ => False }
  | .scopeQualifiedAt =>
      { sensitivityModel with scopeQualifiedAt := fun _ _ _ => False }

theorem every_route_relation_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedUnitarySimilaritySemanticsAt
        (mutateRelation mutation) := by
  intro mutation selected
  change mutateRelation mutation = sensitivityModel at selected
  cases mutation with
  | validAt =>
      have h := congrArg (fun model => model.validAt false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | describesAt =>
      have h :=
        congrArg (fun model => model.describesAt false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | transformationConstructionAppliesAt =>
      have h :=
        congrArg
          (fun model =>
            model.transformationConstructionAppliesAt false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | transformsAt =>
      have h :=
        congrArg
          (fun model => model.transformsAt false false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | unitaryAt =>
      have h :=
        congrArg (fun model => model.unitaryAt false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | offDiagonalSectorSelectedAt =>
      have h :=
        congrArg
          (fun model =>
            model.offDiagonalSectorSelectedAt false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | suppressionCalculatedAt =>
      have h :=
        congrArg
          (fun model =>
            model.suppressionCalculatedAt
              false false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | offDiagonalSuppressedAt =>
      have h :=
        congrArg
          (fun model =>
            model.offDiagonalSuppressedAt false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | bandDiagonalAt =>
      have h :=
        congrArg
          (fun model => model.bandDiagonalAt false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | invariantContentSelectedAt =>
      have h :=
        congrArg
          (fun model =>
            model.invariantContentSelectedAt false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | contentPreservationCalculatedAt =>
      have h :=
        congrArg
          (fun model =>
            model.contentPreservationCalculatedAt
              false false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | contentPreservedAt =>
      have h :=
        congrArg
          (fun model =>
            model.contentPreservedAt false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | scopeQualifiedAt =>
      have h :=
        congrArg
          (fun model => model.scopeQualifiedAt false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h

theorem
    sensitivity_model_exhibits_nonvacuous_unitary_similarity_decoupling :
    sensitivityModel.NonvacuousUnitarySimilarityDecouplingAt := by
  simp [
    UnitarySimilarityDecouplingModel.NonvacuousUnitarySimilarityDecouplingAt,
    UnitarySimilarityDecouplingModel.TransformationSetup,
    sensitivityModel, sensitivityContext, modelAt]

theorem
    every_selected_index_directly_changes_nonvacuous_unitary_similarity_decoupling :
    ∀ mutation,
      ¬(mutateIndex mutation).NonvacuousUnitarySimilarityDecouplingAt := by
  intro mutation
  cases mutation <;>
    simp [
      UnitarySimilarityDecouplingModel.NonvacuousUnitarySimilarityDecouplingAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      mutateIndex, sensitivityModel, sensitivityContext, modelAt]

theorem
    every_route_relation_directly_changes_nonvacuous_unitary_similarity_decoupling :
    ∀ mutation,
      ¬(mutateRelation mutation).NonvacuousUnitarySimilarityDecouplingAt := by
  intro mutation
  cases mutation <;>
    simp [
      UnitarySimilarityDecouplingModel.NonvacuousUnitarySimilarityDecouplingAt,
      UnitarySimilarityDecouplingModel.TransformationSetup,
      mutateRelation, sensitivityModel, sensitivityContext, modelAt]

end ModelSensitivity

/--
All terminal decoupling outputs may be declared in an invalid transformation
setup. The phenomenon then obtains, but there is no applicable route or
structural explanation.
-/
theorem decoupling_outputs_without_unitary_setup_do_not_realize_structural_explanation :
    (absentQualifiedSetupContext.toStructuralExplanationContext
      absentQualifiedSetupModel).phenomenonObtains
        absentQualifiedSetupModel
          absentQualifiedSetupModel.selectedQualifiedBandDecouplingPhenomenon
        absentQualifiedSetupModel.regime ∧
      ¬(absentQualifiedSetupContext
          |>.UnitarySimilarityDecouplingRouteApplicableAt
            absentQualifiedSetupModel) ∧
        ¬(absentQualifiedSetupContext
          |>.RouteStructuralUnitaryBandDecouplingExplanationAt
            absentQualifiedSetupModel) := by
  have phenomenon :
      (absentQualifiedSetupContext.toStructuralExplanationContext
        absentQualifiedSetupModel).phenomenonObtains
          absentQualifiedSetupModel
            (absentQualifiedSetupModel
              |>.selectedQualifiedBandDecouplingPhenomenon)
          absentQualifiedSetupModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial, trivial⟩
  have noRoute :
      ¬(absentQualifiedSetupContext
        |>.UnitarySimilarityDecouplingRouteApplicableAt
          absentQualifiedSetupModel) := by
    intro route
    exact route.1.2.1
  have noExplanation :
      ¬(absentQualifiedSetupContext
        |>.RouteStructuralUnitaryBandDecouplingExplanationAt
          absentQualifiedSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

inductive ScopedSector where
  | selected
  | omitted

inductive ScopedContent where
  | selected
  | omitted

def selectedSectorAndContentContext :
    UnitarySimilarityDecouplingContext
      Unit Unit Unit ScopedSector ScopedContent Unit where
  selectedSystem := ()
  selectedInitialHamiltonian := ()
  selectedTransformedHamiltonian := ()
  selectedTransformation := ()
  selectedOffDiagonalSector := .selected
  selectedInvariantContent := .selected
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  describesAt := fun _ _ _ => True
  transformationConstructionAppliesAt := fun _ _ _ => True
  transformsAt := fun _ _ _ _ _ => True
  unitaryAt := fun _ _ _ => True
  offDiagonalSectorSelectedAt := fun sector _ _ _ =>
    match sector with
    | .selected => True
    | .omitted => False
  suppressionCalculatedAt := fun sector _ _ _ _ _ =>
    match sector with
    | .selected => True
    | .omitted => False
  offDiagonalSuppressedAt := fun sector _ _ _ =>
    match sector with
    | .selected => True
    | .omitted => False
  bandDiagonalAt := fun _ sector _ _ =>
    match sector with
    | .selected => True
    | .omitted => False
  invariantContentSelectedAt := fun content _ _ _ =>
    match content with
    | .selected => True
    | .omitted => False
  contentPreservationCalculatedAt := fun content _ _ _ _ _ =>
    match content with
    | .selected => True
    | .omitted => False
  contentPreservedAt := fun content _ _ _ _ =>
    match content with
    | .selected => True
    | .omitted => False
  scopeQualifiedAt := fun _ _ _ => True

def selectedSectorAndContentModel := selectedSectorAndContentContext.modelAt

/--
A complete explanation in one selected sector and content scope does not
suppress an omitted sector or preserve omitted content. In particular, the
shared Bogner-Furnstahl-Perry adapter cannot infer preservation of omitted
induced many-body operators from its selected two-body result.
-/
theorem structural_unitary_decoupling_remains_selected_sector_and_content_scoped :
    (selectedSectorAndContentContext
      |>.RouteStructuralUnitaryBandDecouplingExplanationAt
        selectedSectorAndContentModel) ∧
      ¬selectedSectorAndContentModel.offDiagonalSuppressedAt
          .omitted () () () ∧
        ¬selectedSectorAndContentModel.contentPreservedAt
          .omitted () () () () := by
  have route :
      selectedSectorAndContentContext
        |>.UnitarySimilarityDecouplingRouteApplicableAt
          selectedSectorAndContentModel :=
    ⟨⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩,
      (fun _setup => ⟨trivial, trivial⟩),
      (fun _suppressed => trivial),
      (fun _setup => ⟨trivial, trivial⟩),
      trivial⟩
  exact
    ⟨selectedSectorAndContentContext
        |>.applicable_route_realizes_structural_unitary_band_decoupling_explanation
          route,
      id, id⟩

inductive PhysicalSimilaritySource where
  | glazekWilson1993FiniteCountertermSimilarity
  | bognerFurnstahlPerry2007ContinuousNuclearSRG
deriving DecidableEq, Repr

inductive PhysicalSimilarityConstruction where
  | finiteUnitaryBandDiagonalSimilarity
  | continuousKineticEnergyDoubleCommutatorFlow
  | discontinuousNamedFlowControl
  | unitaryTransformationWithoutDecoupling
deriving DecidableEq, Repr

inductive PhysicalSimilarityContent where
  | finiteIndexHamiltonianSpectrum
  | twoNucleonPhaseShiftAndDeuteron
  | omittedInducedThreeNucleonObservable
  | unperformedEvolvedExternalOperator
deriving DecidableEq, Repr

inductive PhysicalSimilaritySourceBridge where
  | glazekWilsonFiniteUltravioletCutoffHamiltonian
  | glazekWilsonLargeEnergyJumpsDifferFromSmallDenominators
  | glazekWilsonFiniteUnitarySimilarityMatrix
  | glazekWilsonFarOffDiagonalElementsVanish
  | glazekWilsonSimilarityPreservesSelectedSpectrum
  | glazekWilsonCountertermRecursionIsFiniteOrder
  | glazekWilsonEquationFourTwoRunningCounterterm
  | glazekWilsonEquationFourThreeTransformedInteraction
  | glazekWilsonReferenceCutoffFixesFiniteParameter
  | glazekWilsonBandDiagonalNonperturbativeCounterexample
  | glazekWilsonConstantCountertermIsOnlyForSelectedModel
  | bognerContinuousUnitaryFlowHasAntiHermitianGenerator
  | bognerGeneratorIsKineticEnergyHamiltonianCommutator
  | bognerHamiltonianFlowIsDoubleCommutator
  | bognerResolutionLambdaIsFlowToMinusOneQuarter
  | bognerPartialWaveEquationKeepsRadialIntegral
  | bognerExponentialSuppressionRequiresLeadingTermDominance
  | bognerExactTwoBodyObservablesDifferFromNumericalTolerance
  | bognerRepulsiveWeinbergEigenvaluesDiagnosePerturbativeness
  | bognerFixedBasisConvergenceIsNumericalEvidence
  | bognerTwoBodyOnlyTritonRunsWithResolution
  | bognerInducedThreeBodyOperatorIsNotEvolved
  | bognerNonHamiltonianOperatorEvolutionIsDeferred
  | sourceQualifiedDecouplingDoesNotProveUniversalConvergence
deriving DecidableEq, Repr

inductive PhysicalSimilarityInterpretiveClaim where
  | selectedFiniteOrderBandDiagonalSpectrumIsEstablished
  | selectedContinuousTwoBodySRGObservablesAreEstablished
  | unitarityAloneSuppliesFarOffDiagonalSuppression
  | finiteSimilarityIsAlreadyContinuousDoubleCommutatorFlow
  | oneConstantCountertermRenormalizesEveryHamiltonianTheory
  | bandDiagonalizationProvesNonperturbativeConvergence
  | exponentialSuppressionSolvesTheFullNonlinearMomentumEquation
  | twoBodyUnitarityPreservesAnUnevolvedThreeBodyObservable
  | selectedNumericalConvergenceIsAUniversalTheorem
  | omittedThreeBodyAndExternalOperatorsWereAlreadyEvolved
deriving DecidableEq, Repr

structure PhysicalSimilarityDecouplingReadout where
  source : PhysicalSimilaritySource
  construction : PhysicalSimilarityConstruction
  selectedContent : PhysicalSimilarityContent
  ultravioletCutoff : Real
  referenceCutoff : Real
  lowEnergyScale : Real
  highEnergyScale : Real
  largeEnergyJump : Real
  nearDegenerateEnergyGap : Real
  smallDenominatorEncountered : Bool
  finiteSimilarityConstructed : Bool
  continuousFlowConstructed : Bool
  flowParameter : Real
  resolutionLambda : Real
  diagonalBandWidth : Real
  similarity11 : Real
  similarity12 : Real
  similarity21 : Real
  similarity22 : Real
  initialHamiltonian11 : Real
  initialHamiltonian12 : Real
  initialHamiltonian22 : Real
  transformedHamiltonian11 : Real
  transformedHamiltonian12 : Real
  transformedHamiltonian22 : Real
  spectrumLowBefore : Real
  spectrumHighBefore : Real
  spectrumLowAfter : Real
  spectrumHighAfter : Real
  perturbativeOrder : Nat
  countertermCoupling : Real
  finiteCountertermParameter : Real
  runningCounterterm : Real
  transformedInteraction : Real
  referenceCounterterm : Real
  referenceTransformedInteraction : Real
  countertermRecursionEstablished : Bool
  universalConstantCountertermClaimed : Bool
  nonperturbativeBandCounterexampleRecorded : Bool
  nonperturbativeConvergenceEstablished : Bool
  kineticEnergyLow : Real
  kineticEnergyHigh : Real
  flowingHamiltonian11 : Real
  flowingHamiltonian12 : Real
  flowingHamiltonian22 : Real
  generator12 : Real
  generator21 : Real
  hamiltonianDerivative11 : Real
  hamiltonianDerivative12 : Real
  hamiltonianDerivative22 : Real
  momentumK : Real
  momentumKPrime : Real
  integrationMomentum : Real
  offDiagonalPotential : Real
  kernelPotentialLeft : Real
  kernelPotentialRight : Real
  radialKernel : Real
  kineticSuppressionTerm : Real
  nonlinearIntegralTerm : Real
  partialWaveDerivative : Real
  leadingTermDominates : Bool
  leadingInitialOffDiagonal : Real
  leadingEvolvedOffDiagonal : Real
  exactInitialPhaseShift : Real
  exactEvolvedPhaseShift : Real
  numericalPhaseShiftDeviation : Real
  numericalPhaseShiftTolerance : Real
  initialDeuteronEnergy : Real
  evolvedDeuteronEnergy : Real
  exactTwoBodyObservablesPreserved : Bool
  initialRepulsiveWeinbergMagnitude : Real
  evolvedRepulsiveWeinbergMagnitude : Real
  initialFixedBasisError : Real
  evolvedFixedBasisError : Real
  convergenceEvidenceIsNumerical : Bool
  universalConvergenceProved : Bool
  initialTritonEnergy : Real
  twoBodyOnlyEvolvedTritonEnergy : Real
  omittedInducedThreeBodyContribution : Real
  correctedEvolvedTritonEnergy : Real
  threeBodyOperatorEvolved : Bool
  fullThreeBodyObservablePreserved : Bool
  nonHamiltonianOperatorEvolved : Bool

noncomputable def physicalGlazekWilsonFiniteSimilarityReadout :
    PhysicalSimilarityDecouplingReadout where
  source := .glazekWilson1993FiniteCountertermSimilarity
  construction := .finiteUnitaryBandDiagonalSimilarity
  selectedContent := .finiteIndexHamiltonianSpectrum
  ultravioletCutoff := 4
  referenceCutoff := 1
  lowEnergyScale := 1
  highEnergyScale := 4
  largeEnergyJump := 3
  nearDegenerateEnergyGap := 0
  smallDenominatorEncountered := false
  finiteSimilarityConstructed := true
  continuousFlowConstructed := false
  flowParameter := 0
  resolutionLambda := 0
  diagonalBandWidth := 0
  similarity11 := 3 / 5
  similarity12 := -4 / 5
  similarity21 := 4 / 5
  similarity22 := 3 / 5
  initialHamiltonian11 := 73 / 25
  initialHamiltonian12 := 36 / 25
  initialHamiltonian22 := 52 / 25
  transformedHamiltonian11 := 1
  transformedHamiltonian12 := 0
  transformedHamiltonian22 := 4
  spectrumLowBefore := 1
  spectrumHighBefore := 4
  spectrumLowAfter := 1
  spectrumHighAfter := 4
  perturbativeOrder := 3
  countertermCoupling := 1
  finiteCountertermParameter := 1
  runningCounterterm :=
    (1 - 2 * Real.log 4) / (1 + 2 * Real.log 4)
  transformedInteraction :=
    -1 - (1 - 2 * Real.log 4) / (1 + 2 * Real.log 4)
  referenceCounterterm := 1
  referenceTransformedInteraction := -2
  countertermRecursionEstablished := true
  universalConstantCountertermClaimed := false
  nonperturbativeBandCounterexampleRecorded := true
  nonperturbativeConvergenceEstablished := false
  kineticEnergyLow := 0
  kineticEnergyHigh := 0
  flowingHamiltonian11 := 0
  flowingHamiltonian12 := 0
  flowingHamiltonian22 := 0
  generator12 := 0
  generator21 := 0
  hamiltonianDerivative11 := 0
  hamiltonianDerivative12 := 0
  hamiltonianDerivative22 := 0
  momentumK := 0
  momentumKPrime := 0
  integrationMomentum := 0
  offDiagonalPotential := 0
  kernelPotentialLeft := 0
  kernelPotentialRight := 0
  radialKernel := 0
  kineticSuppressionTerm := 0
  nonlinearIntegralTerm := 0
  partialWaveDerivative := 0
  leadingTermDominates := false
  leadingInitialOffDiagonal := 0
  leadingEvolvedOffDiagonal := 0
  exactInitialPhaseShift := 0
  exactEvolvedPhaseShift := 0
  numericalPhaseShiftDeviation := 0
  numericalPhaseShiftTolerance := 0
  initialDeuteronEnergy := 0
  evolvedDeuteronEnergy := 0
  exactTwoBodyObservablesPreserved := false
  initialRepulsiveWeinbergMagnitude := 0
  evolvedRepulsiveWeinbergMagnitude := 0
  initialFixedBasisError := 0
  evolvedFixedBasisError := 0
  convergenceEvidenceIsNumerical := false
  universalConvergenceProved := false
  initialTritonEnergy := 0
  twoBodyOnlyEvolvedTritonEnergy := 0
  omittedInducedThreeBodyContribution := 0
  correctedEvolvedTritonEnergy := 0
  threeBodyOperatorEvolved := false
  fullThreeBodyObservablePreserved := false
  nonHamiltonianOperatorEvolved := false

noncomputable def physicalBognerContinuousNuclearSRGReadout :
    PhysicalSimilarityDecouplingReadout where
  source := .bognerFurnstahlPerry2007ContinuousNuclearSRG
  construction := .continuousKineticEnergyDoubleCommutatorFlow
  selectedContent := .twoNucleonPhaseShiftAndDeuteron
  ultravioletCutoff := 600
  referenceCutoff := 550
  lowEnergyScale := 1
  highEnergyScale := 2
  largeEnergyJump := 1
  nearDegenerateEnergyGap := 0
  smallDenominatorEncountered := false
  finiteSimilarityConstructed := false
  continuousFlowConstructed := true
  flowParameter := 1
  resolutionLambda := 1
  diagonalBandWidth := 1
  similarity11 := 0
  similarity12 := 0
  similarity21 := 0
  similarity22 := 0
  initialHamiltonian11 := 0
  initialHamiltonian12 := 0
  initialHamiltonian22 := 0
  transformedHamiltonian11 := 0
  transformedHamiltonian12 := 0
  transformedHamiltonian22 := 0
  spectrumLowBefore := 0
  spectrumHighBefore := 0
  spectrumLowAfter := 0
  spectrumHighAfter := 0
  perturbativeOrder := 0
  countertermCoupling := 0
  finiteCountertermParameter := 0
  runningCounterterm := 0
  transformedInteraction := 0
  referenceCounterterm := 0
  referenceTransformedInteraction := 0
  countertermRecursionEstablished := false
  universalConstantCountertermClaimed := false
  nonperturbativeBandCounterexampleRecorded := false
  nonperturbativeConvergenceEstablished := false
  kineticEnergyLow := 0
  kineticEnergyHigh := 1
  flowingHamiltonian11 := 0
  flowingHamiltonian12 := 1
  flowingHamiltonian22 := 5 / 4
  generator12 := -1
  generator21 := 1
  hamiltonianDerivative11 := -2
  hamiltonianDerivative12 := -5 / 4
  hamiltonianDerivative22 := 2
  momentumK := 0
  momentumKPrime := 1
  integrationMomentum := 1 / 2
  offDiagonalPotential := 1
  kernelPotentialLeft := 1
  kernelPotentialRight := -Real.pi
  radialKernel := -Real.pi / 8
  kineticSuppressionTerm := -1
  nonlinearIntegralTerm := -1 / 4
  partialWaveDerivative := -5 / 4
  leadingTermDominates := true
  leadingInitialOffDiagonal := Real.exp 1
  leadingEvolvedOffDiagonal := 1
  exactInitialPhaseShift := 1 / 3
  exactEvolvedPhaseShift := 1 / 3
  numericalPhaseShiftDeviation := 1 / 1000
  numericalPhaseShiftTolerance := 1 / 100
  initialDeuteronEnergy := -2
  evolvedDeuteronEnergy := -2
  exactTwoBodyObservablesPreserved := true
  initialRepulsiveWeinbergMagnitude := 2
  evolvedRepulsiveWeinbergMagnitude := 1 / 2
  initialFixedBasisError := 1
  evolvedFixedBasisError := 1 / 4
  convergenceEvidenceIsNumerical := true
  universalConvergenceProved := false
  initialTritonEnergy := -7
  twoBodyOnlyEvolvedTritonEnergy := -8
  omittedInducedThreeBodyContribution := 1
  correctedEvolvedTritonEnergy := -7
  threeBodyOperatorEvolved := false
  fullThreeBodyObservablePreserved := false
  nonHamiltonianOperatorEvolved := false

def physicalSimilaritySourceBridges :
    PhysicalSimilaritySource → List PhysicalSimilaritySourceBridge
  | .glazekWilson1993FiniteCountertermSimilarity =>
      [.glazekWilsonFiniteUltravioletCutoffHamiltonian,
        .glazekWilsonLargeEnergyJumpsDifferFromSmallDenominators,
        .glazekWilsonFiniteUnitarySimilarityMatrix,
        .glazekWilsonFarOffDiagonalElementsVanish,
        .glazekWilsonSimilarityPreservesSelectedSpectrum,
        .glazekWilsonCountertermRecursionIsFiniteOrder,
        .glazekWilsonEquationFourTwoRunningCounterterm,
        .glazekWilsonEquationFourThreeTransformedInteraction,
        .glazekWilsonReferenceCutoffFixesFiniteParameter,
        .glazekWilsonBandDiagonalNonperturbativeCounterexample,
        .glazekWilsonConstantCountertermIsOnlyForSelectedModel,
        .sourceQualifiedDecouplingDoesNotProveUniversalConvergence]
  | .bognerFurnstahlPerry2007ContinuousNuclearSRG =>
      [.bognerContinuousUnitaryFlowHasAntiHermitianGenerator,
        .bognerGeneratorIsKineticEnergyHamiltonianCommutator,
        .bognerHamiltonianFlowIsDoubleCommutator,
        .bognerResolutionLambdaIsFlowToMinusOneQuarter,
        .bognerPartialWaveEquationKeepsRadialIntegral,
        .bognerExponentialSuppressionRequiresLeadingTermDominance,
        .bognerExactTwoBodyObservablesDifferFromNumericalTolerance,
        .bognerRepulsiveWeinbergEigenvaluesDiagnosePerturbativeness,
        .bognerFixedBasisConvergenceIsNumericalEvidence,
        .bognerTwoBodyOnlyTritonRunsWithResolution,
        .bognerInducedThreeBodyOperatorIsNotEvolved,
        .bognerNonHamiltonianOperatorEvolutionIsDeferred,
        .sourceQualifiedDecouplingDoesNotProveUniversalConvergence]

def physicalSimilaritySourceBridgeAt
    (source : PhysicalSimilaritySource)
    (bridge : PhysicalSimilaritySourceBridge) : Prop :=
  bridge ∈ physicalSimilaritySourceBridges source

def PhysicalFiniteUnitaryBandSimilarityAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .glazekWilson1993FiniteCountertermSimilarity ∧
    readout.construction = .finiteUnitaryBandDiagonalSimilarity ∧
      readout.selectedContent = .finiteIndexHamiltonianSpectrum ∧
        readout.finiteSimilarityConstructed = true ∧
          readout.continuousFlowConstructed = false ∧
            readout.similarity11 ^ 2 + readout.similarity12 ^ 2 = 1 ∧
              readout.similarity21 ^ 2 + readout.similarity22 ^ 2 = 1 ∧
                readout.similarity11 * readout.similarity21 +
                    readout.similarity12 * readout.similarity22 = 0 ∧
                  readout.transformedHamiltonian11 =
                      readout.similarity11 ^ 2 * readout.initialHamiltonian11 +
                        2 * readout.similarity11 * readout.similarity12 *
                          readout.initialHamiltonian12 +
                          readout.similarity12 ^ 2 *
                            readout.initialHamiltonian22 ∧
                    readout.transformedHamiltonian12 =
                        readout.similarity11 * readout.similarity21 *
                            readout.initialHamiltonian11 +
                          (readout.similarity11 * readout.similarity22 +
                              readout.similarity12 * readout.similarity21) *
                            readout.initialHamiltonian12 +
                            readout.similarity12 * readout.similarity22 *
                              readout.initialHamiltonian22 ∧
                      readout.transformedHamiltonian12 = 0 ∧
                        readout.spectrumLowBefore = readout.spectrumLowAfter ∧
                          readout.spectrumHighBefore =
                            readout.spectrumHighAfter

def PhysicalGlazekWilsonCountertermAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  PhysicalFiniteUnitaryBandSimilarityAt readout ∧
    0 < readout.referenceCutoff ∧
      readout.referenceCutoff < readout.ultravioletCutoff ∧
        readout.lowEnergyScale < readout.highEnergyScale ∧
          readout.largeEnergyJump =
              readout.highEnergyScale - readout.lowEnergyScale ∧
            readout.nearDegenerateEnergyGap = 0 ∧
              readout.smallDenominatorEncountered = false ∧
                0 < readout.perturbativeOrder ∧
                  readout.countertermRecursionEstablished = true ∧
                    readout.runningCounterterm =
                      (readout.finiteCountertermParameter -
                          readout.countertermCoupling *
                            (readout.finiteCountertermParameter +
                              readout.countertermCoupling) *
                              Real.log
                                (readout.ultravioletCutoff /
                                  readout.referenceCutoff)) /
                        (1 + (readout.finiteCountertermParameter +
                            readout.countertermCoupling) *
                              Real.log
                                (readout.ultravioletCutoff /
                                  readout.referenceCutoff)) ∧
                      readout.transformedInteraction =
                          -readout.countertermCoupling -
                            readout.runningCounterterm ∧
                        readout.referenceCounterterm =
                            readout.finiteCountertermParameter ∧
                          readout.referenceTransformedInteraction =
                            -readout.countertermCoupling -
                              readout.finiteCountertermParameter

def PhysicalGlazekWilsonSourceScopeAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .glazekWilson1993FiniteCountertermSimilarity ∧
    readout.universalConstantCountertermClaimed = false ∧
      readout.nonperturbativeBandCounterexampleRecorded = true ∧
        readout.nonperturbativeConvergenceEstablished = false ∧
          physicalSimilaritySourceBridgeAt readout.source
            .glazekWilsonBandDiagonalNonperturbativeCounterexample

def PhysicalContinuousKineticSRGFlowAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
    readout.construction = .continuousKineticEnergyDoubleCommutatorFlow ∧
      readout.selectedContent = .twoNucleonPhaseShiftAndDeuteron ∧
        readout.continuousFlowConstructed = true ∧
          readout.finiteSimilarityConstructed = false ∧
            0 < readout.flowParameter ∧
              0 < readout.resolutionLambda ∧
                readout.resolutionLambda ^ 4 * readout.flowParameter = 1 ∧
                  readout.diagonalBandWidth = readout.resolutionLambda ^ 2 ∧
                    readout.generator12 =
                        (readout.kineticEnergyLow -
                          readout.kineticEnergyHigh) *
                          readout.flowingHamiltonian12 ∧
                      readout.generator21 = -readout.generator12 ∧
                        readout.hamiltonianDerivative11 =
                            2 * readout.generator12 *
                              readout.flowingHamiltonian12 ∧
                          readout.hamiltonianDerivative12 =
                              readout.generator12 *
                                (readout.flowingHamiltonian22 -
                                  readout.flowingHamiltonian11) ∧
                            readout.hamiltonianDerivative22 =
                              -readout.hamiltonianDerivative11

def PhysicalBognerPartialWaveFlowAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  PhysicalContinuousKineticSRGFlowAt readout ∧
    readout.radialKernel =
        readout.integrationMomentum ^ 2 *
          (readout.momentumK ^ 2 + readout.momentumKPrime ^ 2 -
            2 * readout.integrationMomentum ^ 2) *
            readout.kernelPotentialLeft * readout.kernelPotentialRight ∧
      readout.kineticSuppressionTerm =
          -((readout.momentumK ^ 2 -
              readout.momentumKPrime ^ 2) ^ 2) *
            readout.offDiagonalPotential ∧
        readout.nonlinearIntegralTerm =
            (2 / Real.pi) * readout.radialKernel ∧
          readout.partialWaveDerivative =
              readout.kineticSuppressionTerm +
                readout.nonlinearIntegralTerm ∧
            readout.hamiltonianDerivative12 = readout.partialWaveDerivative ∧
              readout.leadingTermDominates = true ∧
                |readout.nonlinearIntegralTerm| <
                  |readout.kineticSuppressionTerm| ∧
                  readout.leadingEvolvedOffDiagonal =
                    readout.leadingInitialOffDiagonal *
                      Real.exp
                        (-readout.flowParameter *
                          (readout.momentumK ^ 2 -
                            readout.momentumKPrime ^ 2) ^ 2)

def PhysicalBognerTwoBodyObservablesAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
    readout.exactTwoBodyObservablesPreserved = true ∧
      readout.exactInitialPhaseShift = readout.exactEvolvedPhaseShift ∧
        readout.initialDeuteronEnergy = readout.evolvedDeuteronEnergy ∧
          0 < readout.numericalPhaseShiftDeviation ∧
            readout.numericalPhaseShiftDeviation ≤
              readout.numericalPhaseShiftTolerance

def PhysicalBognerConvergenceEvidenceAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
    readout.convergenceEvidenceIsNumerical = true ∧
      readout.universalConvergenceProved = false ∧
        1 < readout.initialRepulsiveWeinbergMagnitude ∧
          readout.evolvedRepulsiveWeinbergMagnitude < 1 ∧
            0 < readout.evolvedRepulsiveWeinbergMagnitude ∧
              0 < readout.evolvedFixedBasisError ∧
                readout.evolvedFixedBasisError <
                  readout.initialFixedBasisError

def PhysicalBognerThreeBodyOmissionAt
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
    readout.initialTritonEnergy ≠ readout.twoBodyOnlyEvolvedTritonEnergy ∧
      readout.correctedEvolvedTritonEnergy =
          readout.twoBodyOnlyEvolvedTritonEnergy +
            readout.omittedInducedThreeBodyContribution ∧
        readout.correctedEvolvedTritonEnergy = readout.initialTritonEnergy ∧
          readout.threeBodyOperatorEvolved = false ∧
            readout.fullThreeBodyObservablePreserved = false ∧
              readout.nonHamiltonianOperatorEvolved = false

def PhysicalSourceUnitarySimilarityDecouplingAt
    (source : PhysicalSimilaritySource)
    (readout : PhysicalSimilarityDecouplingReadout) : Prop :=
  readout.source = source ∧
    ((source = .glazekWilson1993FiniteCountertermSimilarity ∧
        PhysicalGlazekWilsonCountertermAt readout ∧
          PhysicalGlazekWilsonSourceScopeAt readout) ∨
      (source = .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
        PhysicalBognerPartialWaveFlowAt readout ∧
          PhysicalBognerTwoBodyObservablesAt readout ∧
            PhysicalBognerConvergenceEvidenceAt readout ∧
              PhysicalBognerThreeBodyOmissionAt readout))

def physicalSimilarityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalSimilarityInterpretiveClaim PhysicalSimilaritySource where
  consideredPossibleAt
    | .unitarityAloneSuppliesFarOffDiagonalSuppression, _ => True
    | .finiteSimilarityIsAlreadyContinuousDoubleCommutatorFlow,
        .glazekWilson1993FiniteCountertermSimilarity => True
    | .oneConstantCountertermRenormalizesEveryHamiltonianTheory,
        .glazekWilson1993FiniteCountertermSimilarity => True
    | .bandDiagonalizationProvesNonperturbativeConvergence,
        .glazekWilson1993FiniteCountertermSimilarity => True
    | .exponentialSuppressionSolvesTheFullNonlinearMomentumEquation,
        .bognerFurnstahlPerry2007ContinuousNuclearSRG => True
    | .twoBodyUnitarityPreservesAnUnevolvedThreeBodyObservable,
        .bognerFurnstahlPerry2007ContinuousNuclearSRG => True
    | .selectedNumericalConvergenceIsAUniversalTheorem,
        .bognerFurnstahlPerry2007ContinuousNuclearSRG => True
    | .omittedThreeBodyAndExternalOperatorsWereAlreadyEvolved,
        .bognerFurnstahlPerry2007ContinuousNuclearSRG => True
    | _, _ => False

def physicalSimilarityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSimilarityInterpretiveClaim PhysicalSimilaritySource where
  establishedAt
    | .selectedFiniteOrderBandDiagonalSpectrumIsEstablished,
        .glazekWilson1993FiniteCountertermSimilarity => True
    | .selectedContinuousTwoBodySRGObservablesAreEstablished,
        .bognerFurnstahlPerry2007ContinuousNuclearSRG => True
    | _, _ => False

noncomputable def physicalGlazekWilsonUnsuppressedUnitaryControl :=
  { physicalGlazekWilsonFiniteSimilarityReadout with
    transformedHamiltonian12 := 1 }

noncomputable def physicalGlazekWilsonSmallDenominatorControl :=
  { physicalGlazekWilsonFiniteSimilarityReadout with
    smallDenominatorEncountered := true }

noncomputable def physicalGlazekWilsonWrongRunningCountertermControl :=
  { physicalGlazekWilsonFiniteSimilarityReadout with
    runningCounterterm := 1 }

noncomputable def physicalGlazekWilsonUniversalCountertermControl :=
  { physicalGlazekWilsonFiniteSimilarityReadout with
    universalConstantCountertermClaimed := true }

noncomputable def physicalGlazekWilsonClaimedNonperturbativeConvergence :=
  { physicalGlazekWilsonFiniteSimilarityReadout with
    nonperturbativeConvergenceEstablished := true }

noncomputable def physicalBognerDiscontinuousFlowControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    continuousFlowConstructed := false }

noncomputable def physicalBognerWrongGeneratorControl :=
  { physicalBognerContinuousNuclearSRGReadout with generator12 := 0 }

noncomputable def physicalBognerMissingNonlinearIntegralControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    nonlinearIntegralTerm := 0
    partialWaveDerivative := -1 }

noncomputable def physicalBognerUnqualifiedExponentialControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    leadingTermDominates := false }

noncomputable def physicalBognerUnpreservedTwoBodyObservableControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    exactEvolvedPhaseShift := 1 / 2 }

noncomputable def physicalBognerUnevolvedThreeBodyPreservationControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    fullThreeBodyObservablePreserved := true }

noncomputable def physicalBognerClaimedUniversalConvergenceControl :=
  { physicalBognerContinuousNuclearSRGReadout with
    universalConvergenceProved := true }

private theorem physical_similarity_exponential_cancels :
    Real.exp (1 : Real) * Real.exp (-1 : Real) = 1 := by
  simpa using (Real.exp_add (1 : Real) (-1 : Real)).symm

private theorem physical_similarity_log_four_positive :
    0 < Real.log (4 : Real) := Real.log_pos (by norm_num)

private theorem physical_similarity_radial_integral_value :
    (2 / Real.pi) * (-Real.pi / 8) = -(1 / 4 : Real) := by
  field_simp
  ring

theorem physical_glazek_wilson_finite_similarity_decoupling_is_nonvacuous :
    PhysicalSourceUnitarySimilarityDecouplingAt
        .glazekWilson1993FiniteCountertermSimilarity
          physicalGlazekWilsonFiniteSimilarityReadout ∧
      PhysicalFiniteUnitaryBandSimilarityAt
          physicalGlazekWilsonFiniteSimilarityReadout ∧
        PhysicalGlazekWilsonCountertermAt
          physicalGlazekWilsonFiniteSimilarityReadout := by
  have finite :
      PhysicalFiniteUnitaryBandSimilarityAt
        physicalGlazekWilsonFiniteSimilarityReadout := by
    norm_num [PhysicalFiniteUnitaryBandSimilarityAt,
      physicalGlazekWilsonFiniteSimilarityReadout]
    all_goals aesop
  have counterterm :
      PhysicalGlazekWilsonCountertermAt
        physicalGlazekWilsonFiniteSimilarityReadout := by
    refine ⟨finite, ?_⟩
    norm_num [physicalGlazekWilsonFiniteSimilarityReadout]
    all_goals rfl
  have scope :
      PhysicalGlazekWilsonSourceScopeAt
        physicalGlazekWilsonFiniteSimilarityReadout := by
    simp [PhysicalGlazekWilsonSourceScopeAt,
      physicalSimilaritySourceBridgeAt, physicalSimilaritySourceBridges,
      physicalGlazekWilsonFiniteSimilarityReadout]
  exact ⟨⟨rfl, Or.inl ⟨rfl, counterterm, scope⟩⟩, finite, counterterm⟩

theorem physical_bogner_continuous_nuclear_srg_is_nonvacuous :
    PhysicalSourceUnitarySimilarityDecouplingAt
        .bognerFurnstahlPerry2007ContinuousNuclearSRG
          physicalBognerContinuousNuclearSRGReadout ∧
      PhysicalBognerPartialWaveFlowAt
          physicalBognerContinuousNuclearSRGReadout ∧
        PhysicalBognerTwoBodyObservablesAt
            physicalBognerContinuousNuclearSRGReadout ∧
          PhysicalBognerThreeBodyOmissionAt
            physicalBognerContinuousNuclearSRGReadout := by
  have flow :
      PhysicalContinuousKineticSRGFlowAt
        physicalBognerContinuousNuclearSRGReadout := by
    norm_num [PhysicalContinuousKineticSRGFlowAt,
      physicalBognerContinuousNuclearSRGReadout]
  have momentum :
      PhysicalBognerPartialWaveFlowAt
        physicalBognerContinuousNuclearSRGReadout := by
    refine ⟨flow, ?_⟩
    norm_num [physicalBognerContinuousNuclearSRGReadout,
      physical_similarity_radial_integral_value,
      physical_similarity_exponential_cancels]
    all_goals ring
  have twoBody :
      PhysicalBognerTwoBodyObservablesAt
        physicalBognerContinuousNuclearSRGReadout := by
    norm_num [PhysicalBognerTwoBodyObservablesAt,
      physicalBognerContinuousNuclearSRGReadout]
  have convergence :
      PhysicalBognerConvergenceEvidenceAt
        physicalBognerContinuousNuclearSRGReadout := by
    norm_num [PhysicalBognerConvergenceEvidenceAt,
      physicalBognerContinuousNuclearSRGReadout]
  have threeBody :
      PhysicalBognerThreeBodyOmissionAt
        physicalBognerContinuousNuclearSRGReadout := by
    norm_num [PhysicalBognerThreeBodyOmissionAt,
      physicalBognerContinuousNuclearSRGReadout]
  exact
    ⟨⟨rfl, Or.inr ⟨rfl, momentum, twoBody, convergence, threeBody⟩⟩,
      momentum, twoBody, threeBody⟩

theorem finite_unitary_similarity_and_continuous_double_commutator_flow_are_distinct :
    PhysicalFiniteUnitaryBandSimilarityAt
        physicalGlazekWilsonFiniteSimilarityReadout ∧
      PhysicalContinuousKineticSRGFlowAt
          physicalBognerContinuousNuclearSRGReadout ∧
        physicalGlazekWilsonFiniteSimilarityReadout.construction ≠
            physicalBognerContinuousNuclearSRGReadout.construction ∧
          ¬PhysicalFiniteUnitaryBandSimilarityAt
              physicalGlazekWilsonUnsuppressedUnitaryControl ∧
            ¬PhysicalContinuousKineticSRGFlowAt
                physicalBognerDiscontinuousFlowControl ∧
              ¬PhysicalContinuousKineticSRGFlowAt
                physicalBognerWrongGeneratorControl := by
  obtain ⟨_, finite, _⟩ :=
    physical_glazek_wilson_finite_similarity_decoupling_is_nonvacuous
  obtain ⟨_, continuous, _⟩ :=
    physical_bogner_continuous_nuclear_srg_is_nonvacuous
  refine ⟨finite, continuous.1, ?_⟩
  norm_num [PhysicalFiniteUnitaryBandSimilarityAt,
    PhysicalContinuousKineticSRGFlowAt,
    physicalGlazekWilsonFiniteSimilarityReadout,
    physicalBognerContinuousNuclearSRGReadout,
    physicalGlazekWilsonUnsuppressedUnitaryControl,
    physicalBognerDiscontinuousFlowControl,
    physicalBognerWrongGeneratorControl]
  all_goals simp

theorem finite_counterterm_recursion_does_not_imply_nonperturbative_control :
    PhysicalGlazekWilsonCountertermAt
        physicalGlazekWilsonFiniteSimilarityReadout ∧
      PhysicalGlazekWilsonSourceScopeAt
          physicalGlazekWilsonFiniteSimilarityReadout ∧
        ¬PhysicalGlazekWilsonCountertermAt
            physicalGlazekWilsonSmallDenominatorControl ∧
          ¬PhysicalGlazekWilsonCountertermAt
              physicalGlazekWilsonWrongRunningCountertermControl ∧
            ¬PhysicalGlazekWilsonSourceScopeAt
                physicalGlazekWilsonUniversalCountertermControl ∧
              ¬PhysicalGlazekWilsonSourceScopeAt
                physicalGlazekWilsonClaimedNonperturbativeConvergence := by
  obtain ⟨_, _, counterterm⟩ :=
    physical_glazek_wilson_finite_similarity_decoupling_is_nonvacuous
  have logPositive := physical_similarity_log_four_positive
  refine ⟨counterterm, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PhysicalGlazekWilsonSourceScopeAt,
      physicalSimilaritySourceBridgeAt, physicalSimilaritySourceBridges,
      physicalGlazekWilsonFiniteSimilarityReadout]
  · simp [PhysicalGlazekWilsonCountertermAt,
      physicalGlazekWilsonSmallDenominatorControl,
      physicalGlazekWilsonFiniteSimilarityReadout]
  · intro wrong
    rcases wrong with ⟨_, _, _, _, _, _, _, _, _, running, _⟩
    norm_num [physicalGlazekWilsonWrongRunningCountertermControl,
      physicalGlazekWilsonFiniteSimilarityReadout] at running
    have denominatorPositive : 0 < (1 : Real) + 2 * Real.log 4 := by
      nlinarith
    field_simp [ne_of_gt denominatorPositive] at running
    nlinarith
  · simp [PhysicalGlazekWilsonSourceScopeAt,
      physicalGlazekWilsonUniversalCountertermControl,
      physicalGlazekWilsonFiniteSimilarityReadout]
  · simp [PhysicalGlazekWilsonSourceScopeAt,
      physicalGlazekWilsonClaimedNonperturbativeConvergence,
      physicalGlazekWilsonFiniteSimilarityReadout]

theorem bogner_double_commutator_retains_nonlinear_partial_wave_kernel :
    PhysicalBognerPartialWaveFlowAt
        physicalBognerContinuousNuclearSRGReadout ∧
      physicalBognerContinuousNuclearSRGReadout.nonlinearIntegralTerm =
          -(1 / 4 : Real) ∧
        physicalBognerContinuousNuclearSRGReadout.partialWaveDerivative =
            -(5 / 4 : Real) ∧
          ¬PhysicalBognerPartialWaveFlowAt
              physicalBognerMissingNonlinearIntegralControl ∧
            ¬PhysicalBognerPartialWaveFlowAt
              physicalBognerUnqualifiedExponentialControl := by
  obtain ⟨_, flow, _⟩ :=
    physical_bogner_continuous_nuclear_srg_is_nonvacuous
  refine ⟨flow, ?_⟩
  norm_num [PhysicalBognerPartialWaveFlowAt,
    PhysicalContinuousKineticSRGFlowAt,
    physicalBognerContinuousNuclearSRGReadout,
    physicalBognerMissingNonlinearIntegralControl,
    physicalBognerUnqualifiedExponentialControl,
    Real.pi_ne_zero, physical_similarity_exponential_cancels]

theorem two_body_unitarity_does_not_preserve_omitted_induced_three_body_physics :
    PhysicalBognerTwoBodyObservablesAt
        physicalBognerContinuousNuclearSRGReadout ∧
      PhysicalBognerThreeBodyOmissionAt
          physicalBognerContinuousNuclearSRGReadout ∧
        physicalBognerContinuousNuclearSRGReadout.initialTritonEnergy ≠
            physicalBognerContinuousNuclearSRGReadout.twoBodyOnlyEvolvedTritonEnergy ∧
          ¬PhysicalBognerTwoBodyObservablesAt
              physicalBognerUnpreservedTwoBodyObservableControl ∧
            ¬PhysicalBognerThreeBodyOmissionAt
              physicalBognerUnevolvedThreeBodyPreservationControl := by
  obtain ⟨_, _, twoBody, threeBody⟩ :=
    physical_bogner_continuous_nuclear_srg_is_nonvacuous
  refine ⟨twoBody, threeBody, ?_⟩
  norm_num [PhysicalBognerTwoBodyObservablesAt,
    PhysicalBognerThreeBodyOmissionAt,
    physicalBognerContinuousNuclearSRGReadout,
    physicalBognerUnpreservedTwoBodyObservableControl,
    physicalBognerUnevolvedThreeBodyPreservationControl]

theorem selected_weinberg_and_basis_improvement_is_not_universal_convergence :
    PhysicalBognerConvergenceEvidenceAt
        physicalBognerContinuousNuclearSRGReadout ∧
      physicalBognerContinuousNuclearSRGReadout.evolvedRepulsiveWeinbergMagnitude <
          1 ∧
        physicalBognerContinuousNuclearSRGReadout.evolvedFixedBasisError <
            physicalBognerContinuousNuclearSRGReadout.initialFixedBasisError ∧
          ¬PhysicalBognerConvergenceEvidenceAt
            physicalBognerClaimedUniversalConvergenceControl := by
  norm_num [PhysicalBognerConvergenceEvidenceAt,
    physicalBognerContinuousNuclearSRGReadout,
    physicalBognerClaimedUniversalConvergenceControl]

theorem similarity_decoupling_source_overclaims_remain_epistemically_open :
    physicalSimilarityInterpretationPossibility.TentativeAt
        physicalSimilarityInterpretationEstablishment
          .unitarityAloneSuppliesFarOffDiagonalSuppression
            .glazekWilson1993FiniteCountertermSimilarity ∧
      physicalSimilarityInterpretationPossibility.TentativeAt
          physicalSimilarityInterpretationEstablishment
            .bandDiagonalizationProvesNonperturbativeConvergence
              .glazekWilson1993FiniteCountertermSimilarity ∧
        physicalSimilarityInterpretationPossibility.TentativeAt
            physicalSimilarityInterpretationEstablishment
              .exponentialSuppressionSolvesTheFullNonlinearMomentumEquation
                .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
          physicalSimilarityInterpretationPossibility.TentativeAt
              physicalSimilarityInterpretationEstablishment
                .twoBodyUnitarityPreservesAnUnevolvedThreeBodyObservable
                  .bognerFurnstahlPerry2007ContinuousNuclearSRG ∧
            physicalSimilarityInterpretationPossibility.TentativeAt
                physicalSimilarityInterpretationEstablishment
                  .selectedNumericalConvergenceIsAUniversalTheorem
                    .bognerFurnstahlPerry2007ContinuousNuclearSRG := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSimilarityInterpretationPossibility,
    physicalSimilarityInterpretationEstablishment]

theorem
    unitary_similarity_distinguishes_finite_counterterms_continuous_nuclear_flow_radial_kernels_and_omitted_three_body_operators :
    PhysicalSourceUnitarySimilarityDecouplingAt
        .glazekWilson1993FiniteCountertermSimilarity
          physicalGlazekWilsonFiniteSimilarityReadout ∧
      PhysicalSourceUnitarySimilarityDecouplingAt
          .bognerFurnstahlPerry2007ContinuousNuclearSRG
            physicalBognerContinuousNuclearSRGReadout ∧
        physicalGlazekWilsonFiniteSimilarityReadout.construction ≠
            physicalBognerContinuousNuclearSRGReadout.construction ∧
          PhysicalGlazekWilsonCountertermAt
              physicalGlazekWilsonFiniteSimilarityReadout ∧
            PhysicalGlazekWilsonSourceScopeAt
                physicalGlazekWilsonFiniteSimilarityReadout ∧
              PhysicalBognerPartialWaveFlowAt
                  physicalBognerContinuousNuclearSRGReadout ∧
                physicalBognerContinuousNuclearSRGReadout.nonlinearIntegralTerm =
                    -(1 / 4 : Real) ∧
                  PhysicalBognerTwoBodyObservablesAt
                      physicalBognerContinuousNuclearSRGReadout ∧
                    PhysicalBognerThreeBodyOmissionAt
                        physicalBognerContinuousNuclearSRGReadout ∧
                      physicalBognerContinuousNuclearSRGReadout.threeBodyOperatorEvolved =
                          false ∧
                        PhysicalBognerConvergenceEvidenceAt
                            physicalBognerContinuousNuclearSRGReadout ∧
                          physicalBognerContinuousNuclearSRGReadout.universalConvergenceProved =
                              false := by
  obtain ⟨finiteSource, _, counterterm⟩ :=
    physical_glazek_wilson_finite_similarity_decoupling_is_nonvacuous
  obtain ⟨continuousSource, flow, twoBody, threeBody⟩ :=
    physical_bogner_continuous_nuclear_srg_is_nonvacuous
  obtain ⟨_, _, constructionDistinct, _⟩ :=
    finite_unitary_similarity_and_continuous_double_commutator_flow_are_distinct
  obtain ⟨_, sourceScope, _⟩ :=
    finite_counterterm_recursion_does_not_imply_nonperturbative_control
  obtain ⟨_, nonlinear, _⟩ :=
    bogner_double_commutator_retains_nonlinear_partial_wave_kernel
  obtain ⟨convergence, _, _, _⟩ :=
    selected_weinberg_and_basis_improvement_is_not_universal_convergence
  refine ⟨finiteSource, continuousSource, constructionDistinct,
    counterterm, sourceScope, flow, nonlinear, twoBody, threeBody, ?_⟩
  norm_num [physicalBognerContinuousNuclearSRGReadout]
  exact convergence

end Countermodels

end UnitarySimilarityDecouplingContext

end PhysicsLogic.Framework
