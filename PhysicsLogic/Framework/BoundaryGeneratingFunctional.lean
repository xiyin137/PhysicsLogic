import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Boundary Generating-Functional Semantics

Gubser-Klebanov-Polyakov 1998 and Witten 1998 independently use the same
narrow technical inference. An admissible boundary source is extended to a
bulk configuration, the boundary generating functional is identified with an
on-shell bulk functional, and an explicit differentiation bridge transfers
represented boundary correlators to bulk derivatives.

This module extracts only that repeated logic. It does not define anti-de
Sitter space, a conformal field theory, a bulk action, functional
differentiation, or a holographic duality. Those meanings and the physical
validity of the two bridge principles remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSource uBulk uVariation uValue uTheory uWorld uDerivation

/--
The proof-free model retains both selected physical objects and every
function or relation family consumed by the shared route.
-/
structure BoundaryGeneratingFunctionalCalculationModel
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  source : Source
  bulk : BulkConfiguration
  boundaryGeneratingFunctional : Source → Value
  onShellBulkFunctional : BulkConfiguration → Value
  boundaryFunctionalDerivative : Source → Variation → Value
  onShellBulkDerivative : BulkConfiguration → Variation → Value
  boundaryCorrelator : Source → Variation → Value
  sourceAdmissible : Source → Prop
  extendsBoundaryData : Source → BulkConfiguration → Prop

/--
Proof-free constraint selecting one exact boundary generating-functional
model. It stores no admissibility, extension, dictionary, generation,
differentiation, route, or endpoint proof.
-/
structure BoundaryGeneratingFunctionalConstraint
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  model :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value

/--
The selected constraint together with one typed paper-local derivation. The
source relation stores no proof and prevents GKP's minimum-action route and
Witten's partition-function saddle route from becoming anonymous.
-/
structure BoundaryGeneratingFunctionalDerivationConstraint
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (Derivation : Type uDerivation) where
  functionalConstraint :
    BoundaryGeneratingFunctionalConstraint
      Source BulkConfiguration Variation Value
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated full boundary dictionary explained by one complete route. Its
fields select physical source and bulk-extension data, not route proofs.
-/
structure FullBoundaryDictionaryPhenomenon
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk) where
  source : Source
  bulk : BulkConfiguration

namespace BoundaryGeneratingFunctionalCalculationModel

variable
  {Source : Type uSource}
  {BulkConfiguration : Type uBulk}
  {Variation : Type uVariation}
  {Value : Type uValue}

/-- Direct functional and correlator outputs after differentiation is used. -/
def FullBoundaryDictionaryOutputsAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  model.boundaryGeneratingFunctional model.source =
      model.onShellBulkFunctional model.bulk ∧
    (∀ variation,
      model.boundaryCorrelator model.source variation =
        model.boundaryFunctionalDerivative model.source variation) ∧
      (∀ variation,
        model.boundaryFunctionalDerivative model.source variation =
          model.onShellBulkDerivative model.bulk variation) ∧
        ∀ variation,
          model.boundaryCorrelator model.source variation =
            model.onShellBulkDerivative model.bulk variation

/--
The complete inhabited boundary dictionary stated directly at one selected
source and bulk extension. Admissibility, extension, and all four output
families hold directly; no implication-valued differentiation contract is
stored.
-/
def NonvacuousFullBoundaryDictionaryAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  Nonempty Variation ∧
    model.sourceAdmissible model.source ∧
      model.extendsBoundaryData model.source model.bulk ∧
        model.FullBoundaryDictionaryOutputsAt

/-- The proof-free exact model constraint selected by one calculation model. -/
def selectedBoundaryGeneratingFunctionalConstraint
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    BoundaryGeneratingFunctionalConstraint
      Source BulkConfiguration Variation Value where
  model := model

/-- The selected model constraint together with one typed paper source. -/
def selectedBoundaryGeneratingFunctionalDerivationConstraint
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BoundaryGeneratingFunctionalDerivationConstraint
      Source BulkConfiguration Variation Value Derivation where
  functionalConstraint :=
    model.selectedBoundaryGeneratingFunctionalConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated dictionary phenomenon selected by one model. -/
def selectedFullBoundaryDictionaryPhenomenon
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    FullBoundaryDictionaryPhenomenon Source BulkConfiguration where
  source := model.source
  bulk := model.bulk

end BoundaryGeneratingFunctionalCalculationModel

structure BoundaryGeneratingFunctionalTheory
    (Theory : Type uTheory)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  theory : Theory
  model :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value

structure BoundaryGeneratingFunctionalWorld
    (World : Type uWorld)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  world : World
  model :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value

inductive BoundaryGeneratingFunctionalClaim where
  | selectedBoundaryGeneratingFunctionalSemantics
  | functionalDictionary
  | sourceGeneratesCorrelators
  | differentiationBridge
  | routeApplicable
  | bulkComputesBoundaryCorrelators
  | fullBoundaryDictionary
deriving DecidableEq, Repr

structure BoundaryGeneratingFunctionalInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  theoryUsesBoundaryGeneratingFunctionalModel :
    Theory →
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value →
      Prop
  boundaryGeneratingFunctionalModelRepresentsWorld :
    BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value →
      World → Prop
  theoryClaim :
    Theory →
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value →
      BoundaryGeneratingFunctionalClaim → Prop
  physicalClaim :
    World →
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value →
      BoundaryGeneratingFunctionalClaim → Prop

structure BoundaryGeneratingFunctionalContext
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue) where
  selectedSource : Source
  selectedBulk : BulkConfiguration
  boundaryGeneratingFunctional : Source → Value
  onShellBulkFunctional : BulkConfiguration → Value
  boundaryFunctionalDerivative : Source → Variation → Value
  onShellBulkDerivative : BulkConfiguration → Variation → Value
  boundaryCorrelator : Source → Variation → Value
  sourceAdmissible : Source → Prop
  extendsBoundaryData : Source → BulkConfiguration → Prop

namespace BoundaryGeneratingFunctionalContext

variable
  {Source : Type uSource}
  {BulkConfiguration : Type uBulk}
  {Variation : Type uVariation}
  {Value : Type uValue}
  (context :
    BoundaryGeneratingFunctionalContext
      Source BulkConfiguration Variation Value)

def modelAt
    (source : Source)
    (bulk : BulkConfiguration) :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value where
  source := source
  bulk := bulk
  boundaryGeneratingFunctional := context.boundaryGeneratingFunctional
  onShellBulkFunctional := context.onShellBulkFunctional
  boundaryFunctionalDerivative := context.boundaryFunctionalDerivative
  onShellBulkDerivative := context.onShellBulkDerivative
  boundaryCorrelator := context.boundaryCorrelator
  sourceAdmissible := context.sourceAdmissible
  extendsBoundaryData := context.extendsBoundaryData

def calculationModel :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value :=
  context.modelAt context.selectedSource context.selectedBulk

def SelectedBoundaryGeneratingFunctionalSemanticsAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  model = context.calculationModel

def BoundarySourceModelSetupAt
    (_context :
      BoundaryGeneratingFunctionalContext
        Source BulkConfiguration Variation Value)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  model.sourceAdmissible model.source ∧
    model.extendsBoundaryData model.source model.bulk

/-- Exact selected semantics plus an inhabited boundary-source setup. -/
def SelectedBoundaryGeneratingFunctionalSetupAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  context.SelectedBoundaryGeneratingFunctionalSemanticsAt model ∧
    Nonempty Variation ∧
      context.BoundarySourceModelSetupAt model

def FunctionalDictionaryAt
    (_context :
      BoundaryGeneratingFunctionalContext
        Source BulkConfiguration Variation Value)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  _context.BoundarySourceModelSetupAt model ∧
    model.boundaryGeneratingFunctional model.source =
      model.onShellBulkFunctional model.bulk

def SourceGeneratesCorrelatorsAt
    (_context :
      BoundaryGeneratingFunctionalContext
        Source BulkConfiguration Variation Value)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  ∀ variation,
    model.boundaryCorrelator model.source variation =
      model.boundaryFunctionalDerivative model.source variation

def DifferentiationBridgeAt
    (_context :
      BoundaryGeneratingFunctionalContext
        Source BulkConfiguration Variation Value)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  _context.FunctionalDictionaryAt model →
    ∀ variation,
      model.boundaryFunctionalDerivative model.source variation =
        model.onShellBulkDerivative model.bulk variation

def BulkComputesBoundaryCorrelatorsAt
    (_context :
      BoundaryGeneratingFunctionalContext
        Source BulkConfiguration Variation Value)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  ∀ variation,
    model.boundaryCorrelator model.source variation =
      model.onShellBulkDerivative model.bulk variation

def BoundaryCorrelatorRouteApplicableAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  context.SelectedBoundaryGeneratingFunctionalSetupAt model ∧
    context.FunctionalDictionaryAt model ∧
    context.SourceGeneratesCorrelatorsAt model ∧
    context.DifferentiationBridgeAt model

/-- Exact selection together with the inhabited direct boundary dictionary. -/
def FullBoundaryDictionaryAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  context.SelectedBoundaryGeneratingFunctionalSemanticsAt model ∧
    model.NonvacuousFullBoundaryDictionaryAt

/-!
Ordinary structural semantics for one complete boundary dictionary route. The
constraint is proof-free and satisfaction requires the full raw route. The
explained phenomenon is one situated source/bulk dictionary with direct
functional and correlator outputs.
-/
def toStructuralExplanationContext
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    StructuralExplanationContext
      (BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
      (BoundaryGeneratingFunctionalConstraint
        Source BulkConfiguration Variation Value)
      (FullBoundaryDictionaryPhenomenon Source BulkConfiguration)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedBoundaryGeneratingFunctionalConstraint ∧
        scope = () ∧
          context.BoundaryCorrelatorRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedFullBoundaryDictionaryPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousFullBoundaryDictionaryAt

/-- Ordinary structural explanation of one selected boundary dictionary. -/
def DirectStructuralBoundaryGeneratingFunctionalExplanationAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFullBoundaryDictionaryPhenomenon ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
derivation while retaining the same ordinary route constraint and phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
      (BoundaryGeneratingFunctionalDerivationConstraint
        Source BulkConfiguration Variation Value Derivation)
      (FullBoundaryDictionaryPhenomenon Source BulkConfiguration)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedBoundaryGeneratingFunctionalDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedBoundaryGeneratingFunctionalConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected dictionary. -/
def DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFullBoundaryDictionaryPhenomenon ()

def boundaryGeneratingFunctionalModelAt
    (source : Source)
    (bulk : BulkConfiguration) :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value :=
  context.modelAt source bulk

def boundaryGeneratingFunctionalTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    BoundaryGeneratingFunctionalTheory
      Theory Source BulkConfiguration Variation Value :=
  ⟨theory, model⟩

def boundaryGeneratingFunctionalWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    BoundaryGeneratingFunctionalWorld
      World Source BulkConfiguration Variation Value :=
  ⟨world, model⟩

def BoundaryGeneratingFunctionalClaimHoldsAt
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    BoundaryGeneratingFunctionalClaim → Prop
  | .selectedBoundaryGeneratingFunctionalSemantics =>
      context.SelectedBoundaryGeneratingFunctionalSemanticsAt model
  | .functionalDictionary =>
      context.FunctionalDictionaryAt model
  | .sourceGeneratesCorrelators =>
      context.SourceGeneratesCorrelatorsAt model
  | .differentiationBridge =>
      context.DifferentiationBridgeAt model
  | .routeApplicable =>
      context.BoundaryCorrelatorRouteApplicableAt model
  | .bulkComputesBoundaryCorrelators =>
      context.BulkComputesBoundaryCorrelatorsAt model
  | .fullBoundaryDictionary =>
      context.FullBoundaryDictionaryAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value) :
    TheoryModelContext
      (BoundaryGeneratingFunctionalWorld
        World Source BulkConfiguration Variation Value)
      (BoundaryGeneratingFunctionalTheory
        Theory Source BulkConfiguration Variation Value)
      (BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
      BoundaryGeneratingFunctionalClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedBoundaryGeneratingFunctionalSetupAt model ∧
        interpretation.theoryUsesBoundaryGeneratingFunctionalModel
          theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedBoundaryGeneratingFunctionalSetupAt model ∧
        interpretation.boundaryGeneratingFunctionalModelRepresentsWorld
          model world.world
  modelEntails model claim _scope :=
    context.SelectedBoundaryGeneratingFunctionalSemanticsAt model ∧
      context.BoundaryGeneratingFunctionalClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBoundaryGeneratingFunctionalModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.boundaryGeneratingFunctionalModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value)
    (theory : Theory)
    (world : World)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (boundaryGeneratingFunctionalTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (boundaryGeneratingFunctionalWorldAt world model) ()

def TheoryModelGroundedFullBoundaryDictionaryAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value)
    (theory : Theory)
    (world : World)
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) : Prop :=
  context.FullBoundaryDictionaryAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem dictionary_generation_and_differentiation_make_route_applicable
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (selectedSetup :
      context.SelectedBoundaryGeneratingFunctionalSetupAt model)
    (dictionary : context.FunctionalDictionaryAt model)
    (generates : context.SourceGeneratesCorrelatorsAt model)
    (differentiation : context.DifferentiationBridgeAt model) :
    context.BoundaryCorrelatorRouteApplicableAt model :=
  ⟨selectedSetup, dictionary, generates, differentiation⟩

theorem functional_dictionary_and_differentiation_compute_correlators
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (dictionary : context.FunctionalDictionaryAt model)
    (generates : context.SourceGeneratesCorrelatorsAt model)
    (differentiation : context.DifferentiationBridgeAt model) :
    context.BulkComputesBoundaryCorrelatorsAt model := by
  intro variation
  exact
    (generates variation).trans
      (differentiation dictionary variation)

theorem applicable_route_establishes_full_boundary_dictionary
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (applicable :
      context.BoundaryCorrelatorRouteApplicableAt model) :
    context.FullBoundaryDictionaryAt model := by
  rcases applicable with
    ⟨⟨selected, variationScope, sourceSetup⟩,
      dictionary, generates, differentiation⟩
  have derivativeTransfer := fun variation =>
    differentiation dictionary variation
  have computed :=
    context.functional_dictionary_and_differentiation_compute_correlators
      dictionary generates differentiation
  exact
    ⟨selected, variationScope, sourceSetup.1, sourceSetup.2,
      dictionary.2, generates, derivativeTransfer, computed⟩

/-!
The complete raw boundary-correlator route structurally explains the selected
full dictionary without consuming an established endpoint. The proof executes
the implication-valued differentiation bridge on the actual dictionary.
-/
theorem
    applicable_route_realizes_structural_boundary_generating_functional_explanation
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (applicable : context.BoundaryCorrelatorRouteApplicableAt model) :
    context.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedBoundaryGeneratingFunctionalConstraint
      model.selectedFullBoundaryDictionaryPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨⟨_selected, variationScope, sourceSetup⟩,
        dictionary, generates, differentiation⟩
    have derivativeTransfer := fun variation =>
      differentiation dictionary variation
    have computed : context.BulkComputesBoundaryCorrelatorsAt candidate := by
      intro variation
      exact (generates variation).trans (differentiation dictionary variation)
    exact
      ⟨rfl, rfl, rfl,
        ⟨variationScope, sourceSetup.1, sourceSetup.2, dictionary.2,
          generates, derivativeTransfer, computed⟩⟩

/-!
A realized typed paper-local derivation and complete raw route
source-sensitively explain the selected full dictionary without consuming an
endpoint or ordinary explanation wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_boundary_generating_functional_explanation
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.BoundaryCorrelatorRouteApplicableAt model) :
    context.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedBoundaryGeneratingFunctionalDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFullBoundaryDictionaryPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨⟨_selected, variationScope, sourceSetup⟩,
        dictionary, generates, differentiation⟩
    have derivativeTransfer := fun variation =>
      differentiation dictionary variation
    have computed : context.BulkComputesBoundaryCorrelatorsAt candidate := by
      intro variation
      exact (generates variation).trans (differentiation dictionary variation)
    exact
      ⟨rfl, rfl, rfl,
        ⟨variationScope, sourceSetup.1, sourceSetup.2, dictionary.2,
          generates, derivativeTransfer, computed⟩⟩

/-- Source-sensitive explanation exposes its typed paper-local derivation. -/
theorem
    source_structural_boundary_generating_functional_explanation_exposes_derivation
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_boundary_generating_functional_explanation_entails_ordinary_explanation
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_boundary_generating_functional_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the selected direct full dictionary. -/
theorem
    structural_boundary_generating_functional_explanation_exposes_nonvacuous_dictionary
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (explanation :
      context.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
        model) :
    model.NonvacuousFullBoundaryDictionaryAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedFullBoundaryDictionaryPhenomenon () explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish it. -/
theorem
    structural_boundary_generating_functional_explanation_entails_full_dictionary
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (explanation :
      context.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
        model) :
    context.FullBoundaryDictionaryAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_establishes_full_boundary_dictionary
      satisfies.2.2.2

/-- The established result is exact selection plus direct physical content. -/
theorem established_dictionary_iff_selected_and_nonvacuous
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value} :
    context.FullBoundaryDictionaryAt model ↔
      context.SelectedBoundaryGeneratingFunctionalSemanticsAt model ∧
        model.NonvacuousFullBoundaryDictionaryAt :=
  Iff.rfl

/--
An established boundary dictionary exposes one actual admissible source and
bulk extension whose functional and derivative equalities hold directly.
-/
theorem established_dictionary_exhibits_nonvacuous_full_boundary_dictionary
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    model.NonvacuousFullBoundaryDictionaryAt :=
  established.2

/-- Direct outputs reconstruct the paper-local differentiation contract. -/
theorem established_dictionary_exposes_complete_route
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.BoundaryCorrelatorRouteApplicableAt model := by
  rcases established with
    ⟨selected, variationScope, admissible, extendsData, functionalEquality,
      generates, derivativeTransfer, _computed⟩
  let dictionary : context.FunctionalDictionaryAt model :=
    ⟨⟨admissible, extendsData⟩, functionalEquality⟩
  exact
    ⟨⟨selected, variationScope, admissible, extendsData⟩,
      dictionary, generates,
      (fun _dictionary variation => derivativeTransfer variation)⟩

theorem established_boundary_dictionary_exposes_selected_semantics
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.SelectedBoundaryGeneratingFunctionalSemanticsAt model :=
  established.1

theorem established_boundary_dictionary_exposes_all_components
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.SelectedBoundaryGeneratingFunctionalSemanticsAt model ∧
      context.FunctionalDictionaryAt model ∧
        context.SourceGeneratesCorrelatorsAt model ∧
          context.BulkComputesBoundaryCorrelatorsAt model := by
  have route := context.established_dictionary_exposes_complete_route established
  exact
    ⟨established.1, route.2.1, route.2.2.1,
      established.2.2.2.2.2.2.2⟩

theorem established_boundary_dictionary_exposes_complete_setup
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.FunctionalDictionaryAt model :=
  (context.established_dictionary_exposes_complete_route established).2.1

theorem established_boundary_dictionary_exposes_differentiation_bridge
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.DifferentiationBridgeAt model :=
  (context.established_dictionary_exposes_complete_route established).2.2.2

theorem established_boundary_dictionary_exposes_computed_correlators
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.BulkComputesBoundaryCorrelatorsAt model :=
  established.2.2.2.2.2.2.2

theorem established_boundary_dictionary_exposes_complete_route
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    context.BoundaryCorrelatorRouteApplicableAt model :=
  context.established_dictionary_exposes_complete_route established

theorem functional_and_derivative_bridges_establish_full_dictionary
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (selectedSetup :
      context.SelectedBoundaryGeneratingFunctionalSetupAt model)
    (dictionary : context.FunctionalDictionaryAt model)
    (generates : context.SourceGeneratesCorrelatorsAt model)
    (differentiation : context.DifferentiationBridgeAt model) :
    context.FullBoundaryDictionaryAt model :=
  context.applicable_route_establishes_full_boundary_dictionary
    (context.dictionary_generation_and_differentiation_make_route_applicable
      selectedSetup dictionary generates differentiation)

theorem established_dictionary_realizes_every_shared_claim
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model) :
    ∀ claim,
      context.BoundaryGeneratingFunctionalClaimHoldsAt model claim := by
  intro claim
  have route := context.established_dictionary_exposes_complete_route established
  cases claim with
  | selectedBoundaryGeneratingFunctionalSemantics => exact established.1
  | functionalDictionary => exact route.2.1
  | sourceGeneratesCorrelators => exact route.2.2.1
  | differentiationBridge => exact route.2.2.2
  | routeApplicable => exact route
  | bulkComputesBoundaryCorrelators =>
      exact established.2.2.2.2.2.2.2
  | fullBoundaryDictionary => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value)
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (selectedSetup :
      context.SelectedBoundaryGeneratingFunctionalSetupAt model)
    (theoryUses :
      interpretation.theoryUsesBoundaryGeneratingFunctionalModel theory model)
    (represents :
      interpretation.boundaryGeneratingFunctionalModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.BoundaryGeneratingFunctionalClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.BoundaryGeneratingFunctionalClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  change
    ((context.toTheoryModelContext interpretation).ModelConclusionsTransferToTheory
      model (boundaryGeneratingFunctionalTheoryAt theory model) ()) ∧
    ((context.toTheoryModelContext interpretation).ModelConclusionsAreWorldSound
      model (boundaryGeneratingFunctionalWorldAt world model) ())
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

/-- Grounding exposes exact selection and the inhabited source-extension setup. -/
theorem theory_model_grounding_exposes_selected_boundary_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedBoundaryGeneratingFunctionalSetupAt model :=
  grounding.1.1.2.1

theorem established_dictionary_and_grounding_establish_theory_model_grounded_dictionary
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (established : context.FullBoundaryDictionaryAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedFullBoundaryDictionaryAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_dictionary_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (grounded :
      context.TheoryModelGroundedFullBoundaryDictionaryAt
        interpretation theory world model) :
    context.BoundaryCorrelatorRouteApplicableAt model :=
  context.established_dictionary_exposes_complete_route grounded.1

theorem grounded_dictionary_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (grounded :
      context.TheoryModelGroundedFullBoundaryDictionaryAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_dictionary_exposes_bulk_computed_correlators
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (grounded :
      context.TheoryModelGroundedFullBoundaryDictionaryAt
        interpretation theory world model) :
    context.BulkComputesBoundaryCorrelatorsAt model :=
  context.established_boundary_dictionary_exposes_computed_correlators
    grounded.1

theorem grounded_dictionary_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryGeneratingFunctionalInterpretation
        Theory World Source BulkConfiguration Variation Value}
    {theory : Theory}
    {world : World}
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (grounded :
      context.TheoryModelGroundedFullBoundaryDictionaryAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (boundaryGeneratingFunctionalTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (boundaryGeneratingFunctionalWorldAt world model)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨grounded.1.1,
      context.established_dictionary_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    grounded_model_conclusion_is_theory_and_world_sound
      (context.toTheoryModelContext interpretation)
      model (boundaryGeneratingFunctionalTheoryAt theory model)
      (boundaryGeneratingFunctionalWorldAt world model)
      claim () ⟨modelConclusion, grounded.2.1, grounded.2.2⟩

inductive DictionarySide where
  | boundary
  | bulk
deriving DecidableEq, Repr

def functionalPredictionContext
    (model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value) :
    PhysicsLogic.Philosophy.Representation.PredictionContext
      DictionarySide Unit (Source × BulkConfiguration) Value where
  observableIn pair _ :=
    model.sourceAdmissible pair.1 ∧
      model.extendsBoundaryData pair.1 pair.2
  predicts
    | .boundary, pair, value =>
        model.boundaryGeneratingFunctional pair.1 = value
    | .bulk, pair, value =>
        model.onShellBulkFunctional pair.2 = value

theorem functional_dictionary_realizes_empirical_equivalence
    {model :
      BoundaryGeneratingFunctionalCalculationModel
        Source BulkConfiguration Variation Value}
    (dictionary : context.FunctionalDictionaryAt model) :
    (functionalPredictionContext model).EmpiricallyEquivalent
      .boundary .bulk () (fun pair => pair = (model.source, model.bulk)) := by
  refine ⟨?_, ?_⟩
  · exact
      ⟨(model.source, model.bulk),
        model.boundaryGeneratingFunctional model.source,
        rfl, dictionary.1, rfl, dictionary.2.symm⟩
  intro pair inSector observableIn value
  subst pair
  exact
    ⟨fun boundaryPrediction =>
        dictionary.2.symm.trans boundaryPrediction,
      fun bulkPrediction =>
        dictionary.2.trans bulkPrediction⟩

namespace Countermodels

def equalFunctionalsWithoutDerivativeTransfer :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => true
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => false
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

theorem functional_equality_does_not_supply_differentiation_bridge :
    equalFunctionalsWithoutDerivativeTransfer.FunctionalDictionaryAt
        equalFunctionalsWithoutDerivativeTransfer.calculationModel ∧
      ¬equalFunctionalsWithoutDerivativeTransfer.DifferentiationBridgeAt
        equalFunctionalsWithoutDerivativeTransfer.calculationModel := by
  constructor
  · exact ⟨⟨trivial, trivial⟩, rfl⟩
  · intro bridge
    have equality := bridge ⟨⟨trivial, trivial⟩, rfl⟩ ()
    cases equality

def vacuousDifferentiationWithoutDictionary :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => false
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => false
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => False
  extendsBoundaryData := fun _ _ => False

def vacuousDifferentiationWithoutDictionaryModel :
    BoundaryGeneratingFunctionalCalculationModel Unit Unit Unit Bool :=
  vacuousDifferentiationWithoutDictionary.calculationModel

theorem differentiation_bridge_can_be_vacuous_without_dictionary :
    vacuousDifferentiationWithoutDictionary.DifferentiationBridgeAt
        vacuousDifferentiationWithoutDictionary.calculationModel ∧
      ¬vacuousDifferentiationWithoutDictionary.FunctionalDictionaryAt
        vacuousDifferentiationWithoutDictionary.calculationModel ∧
      ¬vacuousDifferentiationWithoutDictionary.BoundaryCorrelatorRouteApplicableAt
        vacuousDifferentiationWithoutDictionary.calculationModel ∧
      ¬vacuousDifferentiationWithoutDictionary.FullBoundaryDictionaryAt
        vacuousDifferentiationWithoutDictionary.calculationModel := by
  simp [DifferentiationBridgeAt, FunctionalDictionaryAt,
    BoundarySourceModelSetupAt, SelectedBoundaryGeneratingFunctionalSetupAt,
    BoundaryCorrelatorRouteApplicableAt, FullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    calculationModel, modelAt,
    vacuousDifferentiationWithoutDictionary]

/--
An implication-valued derivative bridge can hold vacuously without any
admissible source or bulk extension, so it is not a direct boundary
dictionary.
-/
theorem differentiation_bridge_without_dictionary_is_not_directly_nonvacuous :
    vacuousDifferentiationWithoutDictionary.DifferentiationBridgeAt
        vacuousDifferentiationWithoutDictionaryModel ∧
      ¬(vacuousDifferentiationWithoutDictionaryModel
        |>.NonvacuousFullBoundaryDictionaryAt) := by
  refine ⟨differentiation_bridge_can_be_vacuous_without_dictionary.1, ?_⟩
  intro nonvacuous
  exact nonvacuous.2.1

def generationWithoutDerivativeTransfer :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => true
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => false
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

theorem source_generation_does_not_supply_differentiation_bridge :
    generationWithoutDerivativeTransfer.FunctionalDictionaryAt
        generationWithoutDerivativeTransfer.calculationModel ∧
      generationWithoutDerivativeTransfer.SourceGeneratesCorrelatorsAt
        generationWithoutDerivativeTransfer.calculationModel ∧
      ¬generationWithoutDerivativeTransfer.DifferentiationBridgeAt
        generationWithoutDerivativeTransfer.calculationModel ∧
      ¬generationWithoutDerivativeTransfer.BoundaryCorrelatorRouteApplicableAt
        generationWithoutDerivativeTransfer.calculationModel := by
  refine ⟨⟨⟨trivial, trivial⟩, rfl⟩, (fun _ => rfl), ?_, ?_⟩
  · intro bridge
    have equality := bridge ⟨⟨trivial, trivial⟩, rfl⟩ ()
    cases equality
  · intro applicable
    have equality := applicable.2.2.2 applicable.2.1 ()
    cases equality

def derivativeAgreementWithoutBoundaryExtension :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Unit where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => ()
  onShellBulkFunctional := fun _ => ()
  boundaryFunctionalDerivative := fun _ _ => ()
  onShellBulkDerivative := fun _ _ => ()
  boundaryCorrelator := fun _ _ => ()
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => False

theorem derivative_agreement_does_not_supply_boundary_extension :
    derivativeAgreementWithoutBoundaryExtension.SourceGeneratesCorrelatorsAt
        derivativeAgreementWithoutBoundaryExtension.calculationModel ∧
      derivativeAgreementWithoutBoundaryExtension.BulkComputesBoundaryCorrelatorsAt
        derivativeAgreementWithoutBoundaryExtension.calculationModel ∧
      ¬derivativeAgreementWithoutBoundaryExtension.FunctionalDictionaryAt
        derivativeAgreementWithoutBoundaryExtension.calculationModel := by
  exact
    ⟨fun _ => rfl, fun _ => rfl,
      by
        intro dictionary
        exact dictionary.1.2⟩

def matchingCorrelatorsWithoutFunctionalEquality :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => false
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => true
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

theorem matching_correlators_do_not_prove_functional_dictionary :
    matchingCorrelatorsWithoutFunctionalEquality.BulkComputesBoundaryCorrelatorsAt
        matchingCorrelatorsWithoutFunctionalEquality.calculationModel ∧
      ¬matchingCorrelatorsWithoutFunctionalEquality.FunctionalDictionaryAt
        matchingCorrelatorsWithoutFunctionalEquality.calculationModel := by
  constructor
  · intro _
    rfl
  · intro dictionary
    cases dictionary.2

def oneSourceOnly :
    BoundaryGeneratingFunctionalContext Bool Unit Unit Unit where
  selectedSource := true
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => ()
  onShellBulkFunctional := fun _ => ()
  boundaryFunctionalDerivative := fun _ _ => ()
  onShellBulkDerivative := fun _ _ => ()
  boundaryCorrelator := fun _ _ => ()
  sourceAdmissible := fun source => source = true
  extendsBoundaryData := fun source _ => source = true

def unselectedSourceModel := oneSourceOnly.modelAt false ()

theorem established_dictionary_for_one_source_does_not_transfer_to_another :
    oneSourceOnly.FullBoundaryDictionaryAt oneSourceOnly.calculationModel ∧
      ¬oneSourceOnly.FullBoundaryDictionaryAt unselectedSourceModel := by
  constructor
  · exact
      ⟨rfl, ⟨()⟩, rfl, rfl, rfl, (fun _ => rfl),
        (fun _ => rfl), (fun _ => rfl)⟩
  · intro established
    have selected := congrArg
      BoundaryGeneratingFunctionalCalculationModel.source established.1
    cases selected

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedDictionary :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Unit where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => ()
  onShellBulkFunctional := fun _ => ()
  boundaryFunctionalDerivative := fun _ _ => ()
  onShellBulkDerivative := fun _ _ => ()
  boundaryCorrelator := fun _ _ => ()
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

theorem completed_dictionary_result :
    completedDictionary.FullBoundaryDictionaryAt
      completedDictionary.calculationModel :=
  ⟨rfl, ⟨()⟩, trivial, trivial, rfl, (fun _ => rfl),
    (fun _ => rfl), (fun _ => rfl)⟩

theorem completed_dictionary_route_realizes_structural_explanation :
    completedDictionary.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
      completedDictionary.calculationModel := by
  apply
    completedDictionary
      |>.applicable_route_realizes_structural_boundary_generating_functional_explanation
  exact
    completedDictionary.established_dictionary_exposes_complete_route
      completed_dictionary_result

/-!
A completed full dictionary, reconstructed route, and ordinary structural
explanation do not manufacture the paper-local derivation that produced the
functional and derivative identification.
-/
theorem
    completed_dictionary_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedDictionary.FullBoundaryDictionaryAt
        completedDictionary.calculationModel ∧
      completedDictionary.BoundaryCorrelatorRouteApplicableAt
          completedDictionary.calculationModel ∧
        completedDictionary.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
            completedDictionary.calculationModel ∧
          ¬(completedDictionary
            |>.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
              completedDictionary.calculationModel ()
                (fun _ : Unit => False)) := by
  have route :=
    completedDictionary.established_dictionary_exposes_complete_route
      completed_dictionary_result
  have ordinary :=
    completedDictionary
      |>.applicable_route_realizes_structural_boundary_generating_functional_explanation
        route
  refine ⟨completed_dictionary_result, route, ordinary, ?_⟩
  intro sourced
  exact
    completedDictionary
      |>.source_structural_boundary_generating_functional_explanation_exposes_derivation
        completedDictionary.calculationModel sourced

def theoryRejectsCompletedDictionary :
    BoundaryGeneratingFunctionalInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesBoundaryGeneratingFunctionalModel := fun _ _ => True
  boundaryGeneratingFunctionalModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .fullBoundaryDictionary
  physicalClaim := fun _ _ _ => True

theorem completed_dictionary_does_not_supply_theory_model_grounding :
    completedDictionary.FullBoundaryDictionaryAt
        completedDictionary.calculationModel ∧
      ¬completedDictionary.TheoryModelGroundingAt
        theoryRejectsCompletedDictionary
        .selected .selected completedDictionary.calculationModel := by
  refine ⟨completed_dictionary_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      BoundaryGeneratingFunctionalClaim.fullBoundaryDictionary
      ⟨rfl, completed_dictionary_result⟩
  exact transferred.2 rfl

def noBoundaryDictionary :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => false
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => false
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => False
  extendsBoundaryData := fun _ _ => False

def allBoundaryClaimsDeclaredTrue :
    BoundaryGeneratingFunctionalInterpretation
      TestTheory TestWorld Unit Unit Unit Bool where
  theoryUsesBoundaryGeneratingFunctionalModel := fun _ _ => True
  boundaryGeneratingFunctionalModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- All direct dictionary outputs with no admissible source extension. -/
def outputsWithoutSelectedBoundarySetup :
    BoundaryGeneratingFunctionalContext Unit Unit Unit Bool where
  selectedSource := ()
  selectedBulk := ()
  boundaryGeneratingFunctional := fun _ => true
  onShellBulkFunctional := fun _ => true
  boundaryFunctionalDerivative := fun _ _ => true
  onShellBulkDerivative := fun _ _ => true
  boundaryCorrelator := fun _ _ => true
  sourceAdmissible := fun _ => False
  extendsBoundaryData := fun _ _ => False

def outputsWithoutSelectedBoundarySetupModel :
    BoundaryGeneratingFunctionalCalculationModel Unit Unit Unit Bool :=
  outputsWithoutSelectedBoundarySetup.calculationModel

/-- Direct outputs cannot replace an inhabited selected source extension. -/
theorem boundary_dictionary_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedBoundarySetupModel.FullBoundaryDictionaryOutputsAt ∧
      ¬(outputsWithoutSelectedBoundarySetup
        |>.SelectedBoundaryGeneratingFunctionalSetupAt
          outputsWithoutSelectedBoundarySetupModel) ∧
      ¬outputsWithoutSelectedBoundarySetup.TheoryModelGroundingAt
        allBoundaryClaimsDeclaredTrue .selected .selected
          outputsWithoutSelectedBoundarySetupModel := by
  have outputs :
      outputsWithoutSelectedBoundarySetupModel
        |>.FullBoundaryDictionaryOutputsAt := by
    simp [BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
      outputsWithoutSelectedBoundarySetupModel,
      calculationModel, modelAt, outputsWithoutSelectedBoundarySetup]
  have noSetup :
      ¬(outputsWithoutSelectedBoundarySetup
        |>.SelectedBoundaryGeneratingFunctionalSetupAt
          outputsWithoutSelectedBoundarySetupModel) := by
    intro setup
    exact setup.2.2.1
  refine ⟨outputs, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (outputsWithoutSelectedBoundarySetup
      |>.theory_model_grounding_exposes_selected_boundary_setup grounding)

def declaredGroundingWithoutCorrelatorRoute :
    equalFunctionalsWithoutDerivativeTransfer.TheoryModelGroundingAt
      allBoundaryClaimsDeclaredTrue .selected .selected
        equalFunctionalsWithoutDerivativeTransfer.calculationModel := by
  apply
    equalFunctionalsWithoutDerivativeTransfer
      |>.theory_model_inputs_establish_grounding
        allBoundaryClaimsDeclaredTrue
  · exact ⟨rfl, ⟨()⟩, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_correlator_route :
    equalFunctionalsWithoutDerivativeTransfer.TheoryModelGroundingAt
        allBoundaryClaimsDeclaredTrue .selected .selected
          equalFunctionalsWithoutDerivativeTransfer.calculationModel ∧
      ¬equalFunctionalsWithoutDerivativeTransfer.BoundaryCorrelatorRouteApplicableAt
        equalFunctionalsWithoutDerivativeTransfer.calculationModel := by
  refine ⟨declaredGroundingWithoutCorrelatorRoute, ?_⟩
  intro route
  exact
    functional_equality_does_not_supply_differentiation_bridge.2
      route.2.2.2

theorem theory_and_world_dictionary_claims_do_not_reconstruct_technical_route :
    let model := noBoundaryDictionary.calculationModel
    let semantics :=
      noBoundaryDictionary.toTheoryModelContext
        allBoundaryClaimsDeclaredTrue
    semantics.theoryEntails
        (boundaryGeneratingFunctionalTheoryAt TestTheory.selected model)
        .fullBoundaryDictionary () ∧
      semantics.trueIn
          (boundaryGeneratingFunctionalWorldAt TestWorld.selected model)
          .fullBoundaryDictionary () ∧
        ¬noBoundaryDictionary.BoundaryCorrelatorRouteApplicableAt model := by
  exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun route => route.2.1.1.1⟩

def selectedSemanticsSensitive :
    BoundaryGeneratingFunctionalContext Bool Bool Bool Bool where
  selectedSource := false
  selectedBulk := false
  boundaryGeneratingFunctional := fun source => source
  onShellBulkFunctional := fun bulk => bulk
  boundaryFunctionalDerivative := fun source variation => source && variation
  onShellBulkDerivative := fun bulk variation => bulk && variation
  boundaryCorrelator := fun source variation => source && variation
  sourceAdmissible := fun source => source = false
  extendsBoundaryData := fun source bulk =>
    source = false ∧ bulk = false

def selectedSemanticsModel := selectedSemanticsSensitive.calculationModel

def changedSourceModel :=
  { selectedSemanticsModel with source := true }

def changedBulkModel :=
  { selectedSemanticsModel with bulk := true }

def changedBoundaryFunctionalModel :=
  { selectedSemanticsModel with
      boundaryGeneratingFunctional := fun _ => true }

def changedOnShellFunctionalModel :=
  { selectedSemanticsModel with
      onShellBulkFunctional := fun _ => true }

def changedBoundaryDerivativeModel :=
  { selectedSemanticsModel with
      boundaryFunctionalDerivative := fun _ _ => true }

def changedOnShellDerivativeModel :=
  { selectedSemanticsModel with
      onShellBulkDerivative := fun _ _ => true }

def changedBoundaryCorrelatorModel :=
  { selectedSemanticsModel with
      boundaryCorrelator := fun _ _ => true }

def changedSourceAdmissibilityModel :=
  { selectedSemanticsModel with
      sourceAdmissible := fun _ => False }

def changedBoundaryExtensionModel :=
  { selectedSemanticsModel with
      extendsBoundaryData := fun _ _ => False }

theorem selected_boundary_generating_functional_components_are_not_semantically_inert :
    selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedSourceModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedBulkModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedBoundaryFunctionalModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedOnShellFunctionalModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedBoundaryDerivativeModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedOnShellDerivativeModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedBoundaryCorrelatorModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedSourceAdmissibilityModel ∧
      ¬selectedSemanticsSensitive.SelectedBoundaryGeneratingFunctionalSemanticsAt
        changedBoundaryExtensionModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      BoundaryGeneratingFunctionalCalculationModel.source selected
    cases changed
  · intro selected
    have changed := congrArg
      BoundaryGeneratingFunctionalCalculationModel.bulk selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.boundaryGeneratingFunctional false) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.onShellBulkFunctional false) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.boundaryFunctionalDerivative false false) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.onShellBulkDerivative false false) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.boundaryCorrelator false false) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.sourceAdmissible false) selected
    simp [changedSourceAdmissibilityModel, selectedSemanticsModel,
      selectedSemanticsSensitive, calculationModel, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.extendsBoundaryData false false) selected
    simp [changedBoundaryExtensionModel, selectedSemanticsModel,
      selectedSemanticsSensitive, calculationModel, modelAt] at changed

theorem selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary :
    selectedSemanticsModel.NonvacuousFullBoundaryDictionaryAt := by
  refine ⟨⟨false⟩, ?_⟩
  simp [BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    selectedSemanticsModel, selectedSemanticsSensitive, calculationModel,
    modelAt]

inductive SelectedBoundaryGeneratingFunctionalIndex where
  | source
  | bulk
deriving DecidableEq, Repr

def mutateSelectedBoundaryGeneratingFunctionalIndex :
    SelectedBoundaryGeneratingFunctionalIndex →
      BoundaryGeneratingFunctionalCalculationModel Bool Bool Bool Bool
  | .source => changedSourceModel
  | .bulk => changedBulkModel

inductive BoundaryGeneratingFunctionalRetainedFamily where
  | boundaryFunctional
  | onShellFunctional
  | boundaryDerivative
  | onShellDerivative
  | boundaryCorrelator
  | sourceAdmissibility
  | boundaryExtension
deriving DecidableEq, Repr

def mutateBoundaryGeneratingFunctionalRetainedFamily :
    BoundaryGeneratingFunctionalRetainedFamily →
      BoundaryGeneratingFunctionalCalculationModel Bool Bool Bool Bool
  | .boundaryFunctional => changedBoundaryFunctionalModel
  | .onShellFunctional => changedOnShellFunctionalModel
  | .boundaryDerivative => changedBoundaryDerivativeModel
  | .onShellDerivative => changedOnShellDerivativeModel
  | .boundaryCorrelator => changedBoundaryCorrelatorModel
  | .sourceAdmissibility => changedSourceAdmissibilityModel
  | .boundaryExtension => changedBoundaryExtensionModel

theorem both_selected_boundary_dictionary_indices_change_direct_semantics
    (index : SelectedBoundaryGeneratingFunctionalIndex) :
    selectedSemanticsModel.NonvacuousFullBoundaryDictionaryAt ∧
      ¬((mutateSelectedBoundaryGeneratingFunctionalIndex index)
        |>.NonvacuousFullBoundaryDictionaryAt) := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary,
      ?_⟩
  cases index <;>
    simp [mutateSelectedBoundaryGeneratingFunctionalIndex,
      changedSourceModel, changedBulkModel,
      BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
      BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
      selectedSemanticsModel, selectedSemanticsSensitive, calculationModel,
      modelAt]

theorem all_seven_boundary_dictionary_families_change_direct_semantics
    (family : BoundaryGeneratingFunctionalRetainedFamily) :
    selectedSemanticsModel.NonvacuousFullBoundaryDictionaryAt ∧
      ¬((mutateBoundaryGeneratingFunctionalRetainedFamily family)
        |>.NonvacuousFullBoundaryDictionaryAt) := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary,
      ?_⟩
  cases family <;>
    simp [mutateBoundaryGeneratingFunctionalRetainedFamily,
      changedBoundaryFunctionalModel, changedOnShellFunctionalModel,
      changedBoundaryDerivativeModel, changedOnShellDerivativeModel,
      changedBoundaryCorrelatorModel, changedSourceAdmissibilityModel,
      changedBoundaryExtensionModel,
      BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
      BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
      selectedSemanticsModel, selectedSemanticsSensitive, calculationModel,
      modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalBoundaryDictionarySource where
  | gubserKlebanovPolyakov1998MinimumAction
  | witten1998StringPartitionBoundaryPrescription
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionaryPrescription where
  | connectedMinimumClassicalAction
  | fullPartitionFunctionWithEuclideanSaddle
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionaryGeometry where
  | cutoffPoincareAdSFive
  | euclideanAdSFiveMassiveScalar
  | thermalCircleTimesThreeSphere
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionarySaddle where
  | regularPoincareBulkSolution
  | regularEuclideanMassiveScalar
  | thermalAdS
  | euclideanAdSBlackHole
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionarySpinStructure where
  | notThermal
  | antiperiodicThermalTrace
  | periodicSupersymmetricIndex
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionarySourceBridge where
  | gkpConnectedFunctionalEqualsMinimumClassicalAction
  | gkpCutoffBoundaryIsAtAdSRadius
  | gkpRegularInteriorAndBoundaryFluxAreIndependent
  | gkpLargeRankAndStrongCouplingSuppressDifferentCorrections
  | gkpNonanalyticFluxSurvivesAnalyticContactTerms
  | wittenCFTPartitionEqualsFullBulkPartition
  | wittenClassicalSaddleHasNegativeEuclideanExponent
  | wittenConnectedLogAndEffectiveActionHaveOppositeSigns
  | wittenLargerMassDimensionRootFixesSourceWeylWeight
  | wittenRegulatorAndContactSubtractionAreIndependent
  | wittenBoundaryFillingsAreSummedBeforeSaddleDominance
  | wittenContractibleThermalCircleRequiresAntiperiodicFermions
  | wittenHawkingPageTransitionRequiresCrossingAtLargeRank
deriving DecidableEq, Repr

inductive PhysicalBoundaryDictionaryInterpretiveClaim where
  | selectedSourceBoundaryDictionaryIsEstablished
  | gkpClassicalMinimumProvesFiniteRankStringDuality
  | gkpStrongCouplingCalculationControlsEveryCoupling
  | analyticContactTermDeterminesSeparatedPointCorrelator
  | wittenPartitionEqualityAutomaticallyFixesAllCorrelators
  | wittenBoundaryHasOneGloballyUniqueBulkFilling
  | periodicIndexIncludesContractibleBlackHoleSaddle
  | blackHoleDominatesAtEveryTemperature
  | compactBoundaryHasFiniteRankThermalPhaseTransition
deriving DecidableEq, Repr

structure PhysicalBoundaryDictionaryReadout where
  source : PhysicalBoundaryDictionarySource
  prescription : PhysicalBoundaryDictionaryPrescription
  geometry : PhysicalBoundaryDictionaryGeometry
  selectedSaddle : PhysicalBoundaryDictionarySaddle
  spinStructure : PhysicalBoundaryDictionarySpinStructure
  boundaryDimension : Nat
  bulkDimension : Nat
  adsRadius : ℚ
  radialCutoff : ℚ
  boundarySourceValue : ℚ
  bulkBoundaryCoefficient : ℚ
  operatorOnePointValue : ℚ
  integratedSourceCoupling : ℚ
  boundaryPartitionFunction : ℚ
  bulkPartitionFunction : ℚ
  connectedGeneratingFunctional : ℚ
  classicalOnShellAction : ℚ
  euclideanEffectiveAction : ℚ
  classicalSaddleExponent : ℚ
  connectedFunctionalDerivative : ℚ
  onShellActionDerivative : ℚ
  separatedBoundaryCorrelator : ℚ
  scalarMassSquared : ℚ
  scalingDimension : ℚ
  alternateScalingDimension : ℚ
  asymptoticRadialExponent : ℚ
  sourceWeylWeight : ℚ
  breitenlohnerFreedmanLowerBound : ℚ
  separatedPointScalingExponent : ℚ
  momentumPower : ℚ
  nonanalyticFluxCoefficient : ℚ
  analyticContactTermCoefficient : ℚ
  renormalizedSeparatedPointCoefficient : ℚ
  colorRank : Nat
  tHooftCoupling : ℚ
  stringLoopSuppression : ℚ
  alphaPrimeSquaredCorrectionSuppression : ℚ
  stressTensorCentralCharge : ℚ
  thermalInverseTemperature : ℚ
  thermalAdSAction : ℚ
  blackHoleAction : ℚ
  boundarySourceAdmissible : Bool
  interiorRegularityEstablished : Bool
  sourceOperatorPairingEstablished : Bool
  functionalDifferentiationBridgeEstablished : Bool
  radialCutoffRetained : Bool
  localContactTermsSeparated : Bool
  minimumClassicalActionDictionaryEstablished : Bool
  boundaryPartitionEqualityEstablished : Bool
  classicalSaddleExponentialBridgeEstablished : Bool
  connectedLogBridgeEstablished : Bool
  effectiveActionConventionEstablished : Bool
  largeRankApproximationEstablished : Bool
  strongCouplingApproximationEstablished : Bool
  finiteRankExactEquivalenceEstablished : Bool
  allCouplingExactEquivalenceEstablished : Bool
  multipleBulkFillingsAvailable : Bool
  fillingsHaveDistinctTopology : Bool
  selectedThermalCircleContractible : Bool
  antiperiodicSpinExtendsOverBlackHole : Bool
  periodicSpinExtendsOverBlackHole : Bool
  largeRankSaddleDominanceEstablished : Bool
  competingSaddleActionCrossingEstablished : Bool
  finiteRankPartitionAnalytic : Bool
  phaseTransitionOnlyAtLargeRank : Bool
  globallyUniqueFillingClaimed : Bool
  blackHoleDominatesAllTemperaturesClaimed : Bool

def physicalGKP1998MinimumActionReadout : PhysicalBoundaryDictionaryReadout where
  source := .gubserKlebanovPolyakov1998MinimumAction
  prescription := .connectedMinimumClassicalAction
  geometry := .cutoffPoincareAdSFive
  selectedSaddle := .regularPoincareBulkSolution
  spinStructure := .notThermal
  boundaryDimension := 4
  bulkDimension := 5
  adsRadius := 1
  radialCutoff := 1
  boundarySourceValue := 2
  bulkBoundaryCoefficient := 2
  operatorOnePointValue := 3
  integratedSourceCoupling := 6
  boundaryPartitionFunction := 3
  bulkPartitionFunction := 3
  connectedGeneratingFunctional := 2
  classicalOnShellAction := 2
  euclideanEffectiveAction := 2
  classicalSaddleExponent := -2
  connectedFunctionalDerivative := 3
  onShellActionDerivative := 3
  separatedBoundaryCorrelator := 3
  scalarMassSquared := 0
  scalingDimension := 4
  alternateScalingDimension := 0
  asymptoticRadialExponent := 0
  sourceWeylWeight := 0
  breitenlohnerFreedmanLowerBound := -4
  separatedPointScalingExponent := 8
  momentumPower := 4
  nonanalyticFluxCoefficient := -1 / 4
  analyticContactTermCoefficient := 7
  renormalizedSeparatedPointCoefficient := 1
  colorRank := 100
  tHooftCoupling := 100
  stringLoopSuppression := 1 / 10000
  alphaPrimeSquaredCorrectionSuppression := 1 / 100
  stressTensorCentralCharge := 2500
  thermalInverseTemperature := 0
  thermalAdSAction := 0
  blackHoleAction := 0
  boundarySourceAdmissible := true
  interiorRegularityEstablished := true
  sourceOperatorPairingEstablished := true
  functionalDifferentiationBridgeEstablished := true
  radialCutoffRetained := true
  localContactTermsSeparated := true
  minimumClassicalActionDictionaryEstablished := true
  boundaryPartitionEqualityEstablished := false
  classicalSaddleExponentialBridgeEstablished := false
  connectedLogBridgeEstablished := false
  effectiveActionConventionEstablished := false
  largeRankApproximationEstablished := true
  strongCouplingApproximationEstablished := true
  finiteRankExactEquivalenceEstablished := false
  allCouplingExactEquivalenceEstablished := false
  multipleBulkFillingsAvailable := false
  fillingsHaveDistinctTopology := false
  selectedThermalCircleContractible := false
  antiperiodicSpinExtendsOverBlackHole := false
  periodicSpinExtendsOverBlackHole := false
  largeRankSaddleDominanceEstablished := false
  competingSaddleActionCrossingEstablished := false
  finiteRankPartitionAnalytic := true
  phaseTransitionOnlyAtLargeRank := true
  globallyUniqueFillingClaimed := false
  blackHoleDominatesAllTemperaturesClaimed := false

def physicalWitten1998MassiveScalarReadout : PhysicalBoundaryDictionaryReadout where
  source := .witten1998StringPartitionBoundaryPrescription
  prescription := .fullPartitionFunctionWithEuclideanSaddle
  geometry := .euclideanAdSFiveMassiveScalar
  selectedSaddle := .regularEuclideanMassiveScalar
  spinStructure := .notThermal
  boundaryDimension := 4
  bulkDimension := 5
  adsRadius := 1
  radialCutoff := 1 / 100
  boundarySourceValue := 2
  bulkBoundaryCoefficient := 2
  operatorOnePointValue := 3
  integratedSourceCoupling := 6
  boundaryPartitionFunction := 3
  bulkPartitionFunction := 3
  connectedGeneratingFunctional := -2
  classicalOnShellAction := 2
  euclideanEffectiveAction := 2
  classicalSaddleExponent := -2
  connectedFunctionalDerivative := -3
  onShellActionDerivative := 3
  separatedBoundaryCorrelator := -3
  scalarMassSquared := -3
  scalingDimension := 3
  alternateScalingDimension := 1
  asymptoticRadialExponent := -1
  sourceWeylWeight := 1
  breitenlohnerFreedmanLowerBound := -4
  separatedPointScalingExponent := 6
  momentumPower := 2
  nonanalyticFluxCoefficient := 1
  analyticContactTermCoefficient := 7
  renormalizedSeparatedPointCoefficient := 1
  colorRank := 100
  tHooftCoupling := 100
  stringLoopSuppression := 1 / 10000
  alphaPrimeSquaredCorrectionSuppression := 1 / 100
  stressTensorCentralCharge := 2500
  thermalInverseTemperature := 0
  thermalAdSAction := 0
  blackHoleAction := 0
  boundarySourceAdmissible := true
  interiorRegularityEstablished := true
  sourceOperatorPairingEstablished := true
  functionalDifferentiationBridgeEstablished := true
  radialCutoffRetained := true
  localContactTermsSeparated := true
  minimumClassicalActionDictionaryEstablished := false
  boundaryPartitionEqualityEstablished := true
  classicalSaddleExponentialBridgeEstablished := true
  connectedLogBridgeEstablished := true
  effectiveActionConventionEstablished := true
  largeRankApproximationEstablished := true
  strongCouplingApproximationEstablished := true
  finiteRankExactEquivalenceEstablished := false
  allCouplingExactEquivalenceEstablished := false
  multipleBulkFillingsAvailable := false
  fillingsHaveDistinctTopology := false
  selectedThermalCircleContractible := false
  antiperiodicSpinExtendsOverBlackHole := false
  periodicSpinExtendsOverBlackHole := false
  largeRankSaddleDominanceEstablished := false
  competingSaddleActionCrossingEstablished := false
  finiteRankPartitionAnalytic := true
  phaseTransitionOnlyAtLargeRank := true
  globallyUniqueFillingClaimed := false
  blackHoleDominatesAllTemperaturesClaimed := false

def physicalWitten1998HighTemperatureBlackHoleReadout :=
  { physicalWitten1998MassiveScalarReadout with
      geometry := .thermalCircleTimesThreeSphere
      selectedSaddle := .euclideanAdSBlackHole
      spinStructure := .antiperiodicThermalTrace
      thermalInverseTemperature := 1
      thermalAdSAction := 2
      blackHoleAction := 1
      multipleBulkFillingsAvailable := true
      fillingsHaveDistinctTopology := true
      selectedThermalCircleContractible := true
      antiperiodicSpinExtendsOverBlackHole := true
      periodicSpinExtendsOverBlackHole := false
      largeRankSaddleDominanceEstablished := true
      competingSaddleActionCrossingEstablished := true }

def physicalWitten1998LowTemperatureThermalAdSReadout :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      selectedSaddle := .thermalAdS
      thermalInverseTemperature := 2
      thermalAdSAction := 1
      blackHoleAction := 2
      selectedThermalCircleContractible := false }

def PhysicalCommonBoundaryDictionaryAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  selectedSemanticsModel.NonvacuousFullBoundaryDictionaryAt ∧
    readout.boundaryDimension = 4 ∧
      readout.bulkDimension = readout.boundaryDimension + 1 ∧
        0 < readout.adsRadius ∧
          0 < readout.radialCutoff ∧
            readout.boundarySourceAdmissible = true ∧
              readout.boundarySourceValue = readout.bulkBoundaryCoefficient ∧
                readout.interiorRegularityEstablished = true ∧
                  readout.sourceOperatorPairingEstablished = true ∧
                    readout.integratedSourceCoupling =
                        readout.boundarySourceValue *
                          readout.operatorOnePointValue ∧
                      readout.functionalDifferentiationBridgeEstablished = true ∧
                        readout.separatedBoundaryCorrelator =
                            readout.connectedFunctionalDerivative ∧
                          readout.radialCutoffRetained = true ∧
                            readout.localContactTermsSeparated = true ∧
                              readout.renormalizedSeparatedPointCoefficient ≠
                                readout.analyticContactTermCoefficient

def PhysicalBoundaryScalarDimensionAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  PhysicalCommonBoundaryDictionaryAt readout ∧
    readout.breitenlohnerFreedmanLowerBound =
        -((readout.boundaryDimension : ℚ) ^ 2) / 4 ∧
      readout.breitenlohnerFreedmanLowerBound ≤ readout.scalarMassSquared ∧
        readout.scalingDimension *
              (readout.scalingDimension -
                (readout.boundaryDimension : ℚ)) =
            readout.scalarMassSquared ∧
          readout.alternateScalingDimension *
                (readout.alternateScalingDimension -
                  (readout.boundaryDimension : ℚ)) =
              readout.scalarMassSquared ∧
            readout.alternateScalingDimension < readout.scalingDimension ∧
              readout.sourceWeylWeight =
                  (readout.boundaryDimension : ℚ) -
                    readout.scalingDimension ∧
                readout.asymptoticRadialExponent =
                    -readout.sourceWeylWeight ∧
                  readout.separatedPointScalingExponent =
                    2 * readout.scalingDimension

def PhysicalGKPMinimumActionAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  readout.source = .gubserKlebanovPolyakov1998MinimumAction ∧
    readout.prescription = .connectedMinimumClassicalAction ∧
      readout.geometry = .cutoffPoincareAdSFive ∧
        readout.selectedSaddle = .regularPoincareBulkSolution ∧
          PhysicalBoundaryScalarDimensionAt readout ∧
            readout.radialCutoff = readout.adsRadius ∧
              readout.scalarMassSquared = 0 ∧
                readout.scalingDimension = 4 ∧
                  readout.momentumPower = 4 ∧
                    readout.nonanalyticFluxCoefficient = -1 / 4 ∧
                      readout.minimumClassicalActionDictionaryEstablished = true ∧
                        readout.connectedGeneratingFunctional =
                            readout.classicalOnShellAction ∧
                          readout.connectedFunctionalDerivative =
                              readout.onShellActionDerivative ∧
                            1 < readout.colorRank ∧
                              1 < readout.tHooftCoupling ∧
                                readout.largeRankApproximationEstablished = true ∧
                                  readout.strongCouplingApproximationEstablished =
                                      true ∧
                                    readout.stringLoopSuppression *
                                          (readout.colorRank : ℚ) *
                                          (readout.colorRank : ℚ) = 1 ∧
                                      readout.alphaPrimeSquaredCorrectionSuppression *
                                          readout.tHooftCoupling = 1 ∧
                                        readout.stressTensorCentralCharge =
                                            (readout.colorRank : ℚ) *
                                              (readout.colorRank : ℚ) / 4 ∧
                                          readout.boundaryPartitionEqualityEstablished =
                                              false ∧
                                            readout.finiteRankExactEquivalenceEstablished =
                                                false ∧
                                              readout.allCouplingExactEquivalenceEstablished =
                                                false

def PhysicalWittenPartitionPrescriptionAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  readout.source = .witten1998StringPartitionBoundaryPrescription ∧
    readout.prescription = .fullPartitionFunctionWithEuclideanSaddle ∧
      PhysicalBoundaryScalarDimensionAt readout ∧
        readout.boundaryPartitionEqualityEstablished = true ∧
          readout.boundaryPartitionFunction = readout.bulkPartitionFunction ∧
            readout.classicalSaddleExponentialBridgeEstablished = true ∧
              readout.classicalSaddleExponent = -readout.classicalOnShellAction ∧
                readout.connectedLogBridgeEstablished = true ∧
                  readout.connectedGeneratingFunctional =
                      -readout.classicalOnShellAction ∧
                    readout.effectiveActionConventionEstablished = true ∧
                      readout.euclideanEffectiveAction =
                          readout.classicalOnShellAction ∧
                        readout.euclideanEffectiveAction =
                            -readout.connectedGeneratingFunctional ∧
                          readout.connectedFunctionalDerivative =
                              -readout.onShellActionDerivative ∧
                            readout.minimumClassicalActionDictionaryEstablished =
                                false ∧
                              readout.finiteRankExactEquivalenceEstablished = false ∧
                                readout.allCouplingExactEquivalenceEstablished =
                                    false ∧
                                  readout.globallyUniqueFillingClaimed = false

def PhysicalWittenMassiveScalarAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  PhysicalWittenPartitionPrescriptionAt readout ∧
    readout.geometry = .euclideanAdSFiveMassiveScalar ∧
      readout.selectedSaddle = .regularEuclideanMassiveScalar ∧
        readout.spinStructure = .notThermal ∧
          readout.scalarMassSquared = -3 ∧
            readout.scalingDimension = 3 ∧
              readout.alternateScalingDimension = 1 ∧
                readout.sourceWeylWeight = 1 ∧
                  readout.asymptoticRadialExponent = -1 ∧
                    readout.separatedPointScalingExponent = 6

def PhysicalWittenThermalSaddleAt
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  PhysicalWittenPartitionPrescriptionAt readout ∧
    readout.geometry = .thermalCircleTimesThreeSphere ∧
      0 < readout.thermalInverseTemperature ∧
        readout.spinStructure = .antiperiodicThermalTrace ∧
          readout.multipleBulkFillingsAvailable = true ∧
            readout.fillingsHaveDistinctTopology = true ∧
              readout.antiperiodicSpinExtendsOverBlackHole = true ∧
                readout.periodicSpinExtendsOverBlackHole = false ∧
                  readout.largeRankSaddleDominanceEstablished = true ∧
                    readout.competingSaddleActionCrossingEstablished = true ∧
                      readout.finiteRankPartitionAnalytic = true ∧
                        readout.phaseTransitionOnlyAtLargeRank = true ∧
                          readout.blackHoleDominatesAllTemperaturesClaimed =
                              false ∧
                            ((readout.selectedSaddle = .euclideanAdSBlackHole ∧
                                  readout.selectedThermalCircleContractible = true ∧
                                  readout.blackHoleAction <
                                    readout.thermalAdSAction) ∨
                              (readout.selectedSaddle = .thermalAdS ∧
                                  readout.selectedThermalCircleContractible =
                                    false ∧
                                  readout.thermalAdSAction <
                                    readout.blackHoleAction))

def PhysicalSourceBoundaryDictionaryAt
    (source : PhysicalBoundaryDictionarySource)
    (readout : PhysicalBoundaryDictionaryReadout) : Prop :=
  readout.source = source ∧
    ((source = .gubserKlebanovPolyakov1998MinimumAction ∧
        PhysicalGKPMinimumActionAt readout) ∨
      (source = .witten1998StringPartitionBoundaryPrescription ∧
        PhysicalWittenPartitionPrescriptionAt readout))

def physicalBoundaryDictionaryInterpretationPossibility :
    PossibilityStatusContext
      PhysicalBoundaryDictionaryInterpretiveClaim
        PhysicalBoundaryDictionarySource where
  consideredPossibleAt
    | .gkpClassicalMinimumProvesFiniteRankStringDuality,
        .gubserKlebanovPolyakov1998MinimumAction => True
    | .gkpStrongCouplingCalculationControlsEveryCoupling,
        .gubserKlebanovPolyakov1998MinimumAction => True
    | .analyticContactTermDeterminesSeparatedPointCorrelator,
        .gubserKlebanovPolyakov1998MinimumAction => True
    | .wittenPartitionEqualityAutomaticallyFixesAllCorrelators,
        .witten1998StringPartitionBoundaryPrescription => True
    | .wittenBoundaryHasOneGloballyUniqueBulkFilling,
        .witten1998StringPartitionBoundaryPrescription => True
    | .periodicIndexIncludesContractibleBlackHoleSaddle,
        .witten1998StringPartitionBoundaryPrescription => True
    | .blackHoleDominatesAtEveryTemperature,
        .witten1998StringPartitionBoundaryPrescription => True
    | .compactBoundaryHasFiniteRankThermalPhaseTransition,
        .witten1998StringPartitionBoundaryPrescription => True
    | _, _ => False

def physicalBoundaryDictionaryInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalBoundaryDictionaryInterpretiveClaim
        PhysicalBoundaryDictionarySource where
  establishedAt claim _ :=
    claim = .selectedSourceBoundaryDictionaryIsEstablished

def physicalGKPRankOneControl :=
  { physicalGKP1998MinimumActionReadout with colorRank := 1 }

def physicalGKPWeakCouplingControl :=
  { physicalGKP1998MinimumActionReadout with tHooftCoupling := 1 }

def physicalGKPMissingInteriorRegularityControl :=
  { physicalGKP1998MinimumActionReadout with
      interiorRegularityEstablished := false }

def physicalGKPZeroCutoffControl :=
  { physicalGKP1998MinimumActionReadout with radialCutoff := 0 }

def physicalGKPWrongCutoffSurfaceControl :=
  { physicalGKP1998MinimumActionReadout with radialCutoff := 1 / 100 }

def physicalGKPMissingDifferentiationBridgeControl :=
  { physicalGKP1998MinimumActionReadout with
      functionalDifferentiationBridgeEstablished := false }

def physicalGKPWrongMasslessDimensionControl :=
  { physicalGKP1998MinimumActionReadout with scalingDimension := 3 }

def physicalGKPWrongNonanalyticFluxControl :=
  { physicalGKP1998MinimumActionReadout with
      nonanalyticFluxCoefficient := -1 / 2 }

def physicalGKPUnseparatedContactTermControl :=
  { physicalGKP1998MinimumActionReadout with
      localContactTermsSeparated := false }

def physicalGKPWrongLoopSuppressionControl :=
  { physicalGKP1998MinimumActionReadout with
      stringLoopSuppression := 1 / 100 }

def physicalGKPWrongAlphaPrimeSuppressionControl :=
  { physicalGKP1998MinimumActionReadout with
      alphaPrimeSquaredCorrectionSuppression := 1 }

def physicalGKPClaimedFiniteRankExactnessControl :=
  { physicalGKP1998MinimumActionReadout with
      finiteRankExactEquivalenceEstablished := true }

def physicalWittenMissingPartitionEqualityControl :=
  { physicalWitten1998MassiveScalarReadout with
      boundaryPartitionEqualityEstablished := false }

def physicalWittenWrongEuclideanExponentControl :=
  { physicalWitten1998MassiveScalarReadout with classicalSaddleExponent := 2 }

def physicalWittenMissingSaddleBridgeControl :=
  { physicalWitten1998MassiveScalarReadout with
      classicalSaddleExponentialBridgeEstablished := false }

def physicalWittenMissingConnectedLogBridgeControl :=
  { physicalWitten1998MassiveScalarReadout with
      connectedLogBridgeEstablished := false }

def physicalWittenWrongConnectedSignControl :=
  { physicalWitten1998MassiveScalarReadout with
      connectedGeneratingFunctional := 2 }

def physicalWittenWrongEffectiveActionSignControl :=
  { physicalWitten1998MassiveScalarReadout with
      euclideanEffectiveAction := -2 }

def physicalWittenWrongDerivativeSignControl :=
  { physicalWitten1998MassiveScalarReadout with
      connectedFunctionalDerivative := 3 }

def physicalWittenMissingDifferentiationBridgeControl :=
  { physicalWitten1998MassiveScalarReadout with
      functionalDifferentiationBridgeEstablished := false }

def physicalWittenWrongScalarDimensionRootControl :=
  { physicalWitten1998MassiveScalarReadout with
      scalingDimension := 1
      alternateScalingDimension := 3 }

def physicalWittenWrongSourceWeylWeightControl :=
  { physicalWitten1998MassiveScalarReadout with sourceWeylWeight := 0 }

def physicalWittenBelowBreitenlohnerFreedmanBoundControl :=
  { physicalWitten1998MassiveScalarReadout with scalarMassSquared := -5 }

def physicalWittenMissingRadialRegulatorControl :=
  { physicalWitten1998MassiveScalarReadout with radialCutoff := 0 }

def physicalWittenUnseparatedContactTermsControl :=
  { physicalWitten1998MassiveScalarReadout with
      localContactTermsSeparated := false }

def physicalWittenClaimedFiniteRankExactnessControl :=
  { physicalWitten1998MassiveScalarReadout with
      finiteRankExactEquivalenceEstablished := true }

def physicalWittenClaimedAllCouplingExactnessControl :=
  { physicalWitten1998MassiveScalarReadout with
      allCouplingExactEquivalenceEstablished := true }

def physicalWittenGloballyUniqueFillingControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      globallyUniqueFillingClaimed := true }

def physicalWittenMissingCompetingFillingControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      multipleBulkFillingsAvailable := false }

def physicalWittenIdenticalFillingTopologyControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      fillingsHaveDistinctTopology := false }

def physicalWittenWrongBlackHoleActionOrderingControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      blackHoleAction := 3 }

def physicalWittenPeriodicBlackHoleSpinStructureControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      spinStructure := .periodicSupersymmetricIndex }

def physicalWittenPeriodicSpinExtendsOverBlackHoleControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      periodicSpinExtendsOverBlackHole := true }

def physicalWittenMissingAntiperiodicSpinExtensionControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      antiperiodicSpinExtendsOverBlackHole := false }

def physicalWittenMissingLargeRankDominanceControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      largeRankSaddleDominanceEstablished := false }

def physicalWittenMissingActionCrossingControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      competingSaddleActionCrossingEstablished := false }

def physicalWittenClaimedFiniteRankPhaseTransitionControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      phaseTransitionOnlyAtLargeRank := false }

def physicalWittenBlackHoleDominatesAllTemperaturesControl :=
  { physicalWitten1998HighTemperatureBlackHoleReadout with
      blackHoleDominatesAllTemperaturesClaimed := true }

theorem physical_gkp_minimum_action_dictionary_is_nonvacuous :
    PhysicalSourceBoundaryDictionaryAt
        .gubserKlebanovPolyakov1998MinimumAction
          physicalGKP1998MinimumActionReadout ∧
      PhysicalGKPMinimumActionAt physicalGKP1998MinimumActionReadout := by
  have common : PhysicalCommonBoundaryDictionaryAt
      physicalGKP1998MinimumActionReadout := by
    norm_num [PhysicalCommonBoundaryDictionaryAt,
      physicalGKP1998MinimumActionReadout,
      selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary]
  have scalar : PhysicalBoundaryScalarDimensionAt
      physicalGKP1998MinimumActionReadout := by
    refine ⟨common, ?_⟩
    norm_num [physicalGKP1998MinimumActionReadout]
  have source : PhysicalGKPMinimumActionAt
      physicalGKP1998MinimumActionReadout := by
    refine ⟨rfl, rfl, rfl, rfl, scalar, ?_⟩
    norm_num [physicalGKP1998MinimumActionReadout]
  exact ⟨⟨rfl, Or.inl ⟨rfl, source⟩⟩, source⟩

theorem physical_witten_partition_function_dictionary_is_nonvacuous :
    PhysicalSourceBoundaryDictionaryAt
        .witten1998StringPartitionBoundaryPrescription
          physicalWitten1998MassiveScalarReadout ∧
      PhysicalWittenMassiveScalarAt physicalWitten1998MassiveScalarReadout := by
  have common : PhysicalCommonBoundaryDictionaryAt
      physicalWitten1998MassiveScalarReadout := by
    norm_num [PhysicalCommonBoundaryDictionaryAt,
      physicalWitten1998MassiveScalarReadout,
      selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary]
  have scalar : PhysicalBoundaryScalarDimensionAt
      physicalWitten1998MassiveScalarReadout := by
    refine ⟨common, ?_⟩
    norm_num [physicalWitten1998MassiveScalarReadout]
  have partition : PhysicalWittenPartitionPrescriptionAt
      physicalWitten1998MassiveScalarReadout := by
    refine ⟨rfl, rfl, scalar, ?_⟩
    norm_num [physicalWitten1998MassiveScalarReadout]
  have massive : PhysicalWittenMassiveScalarAt
      physicalWitten1998MassiveScalarReadout := by
    refine ⟨partition, ?_⟩
    norm_num [physicalWitten1998MassiveScalarReadout]
  exact ⟨⟨rfl, Or.inr ⟨rfl, partition⟩⟩, massive⟩

theorem physical_witten_high_temperature_black_hole_saddle_is_nonvacuous :
    PhysicalWittenThermalSaddleAt
      physicalWitten1998HighTemperatureBlackHoleReadout := by
  have common : PhysicalCommonBoundaryDictionaryAt
      physicalWitten1998HighTemperatureBlackHoleReadout := by
    norm_num [PhysicalCommonBoundaryDictionaryAt,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout,
      selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary]
  have scalar : PhysicalBoundaryScalarDimensionAt
      physicalWitten1998HighTemperatureBlackHoleReadout := by
    refine ⟨common, ?_⟩
    norm_num [physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout]
  have partition : PhysicalWittenPartitionPrescriptionAt
      physicalWitten1998HighTemperatureBlackHoleReadout := by
    refine ⟨rfl, rfl, scalar, ?_⟩
    norm_num [physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout]
  refine ⟨partition, ?_⟩
  norm_num [physicalWitten1998HighTemperatureBlackHoleReadout,
    physicalWitten1998MassiveScalarReadout]

theorem physical_witten_low_temperature_thermal_ads_saddle_is_nonvacuous :
    PhysicalWittenThermalSaddleAt
      physicalWitten1998LowTemperatureThermalAdSReadout := by
  have common : PhysicalCommonBoundaryDictionaryAt
      physicalWitten1998LowTemperatureThermalAdSReadout := by
    norm_num [PhysicalCommonBoundaryDictionaryAt,
      physicalWitten1998LowTemperatureThermalAdSReadout,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout,
      selected_semantics_model_realizes_nonvacuous_full_boundary_dictionary]
  have scalar : PhysicalBoundaryScalarDimensionAt
      physicalWitten1998LowTemperatureThermalAdSReadout := by
    refine ⟨common, ?_⟩
    norm_num [physicalWitten1998LowTemperatureThermalAdSReadout,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout]
  have partition : PhysicalWittenPartitionPrescriptionAt
      physicalWitten1998LowTemperatureThermalAdSReadout := by
    refine ⟨rfl, rfl, scalar, ?_⟩
    norm_num [physicalWitten1998LowTemperatureThermalAdSReadout,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout]
  refine ⟨partition, ?_⟩
  norm_num [physicalWitten1998LowTemperatureThermalAdSReadout,
    physicalWitten1998HighTemperatureBlackHoleReadout,
    physicalWitten1998MassiveScalarReadout]

theorem
    gkp_minimum_action_requires_large_n_strong_coupling_regular_bulk_and_cutoff :
    PhysicalGKPMinimumActionAt physicalGKP1998MinimumActionReadout ∧
      physicalGKP1998MinimumActionReadout.radialCutoff =
          physicalGKP1998MinimumActionReadout.adsRadius ∧
        physicalGKP1998MinimumActionReadout.stringLoopSuppression =
            1 / 10000 ∧
          physicalGKP1998MinimumActionReadout.alphaPrimeSquaredCorrectionSuppression =
              1 / 100 ∧
            ¬PhysicalGKPMinimumActionAt physicalGKPRankOneControl ∧
              ¬PhysicalGKPMinimumActionAt physicalGKPWeakCouplingControl ∧
                ¬PhysicalGKPMinimumActionAt
                    physicalGKPMissingInteriorRegularityControl ∧
                  ¬PhysicalGKPMinimumActionAt physicalGKPZeroCutoffControl ∧
                    ¬PhysicalGKPMinimumActionAt
                        physicalGKPWrongCutoffSurfaceControl ∧
                      ¬PhysicalGKPMinimumActionAt
                          physicalGKPMissingDifferentiationBridgeControl ∧
                        ¬PhysicalGKPMinimumActionAt
                            physicalGKPWrongLoopSuppressionControl ∧
                          ¬PhysicalGKPMinimumActionAt
                            physicalGKPWrongAlphaPrimeSuppressionControl := by
  obtain ⟨_, source⟩ := physical_gkp_minimum_action_dictionary_is_nonvacuous
  refine ⟨source, rfl, by
    norm_num [physicalGKP1998MinimumActionReadout], by
    norm_num [physicalGKP1998MinimumActionReadout], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;>
    norm_num [PhysicalGKPMinimumActionAt,
      PhysicalBoundaryScalarDimensionAt, PhysicalCommonBoundaryDictionaryAt,
      physicalGKPRankOneControl, physicalGKPWeakCouplingControl,
      physicalGKPMissingInteriorRegularityControl, physicalGKPZeroCutoffControl,
      physicalGKPWrongCutoffSurfaceControl,
      physicalGKPMissingDifferentiationBridgeControl,
      physicalGKPWrongLoopSuppressionControl,
      physicalGKPWrongAlphaPrimeSuppressionControl,
      physicalGKP1998MinimumActionReadout]

theorem
    gkp_massless_scalar_flux_distinguishes_contact_terms_and_dimension_four :
    PhysicalGKPMinimumActionAt physicalGKP1998MinimumActionReadout ∧
      physicalGKP1998MinimumActionReadout.scalingDimension = 4 ∧
        physicalGKP1998MinimumActionReadout.separatedPointScalingExponent = 8 ∧
          physicalGKP1998MinimumActionReadout.nonanalyticFluxCoefficient =
              -1 / 4 ∧
            physicalGKP1998MinimumActionReadout.stressTensorCentralCharge =
                2500 ∧
              ¬PhysicalGKPMinimumActionAt
                  physicalGKPWrongMasslessDimensionControl ∧
                ¬PhysicalGKPMinimumActionAt
                    physicalGKPWrongNonanalyticFluxControl ∧
                  ¬PhysicalGKPMinimumActionAt
                      physicalGKPUnseparatedContactTermControl ∧
                    ¬PhysicalGKPMinimumActionAt
                      physicalGKPClaimedFiniteRankExactnessControl := by
  obtain ⟨_, source⟩ := physical_gkp_minimum_action_dictionary_is_nonvacuous
  refine ⟨source, rfl, rfl, by
    norm_num [physicalGKP1998MinimumActionReadout], rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalGKPMinimumActionAt,
      PhysicalBoundaryScalarDimensionAt, PhysicalCommonBoundaryDictionaryAt,
      physicalGKPWrongMasslessDimensionControl,
      physicalGKPWrongNonanalyticFluxControl,
      physicalGKPUnseparatedContactTermControl,
      physicalGKPClaimedFiniteRankExactnessControl,
      physicalGKP1998MinimumActionReadout]

theorem
    witten_partition_function_requires_negative_euclidean_exponent_and_signed_differentiation :
    PhysicalWittenMassiveScalarAt physicalWitten1998MassiveScalarReadout ∧
      physicalWitten1998MassiveScalarReadout.classicalSaddleExponent = -2 ∧
        physicalWitten1998MassiveScalarReadout.connectedGeneratingFunctional =
            -2 ∧
          physicalWitten1998MassiveScalarReadout.euclideanEffectiveAction = 2 ∧
            physicalWitten1998MassiveScalarReadout.connectedFunctionalDerivative =
                -3 ∧
              ¬PhysicalWittenPartitionPrescriptionAt
                  physicalWittenMissingPartitionEqualityControl ∧
                ¬PhysicalWittenPartitionPrescriptionAt
                    physicalWittenWrongEuclideanExponentControl ∧
                  ¬PhysicalWittenPartitionPrescriptionAt
                      physicalWittenMissingSaddleBridgeControl ∧
                    ¬PhysicalWittenPartitionPrescriptionAt
                        physicalWittenMissingConnectedLogBridgeControl ∧
                      ¬PhysicalWittenPartitionPrescriptionAt
                          physicalWittenWrongConnectedSignControl ∧
                        ¬PhysicalWittenPartitionPrescriptionAt
                            physicalWittenWrongEffectiveActionSignControl ∧
                          ¬PhysicalWittenPartitionPrescriptionAt
                              physicalWittenWrongDerivativeSignControl ∧
                            ¬PhysicalWittenPartitionPrescriptionAt
                              physicalWittenMissingDifferentiationBridgeControl := by
  obtain ⟨_, massive⟩ :=
    physical_witten_partition_function_dictionary_is_nonvacuous
  refine ⟨massive, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalWittenPartitionPrescriptionAt,
      PhysicalBoundaryScalarDimensionAt, PhysicalCommonBoundaryDictionaryAt,
      physicalWittenMissingPartitionEqualityControl,
      physicalWittenWrongEuclideanExponentControl,
      physicalWittenMissingSaddleBridgeControl,
      physicalWittenMissingConnectedLogBridgeControl,
      physicalWittenWrongConnectedSignControl,
      physicalWittenWrongEffectiveActionSignControl,
      physicalWittenWrongDerivativeSignControl,
      physicalWittenMissingDifferentiationBridgeControl,
      physicalWitten1998MassiveScalarReadout]

theorem
    witten_massive_scalar_chooses_larger_root_and_correct_boundary_source_weight :
    PhysicalWittenMassiveScalarAt physicalWitten1998MassiveScalarReadout ∧
      physicalWitten1998MassiveScalarReadout.scalarMassSquared = -3 ∧
        physicalWitten1998MassiveScalarReadout.scalingDimension = 3 ∧
          physicalWitten1998MassiveScalarReadout.alternateScalingDimension =
              1 ∧
            physicalWitten1998MassiveScalarReadout.sourceWeylWeight = 1 ∧
              physicalWitten1998MassiveScalarReadout.asymptoticRadialExponent =
                  -1 ∧
                physicalWitten1998MassiveScalarReadout.separatedPointScalingExponent =
                    6 ∧
                  ¬PhysicalWittenMassiveScalarAt
                      physicalWittenWrongScalarDimensionRootControl ∧
                    ¬PhysicalWittenMassiveScalarAt
                        physicalWittenWrongSourceWeylWeightControl ∧
                      ¬PhysicalWittenMassiveScalarAt
                          physicalWittenBelowBreitenlohnerFreedmanBoundControl ∧
                        ¬PhysicalWittenMassiveScalarAt
                            physicalWittenMissingRadialRegulatorControl ∧
                          ¬PhysicalWittenMassiveScalarAt
                              physicalWittenUnseparatedContactTermsControl ∧
                            ¬PhysicalWittenMassiveScalarAt
                                physicalWittenClaimedFiniteRankExactnessControl ∧
                              ¬PhysicalWittenMassiveScalarAt
                                physicalWittenClaimedAllCouplingExactnessControl := by
  obtain ⟨_, massive⟩ :=
    physical_witten_partition_function_dictionary_is_nonvacuous
  refine ⟨massive, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [PhysicalWittenMassiveScalarAt,
      PhysicalWittenPartitionPrescriptionAt, PhysicalBoundaryScalarDimensionAt,
      PhysicalCommonBoundaryDictionaryAt,
      physicalWittenWrongScalarDimensionRootControl,
      physicalWittenWrongSourceWeylWeightControl,
      physicalWittenBelowBreitenlohnerFreedmanBoundControl,
      physicalWittenMissingRadialRegulatorControl,
      physicalWittenUnseparatedContactTermsControl,
      physicalWittenClaimedFiniteRankExactnessControl,
      physicalWittenClaimedAllCouplingExactnessControl,
      physicalWitten1998MassiveScalarReadout]

theorem
    witten_thermal_fillings_require_compatible_spin_structure_and_action_competition :
    PhysicalWittenThermalSaddleAt
        physicalWitten1998HighTemperatureBlackHoleReadout ∧
      PhysicalWittenThermalSaddleAt
          physicalWitten1998LowTemperatureThermalAdSReadout ∧
        physicalWitten1998HighTemperatureBlackHoleReadout.blackHoleAction = 1 ∧
          physicalWitten1998HighTemperatureBlackHoleReadout.thermalAdSAction =
              2 ∧
            physicalWitten1998LowTemperatureThermalAdSReadout.thermalAdSAction =
                1 ∧
              physicalWitten1998LowTemperatureThermalAdSReadout.blackHoleAction =
                  2 ∧
                ¬PhysicalWittenThermalSaddleAt
                    physicalWittenGloballyUniqueFillingControl ∧
                  ¬PhysicalWittenThermalSaddleAt
                      physicalWittenMissingCompetingFillingControl ∧
                    ¬PhysicalWittenThermalSaddleAt
                        physicalWittenIdenticalFillingTopologyControl ∧
                      ¬PhysicalWittenThermalSaddleAt
                          physicalWittenWrongBlackHoleActionOrderingControl ∧
                        ¬PhysicalWittenThermalSaddleAt
                            physicalWittenMissingLargeRankDominanceControl ∧
                          ¬PhysicalWittenThermalSaddleAt
                              physicalWittenMissingActionCrossingControl ∧
                            ¬PhysicalWittenThermalSaddleAt
                                physicalWittenClaimedFiniteRankPhaseTransitionControl ∧
                              ¬PhysicalWittenThermalSaddleAt
                                physicalWittenBlackHoleDominatesAllTemperaturesControl := by
  refine ⟨physical_witten_high_temperature_black_hole_saddle_is_nonvacuous,
    physical_witten_low_temperature_thermal_ads_saddle_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalWittenThermalSaddleAt,
      PhysicalWittenPartitionPrescriptionAt, PhysicalBoundaryScalarDimensionAt,
      PhysicalCommonBoundaryDictionaryAt,
      physicalWittenGloballyUniqueFillingControl,
      physicalWittenMissingCompetingFillingControl,
      physicalWittenIdenticalFillingTopologyControl,
      physicalWittenWrongBlackHoleActionOrderingControl,
      physicalWittenMissingLargeRankDominanceControl,
      physicalWittenMissingActionCrossingControl,
      physicalWittenClaimedFiniteRankPhaseTransitionControl,
      physicalWittenBlackHoleDominatesAllTemperaturesControl,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout]

theorem periodic_index_does_not_admit_contractible_black_hole_saddle :
    PhysicalWittenThermalSaddleAt
        physicalWitten1998HighTemperatureBlackHoleReadout ∧
      physicalWitten1998HighTemperatureBlackHoleReadout.spinStructure =
          .antiperiodicThermalTrace ∧
        physicalWitten1998HighTemperatureBlackHoleReadout.selectedThermalCircleContractible =
            true ∧
          physicalWitten1998HighTemperatureBlackHoleReadout.periodicSpinExtendsOverBlackHole =
              false ∧
            ¬PhysicalWittenThermalSaddleAt
                physicalWittenPeriodicBlackHoleSpinStructureControl ∧
              ¬PhysicalWittenThermalSaddleAt
                  physicalWittenPeriodicSpinExtendsOverBlackHoleControl ∧
                ¬PhysicalWittenThermalSaddleAt
                  physicalWittenMissingAntiperiodicSpinExtensionControl := by
  refine ⟨physical_witten_high_temperature_black_hole_saddle_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalWittenThermalSaddleAt,
      physicalWittenPeriodicBlackHoleSpinStructureControl,
      physicalWittenPeriodicSpinExtendsOverBlackHoleControl,
      physicalWittenMissingAntiperiodicSpinExtensionControl,
      physicalWitten1998HighTemperatureBlackHoleReadout,
      physicalWitten1998MassiveScalarReadout];
    simp_all

theorem holographic_source_overclaims_remain_epistemically_open :
    physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
        physicalBoundaryDictionaryInterpretationEstablishment
          .gkpClassicalMinimumProvesFiniteRankStringDuality
            .gubserKlebanovPolyakov1998MinimumAction ∧
      physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
          physicalBoundaryDictionaryInterpretationEstablishment
            .gkpStrongCouplingCalculationControlsEveryCoupling
              .gubserKlebanovPolyakov1998MinimumAction ∧
        physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
            physicalBoundaryDictionaryInterpretationEstablishment
              .analyticContactTermDeterminesSeparatedPointCorrelator
                .gubserKlebanovPolyakov1998MinimumAction ∧
          physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
              physicalBoundaryDictionaryInterpretationEstablishment
                .wittenPartitionEqualityAutomaticallyFixesAllCorrelators
                  .witten1998StringPartitionBoundaryPrescription ∧
            physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
                physicalBoundaryDictionaryInterpretationEstablishment
                  .wittenBoundaryHasOneGloballyUniqueBulkFilling
                    .witten1998StringPartitionBoundaryPrescription ∧
              physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
                  physicalBoundaryDictionaryInterpretationEstablishment
                    .periodicIndexIncludesContractibleBlackHoleSaddle
                      .witten1998StringPartitionBoundaryPrescription ∧
                physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
                    physicalBoundaryDictionaryInterpretationEstablishment
                      .blackHoleDominatesAtEveryTemperature
                        .witten1998StringPartitionBoundaryPrescription ∧
                  physicalBoundaryDictionaryInterpretationPossibility.TentativeAt
                      physicalBoundaryDictionaryInterpretationEstablishment
                        .compactBoundaryHasFiniteRankThermalPhaseTransition
                          .witten1998StringPartitionBoundaryPrescription := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalBoundaryDictionaryInterpretationPossibility,
    physicalBoundaryDictionaryInterpretationEstablishment]

theorem
    boundary_dictionaries_distinguish_minimum_actions_string_partitions_scalar_branches_cutoffs_and_thermal_saddles :
    PhysicalSourceBoundaryDictionaryAt
        .gubserKlebanovPolyakov1998MinimumAction
          physicalGKP1998MinimumActionReadout ∧
      PhysicalSourceBoundaryDictionaryAt
          .witten1998StringPartitionBoundaryPrescription
            physicalWitten1998MassiveScalarReadout ∧
        PhysicalWittenThermalSaddleAt
            physicalWitten1998HighTemperatureBlackHoleReadout ∧
          PhysicalWittenThermalSaddleAt
              physicalWitten1998LowTemperatureThermalAdSReadout ∧
            physicalGKP1998MinimumActionReadout.connectedGeneratingFunctional =
                2 ∧
              physicalWitten1998MassiveScalarReadout.connectedGeneratingFunctional =
                  -2 ∧
                physicalWitten1998MassiveScalarReadout.scalingDimension = 3 ∧
                  physicalWitten1998MassiveScalarReadout.alternateScalingDimension =
                      1 ∧
                    physicalGKP1998MinimumActionReadout.radialCutoff = 1 ∧
                      physicalWitten1998MassiveScalarReadout.radialCutoff =
                          1 / 100 ∧
                        physicalWitten1998HighTemperatureBlackHoleReadout.periodicSpinExtendsOverBlackHole =
                            false ∧
                          physicalWitten1998HighTemperatureBlackHoleReadout.phaseTransitionOnlyAtLargeRank =
                            true := by
  obtain ⟨gkp, _⟩ := physical_gkp_minimum_action_dictionary_is_nonvacuous
  obtain ⟨witten, _⟩ :=
    physical_witten_partition_function_dictionary_is_nonvacuous
  exact ⟨gkp, witten,
    physical_witten_high_temperature_black_hole_saddle_is_nonvacuous,
    physical_witten_low_temperature_thermal_ads_saddle_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, by
      norm_num [physicalWitten1998MassiveScalarReadout], rfl, rfl⟩

end Countermodels

end BoundaryGeneratingFunctionalContext

end PhysicsLogic.Framework
