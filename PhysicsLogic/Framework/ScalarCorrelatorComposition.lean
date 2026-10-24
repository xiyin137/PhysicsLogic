import PhysicsLogic.Framework.BoundaryGeneratingFunctional
import PhysicsLogic.Framework.BulkBoundaryScalar
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Scalar Correlator Composition

Gubser-Klebanov-Polyakov 1998 and Witten 1998 independently combine two
technical routes. A boundary generating-functional dictionary transfers
correlators to an on-shell bulk calculation, while a scalar field/operator
dictionary fixes the physical-branch mass-dimension relation. Exact links
between the selected source, bulk configuration, scalar field, and boundary
operator then let a paper-local two-point calculation state the correlator's
dimension-controlled power law.

This module composes the two already earned framework contracts without
identifying the papers' calculations. GKP uses a massless-scalar boundary-flux
calculation; Witten uses a massive Green-function and on-shell-action
calculation. Anti-de Sitter geometry, conformal field theory, functional
differentiation, Green functions, and the explicit power laws remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

universe
  uSource uBulk uVariation uValue uField uOperator uTheory uWorld uDerivation

/--
Proof-free input structure for one scalar-correlator composition. The two
child calculation models and the three compatibility relations are retained,
but the dimension-indexed two-point output is not stored in the constraint.
-/
structure ScalarCorrelatorCompositionConstraint
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  boundaryModel :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value
  scalarModel : BulkBoundaryScalarModel BulkField Operator
  sourceSelectsField : Source -> BulkField -> Prop
  sourceSelectsOperator : Source -> Operator -> Prop
  bulkUsesField : BulkConfiguration -> BulkField -> Prop

/--
The selected composition constraint together with one typed paper-local
correlator derivation. The source relation stays proposition valued: it
records provenance without storing proof evidence or a completed endpoint.
-/
structure ScalarCorrelatorCompositionDerivationConstraint
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator)
    (Derivation : Type uDerivation) where
  compositionConstraint :
    ScalarCorrelatorCompositionConstraint
      Source BulkConfiguration Variation Value BulkField Operator
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected boundary two-point behavior at one operator dimension, distinct
from the functional and scalar dictionaries used to calculate it.
-/
structure DimensionIndexedScalarTwoPointPhenomenon
    (Source : Type uSource)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (Operator : Type uOperator) where
  boundaryCorrelator : Source -> Variation -> Value
  source : Source
  boundaryOperator : Operator
  operatorDimension : Real

/--
Proof-free data for one composition. The two child models are retained in
full, together with every relation used to identify one scalar correlator.
-/
structure ScalarCorrelatorCompositionModel
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  boundaryModel :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkConfiguration Variation Value
  scalarModel : BulkBoundaryScalarModel BulkField Operator
  sourceSelectsField : Source -> BulkField -> Prop
  sourceSelectsOperator : Source -> Operator -> Prop
  bulkUsesField : BulkConfiguration -> BulkField -> Prop
  scalarTwoPointAtDimension :
    (Source -> Variation -> Value) -> Source -> Operator -> Real -> Prop

namespace ScalarCorrelatorCompositionModel

variable
  {Source : Type uSource}
  {BulkConfiguration : Type uBulk}
  {Variation : Type uVariation}
  {Value : Type uValue}
  {BulkField : Type uField}
  {Operator : Type uOperator}

/--
The complete direct scalar-correlator composition at one selected model.
Unlike the implication-valued paper-local two-point bridge, both child
dictionaries, all three compatibility links, and the final dimension-indexed
two-point statement hold directly.
-/
def NonvacuousScalarCorrelatorCompositionAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  model.boundaryModel.NonvacuousFullBoundaryDictionaryAt ∧
    model.scalarModel.NonvacuousBulkBoundaryScalarAt ∧
      model.sourceSelectsField
          model.boundaryModel.source model.scalarModel.field ∧
        model.sourceSelectsOperator
            model.boundaryModel.source model.scalarModel.operator ∧
          model.bulkUsesField
              model.boundaryModel.bulk model.scalarModel.field ∧
            model.scalarTwoPointAtDimension
              model.boundaryModel.boundaryCorrelator
              model.boundaryModel.source model.scalarModel.operator
              (model.scalarModel.operatorDimension model.scalarModel.operator)

/-- The exact proof-free calculational constraint selected by this model. -/
def selectedScalarCorrelatorCompositionConstraint
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    ScalarCorrelatorCompositionConstraint
      Source BulkConfiguration Variation Value BulkField Operator where
  boundaryModel := model.boundaryModel
  scalarModel := model.scalarModel
  sourceSelectsField := model.sourceSelectsField
  sourceSelectsOperator := model.sourceSelectsOperator
  bulkUsesField := model.bulkUsesField

/-- The selected composition constraint together with one typed source tag. -/
def selectedScalarCorrelatorCompositionDerivationConstraint
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ScalarCorrelatorCompositionDerivationConstraint
      Source BulkConfiguration Variation Value BulkField Operator Derivation where
  compositionConstraint := model.selectedScalarCorrelatorCompositionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact dimension-indexed two-point phenomenon selected by this model. -/
def selectedDimensionIndexedScalarTwoPointPhenomenon
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    DimensionIndexedScalarTwoPointPhenomenon
      Source Variation Value Operator where
  boundaryCorrelator := model.boundaryModel.boundaryCorrelator
  source := model.boundaryModel.source
  boundaryOperator := model.scalarModel.operator
  operatorDimension :=
    model.scalarModel.operatorDimension model.scalarModel.operator

end ScalarCorrelatorCompositionModel

structure ScalarCorrelatorCompositionTheory
    (Theory : Type uTheory)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  theory : Theory
  model :
    ScalarCorrelatorCompositionModel
      Source BulkConfiguration Variation Value BulkField Operator

structure ScalarCorrelatorCompositionWorld
    (World : Type uWorld)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  world : World
  model :
    ScalarCorrelatorCompositionModel
      Source BulkConfiguration Variation Value BulkField Operator

inductive ScalarCorrelatorCompositionClaim where
  | selectedCompositionSemantics
  | linkedScalarSourceSetup
  | establishedBoundaryDictionary
  | establishedScalarDictionary
  | sourceSelectsField
  | sourceSelectsOperator
  | bulkUsesField
  | scalarTwoPointCalculation
  | compositionRouteApplicable
  | bulkComputesBoundaryCorrelators
  | scalarMassDimensionRelation
  | scalarTwoPointAtDimension
  | nonvacuousScalarCorrelatorComposition
  | establishedScalarCorrelatorComposition
deriving DecidableEq, Repr

structure ScalarCorrelatorCompositionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  theoryUsesScalarCorrelatorModel :
    Theory ->
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator -> Prop
  scalarCorrelatorModelRepresentsWorld :
    ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator ->
      World -> Prop
  theoryClaim :
    Theory ->
      ScalarCorrelatorCompositionModel
          Source BulkConfiguration Variation Value BulkField Operator ->
        ScalarCorrelatorCompositionClaim -> Prop
  physicalClaim :
    World ->
      ScalarCorrelatorCompositionModel
          Source BulkConfiguration Variation Value BulkField Operator ->
        ScalarCorrelatorCompositionClaim -> Prop

/--
The context selects the two previously earned child contexts and only the
relations needed to compose them for one scalar source.
-/
structure ScalarCorrelatorCompositionContext
    (Source : Type uSource)
    (BulkConfiguration : Type uBulk)
    (Variation : Type uVariation)
    (Value : Type uValue)
    (BulkField : Type uField)
    (Operator : Type uOperator) where
  boundaryContext :
    BoundaryGeneratingFunctionalContext
      Source BulkConfiguration Variation Value
  scalarContext : BulkBoundaryScalarContext BulkField Operator
  selectedField : BulkField
  selectedOperator : Operator
  sourceSelectsField : Source -> BulkField -> Prop
  sourceSelectsOperator : Source -> Operator -> Prop
  bulkUsesField : BulkConfiguration -> BulkField -> Prop
  scalarTwoPointAtDimension :
    (Source -> Variation -> Value) -> Source -> Operator -> Real -> Prop

namespace ScalarCorrelatorCompositionContext

variable
  {Source : Type uSource}
  {BulkConfiguration : Type uBulk}
  {Variation : Type uVariation}
  {Value : Type uValue}
  {BulkField : Type uField}
  {Operator : Type uOperator}
  (context :
    ScalarCorrelatorCompositionContext
      Source BulkConfiguration Variation Value BulkField Operator)

def modelAt :
    ScalarCorrelatorCompositionModel
      Source BulkConfiguration Variation Value BulkField Operator where
  boundaryModel := context.boundaryContext.calculationModel
  scalarModel :=
    context.scalarContext.modelAt context.selectedField context.selectedOperator
  sourceSelectsField := context.sourceSelectsField
  sourceSelectsOperator := context.sourceSelectsOperator
  bulkUsesField := context.bulkUsesField
  scalarTwoPointAtDimension := context.scalarTwoPointAtDimension

def SelectedScalarCorrelatorCompositionSemanticsAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  model = context.modelAt

def LinkedScalarSourceSetupAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.SelectedScalarCorrelatorCompositionSemanticsAt model ∧
    model.sourceSelectsField
        model.boundaryModel.source model.scalarModel.field ∧
      model.sourceSelectsOperator
          model.boundaryModel.source model.scalarModel.operator ∧
        model.bulkUsesField
          model.boundaryModel.bulk model.scalarModel.field

/--
Exact composite selection together with the two selected child setups and the
three source/field/operator compatibility links. No dictionary or two-point
calculation is stored.
-/
def SelectedScalarCorrelatorCompositionSetupAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.LinkedScalarSourceSetupAt model ∧
    context.boundaryContext.SelectedBoundaryGeneratingFunctionalSetupAt
        model.boundaryModel ∧
      context.scalarContext.SelectedBulkBoundaryScalarSetupAt model.scalarModel

def BoundaryDictionaryResultAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.boundaryContext.FullBoundaryDictionaryAt model.boundaryModel

def ScalarDictionaryResultAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.scalarContext.EstablishedBulkBoundaryScalarAt model.scalarModel

/--
Exact output required from the paper-local scalar two-point calculation. It
may use both established child routes, but it must expose the power-law claim
at the scalar model's selected operator dimension.
-/
def ScalarTwoPointCalculationBridgeAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.LinkedScalarSourceSetupAt model ->
    context.BoundaryDictionaryResultAt model ->
      context.ScalarDictionaryResultAt model ->
        model.scalarTwoPointAtDimension model.boundaryModel.boundaryCorrelator
          model.boundaryModel.source model.scalarModel.operator
            (model.scalarModel.operatorDimension model.scalarModel.operator)

def ScalarCorrelatorCompositionRouteApplicableAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.SelectedScalarCorrelatorCompositionSetupAt model ∧
    context.BoundaryDictionaryResultAt model ∧
      context.ScalarDictionaryResultAt model ∧
        context.ScalarTwoPointCalculationBridgeAt model

/-!
The structural projection is deliberately narrower than AdS/CFT or duality.
It says only that the exact selected functional dictionary, scalar dictionary,
compatibility links, and two-point calculation necessitate the selected
dimension-indexed boundary correlator behavior.
-/
def toStructuralExplanationContext
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    StructuralExplanationContext
      (ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
      (ScalarCorrelatorCompositionConstraint
        Source BulkConfiguration Variation Value BulkField Operator)
      (DimensionIndexedScalarTwoPointPhenomenon
        Source Variation Value Operator)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedScalarCorrelatorCompositionConstraint ∧
        regime = () ∧
          context.ScalarCorrelatorCompositionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedDimensionIndexedScalarTwoPointPhenomenon ∧
        regime = () ∧
          candidate.scalarTwoPointAtDimension
            candidate.boundaryModel.boundaryCorrelator
            candidate.boundaryModel.source candidate.scalarModel.operator
            (candidate.scalarModel.operatorDimension
              candidate.scalarModel.operator)

/--
The complete selected composition structurally explains only its
dimension-indexed scalar two-point behavior.
-/
def RouteStructuralScalarCorrelatorExplanationAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedDimensionIndexedScalarTwoPointPhenomenon ()

/-!
The source-sensitive projection keeps the same selected composition route and
two-point phenomenon while adding one realized typed paper-local derivation.
It does not identify GKP's massless boundary-flux calculation with Witten's
massive Green-function calculation.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
      (ScalarCorrelatorCompositionDerivationConstraint
        Source BulkConfiguration Variation Value BulkField Operator Derivation)
      (DimensionIndexedScalarTwoPointPhenomenon
        Source Variation Value Operator)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedScalarCorrelatorCompositionDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedScalarCorrelatorCompositionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one composed correlator. -/
def RouteSourceStructuralScalarCorrelatorExplanationAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedDimensionIndexedScalarTwoPointPhenomenon ()

/-- Selected composite setup plus direct child, link, and two-point outputs. -/
def EstablishedScalarCorrelatorCompositionAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.SelectedScalarCorrelatorCompositionSetupAt model ∧
    model.NonvacuousScalarCorrelatorCompositionAt

def SharedClaimHoldsAt
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    ScalarCorrelatorCompositionClaim -> Prop
  | .selectedCompositionSemantics =>
      context.SelectedScalarCorrelatorCompositionSemanticsAt model
  | .linkedScalarSourceSetup => context.LinkedScalarSourceSetupAt model
  | .establishedBoundaryDictionary =>
      context.BoundaryDictionaryResultAt model
  | .establishedScalarDictionary =>
      context.ScalarDictionaryResultAt model
  | .sourceSelectsField =>
      model.sourceSelectsField
        model.boundaryModel.source model.scalarModel.field
  | .sourceSelectsOperator =>
      model.sourceSelectsOperator
        model.boundaryModel.source model.scalarModel.operator
  | .bulkUsesField =>
      model.bulkUsesField model.boundaryModel.bulk model.scalarModel.field
  | .scalarTwoPointCalculation =>
      context.ScalarTwoPointCalculationBridgeAt model
  | .compositionRouteApplicable =>
      context.ScalarCorrelatorCompositionRouteApplicableAt model
  | .bulkComputesBoundaryCorrelators =>
      context.boundaryContext.BulkComputesBoundaryCorrelatorsAt
        model.boundaryModel
  | .scalarMassDimensionRelation =>
      ScalarMassDimensionRelation
        model.scalarModel.boundaryDimension
        (model.scalarModel.dimensionlessMassSquared model.scalarModel.field)
        (model.scalarModel.operatorDimension model.scalarModel.operator)
  | .scalarTwoPointAtDimension =>
      model.scalarTwoPointAtDimension model.boundaryModel.boundaryCorrelator
        model.boundaryModel.source model.scalarModel.operator
          (model.scalarModel.operatorDimension model.scalarModel.operator)
  | .nonvacuousScalarCorrelatorComposition =>
      model.NonvacuousScalarCorrelatorCompositionAt
  | .establishedScalarCorrelatorComposition =>
      context.EstablishedScalarCorrelatorCompositionAt model

def scalarCorrelatorTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    ScalarCorrelatorCompositionTheory
      Theory Source BulkConfiguration Variation Value BulkField Operator :=
  ⟨theory, model⟩

def scalarCorrelatorWorldAt
    {World : Type uWorld} (world : World)
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) :
    ScalarCorrelatorCompositionWorld
      World Source BulkConfiguration Variation Value BulkField Operator :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator) :
    TheoryModelContext
      (ScalarCorrelatorCompositionWorld
        World Source BulkConfiguration Variation Value BulkField Operator)
      (ScalarCorrelatorCompositionTheory
        Theory Source BulkConfiguration Variation Value BulkField Operator)
      (ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
      ScalarCorrelatorCompositionClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedScalarCorrelatorCompositionSetupAt model ∧
        interpretation.theoryUsesScalarCorrelatorModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedScalarCorrelatorCompositionSetupAt model ∧
        interpretation.scalarCorrelatorModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesScalarCorrelatorModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.scalarCorrelatorModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator)
    (theory : Theory) (world : World)
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  let theoryUse := scalarCorrelatorTheoryAt theory model
  let representedWorld := scalarCorrelatorWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedScalarCorrelatorCompositionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator)
    (theory : Theory) (world : World)
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator) : Prop :=
  context.EstablishedScalarCorrelatorCompositionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem child_results_links_and_scaling_make_composition_applicable
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (selectedSetup :
      context.SelectedScalarCorrelatorCompositionSetupAt model)
    (boundary : context.BoundaryDictionaryResultAt model)
    (scalar : context.ScalarDictionaryResultAt model)
    (calculation : context.ScalarTwoPointCalculationBridgeAt model) :
    context.ScalarCorrelatorCompositionRouteApplicableAt model :=
  ⟨selectedSetup, boundary, scalar, calculation⟩

/--
The complete source-ordered composition directly realizes a structural
explanation of the selected dimension-indexed boundary two-point behavior.
No established duality, causal mechanism, or reduction endpoint is consumed.
-/
theorem applicable_composition_realizes_structural_scalar_correlator_explanation
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (route : context.ScalarCorrelatorCompositionRouteApplicableAt model) :
    context.RouteStructuralScalarCorrelatorExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedScalarCorrelatorCompositionConstraint
        model.selectedDimensionIndexedScalarTwoPointPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    rcases candidateRoute with
      ⟨selectedSetup, boundaryDictionary, scalarDictionary, calculation⟩
    exact
      ⟨rfl, rfl, rfl,
        calculation selectedSetup.1 boundaryDictionary scalarDictionary⟩

/-!
A realized typed paper-local derivation and the complete raw composition
route source-sensitively explain the selected two-point behavior. The proof
executes the child dictionaries and paper-local two-point bridge directly,
without consuming an established composition or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_composition_realize_source_structural_scalar_correlator_explanation
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ScalarCorrelatorCompositionRouteApplicableAt model) :
    context.RouteSourceStructuralScalarCorrelatorExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedScalarCorrelatorCompositionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedDimensionIndexedScalarTwoPointPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
        candidateRoute⟩
    rcases candidateRoute with
      ⟨selectedSetup, boundaryDictionary, scalarDictionary, calculation⟩
    exact
      ⟨rfl, rfl, rfl,
        calculation selectedSetup.1 boundaryDictionary scalarDictionary⟩

/-- Source-sensitive explanation exposes the retained paper derivation. -/
theorem source_structural_scalar_correlator_explanation_exposes_derivation
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralScalarCorrelatorExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_scalar_correlator_explanation_entails_ordinary_explanation
    (model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralScalarCorrelatorExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralScalarCorrelatorExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_composition_realizes_structural_scalar_correlator_explanation
        ordinarySatisfies.2.2.2

/-- A structural explanation entails the selected two-point output. -/
theorem structural_scalar_correlator_explanation_entails_two_point_behavior
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (explanation :
      context.RouteStructuralScalarCorrelatorExplanationAt model) :
    model.scalarTwoPointAtDimension model.boundaryModel.boundaryCorrelator
      model.boundaryModel.source model.scalarModel.operator
        (model.scalarModel.operatorDimension model.scalarModel.operator) := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedDimensionIndexedScalarTwoPointPhenomenon () explanation
  exact obtains.2.2.2

theorem applicable_composition_establishes_scalar_correlator
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (applicable :
      context.ScalarCorrelatorCompositionRouteApplicableAt model) :
    context.EstablishedScalarCorrelatorCompositionAt model := by
  rcases applicable with
    ⟨selectedSetup, boundary, scalar, calculation⟩
  exact
    ⟨selectedSetup, boundary.2, scalar.2,
      selectedSetup.1.2.1, selectedSetup.1.2.2.1,
      selectedSetup.1.2.2.2,
      calculation selectedSetup.1 boundary scalar⟩

theorem established_composition_iff_selected_setup_and_nonvacuous
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator} :
    context.EstablishedScalarCorrelatorCompositionAt model ↔
      context.SelectedScalarCorrelatorCompositionSetupAt model ∧
        model.NonvacuousScalarCorrelatorCompositionAt :=
  Iff.rfl

/--
An established composition exposes an actual nonempty variation scope, both
direct child endpoints, the three model-linking relations, and the realized
dimension-indexed two-point statement.
-/
theorem
    established_composition_exhibits_nonvacuous_scalar_correlator_composition
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (established : context.EstablishedScalarCorrelatorCompositionAt model) :
    model.NonvacuousScalarCorrelatorCompositionAt :=
  established.2

/-- Direct outputs reconstruct both child results and the two-point bridge. -/
theorem established_composition_exposes_complete_route
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (established : context.EstablishedScalarCorrelatorCompositionAt model) :
    context.ScalarCorrelatorCompositionRouteApplicableAt model := by
  let boundary : context.BoundaryDictionaryResultAt model :=
    ⟨established.1.2.1.1, established.2.1⟩
  let scalar : context.ScalarDictionaryResultAt model :=
    ⟨established.1.2.2.1, established.2.2.1⟩
  let calculation : context.ScalarTwoPointCalculationBridgeAt model :=
    fun _linked _boundary _scalar => established.2.2.2.2.2.2
  exact ⟨established.1, boundary, scalar, calculation⟩

theorem established_composition_realizes_every_shared_claim
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (established : context.EstablishedScalarCorrelatorCompositionAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have nonvacuous :=
    context
      |>.established_composition_exhibits_nonvacuous_scalar_correlator_composition
        established
  have applicable :=
    context.established_composition_exposes_complete_route established
  rcases applicable with ⟨selectedSetup, boundary, scalar, calculation⟩
  intro claim
  cases claim with
  | selectedCompositionSemantics => exact selectedSetup.1.1
  | linkedScalarSourceSetup => exact selectedSetup.1
  | establishedBoundaryDictionary => exact boundary
  | establishedScalarDictionary => exact scalar
  | sourceSelectsField => exact established.2.2.2.1
  | sourceSelectsOperator => exact established.2.2.2.2.1
  | bulkUsesField => exact established.2.2.2.2.2.1
  | scalarTwoPointCalculation => exact calculation
  | compositionRouteApplicable =>
      exact context.established_composition_exposes_complete_route established
  | bulkComputesBoundaryCorrelators =>
      exact context.boundaryContext
        |>.established_boundary_dictionary_exposes_computed_correlators boundary
  | scalarMassDimensionRelation =>
      exact ⟨scalar.2.2.2.1, scalar.2.2.2.2⟩
  | scalarTwoPointAtDimension => exact established.2.2.2.2.2.2
  | nonvacuousScalarCorrelatorComposition => exact nonvacuous
  | establishedScalarCorrelatorComposition => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator)
    {theory : Theory} {world : World}
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (selectedSetup :
      context.SelectedScalarCorrelatorCompositionSetupAt model)
    (theoryUse :
      interpretation.theoryUsesScalarCorrelatorModel theory model)
    (worldRepresentation :
      interpretation.scalarCorrelatorModelRepresentsWorld model world)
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
        model (scalarCorrelatorTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (scalarCorrelatorWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_composition_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator}
    {theory : Theory} {world : World}
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedScalarCorrelatorCompositionSetupAt model :=
  grounding.1.1.2.1

theorem established_composition_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator)
    {theory : Theory} {world : World}
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (established : context.EstablishedScalarCorrelatorCompositionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedScalarCorrelatorCompositionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_composition_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ScalarCorrelatorCompositionInterpretation
        Theory World Source BulkConfiguration Variation Value BulkField
          Operator)
    {theory : Theory} {world : World}
    {model :
      ScalarCorrelatorCompositionModel
        Source BulkConfiguration Variation Value BulkField Operator}
    (grounded :
      context.TheoryModelGroundedScalarCorrelatorCompositionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (scalarCorrelatorTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (scalarCorrelatorWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_composition_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def completedBoundaryContext :
    BoundaryGeneratingFunctionalContext Bool Bool Bool Real where
  selectedSource := false
  selectedBulk := false
  boundaryGeneratingFunctional := fun _ => 0
  onShellBulkFunctional := fun _ => 0
  boundaryFunctionalDerivative := fun _ _ => 0
  onShellBulkDerivative := fun _ _ => 0
  boundaryCorrelator := fun _ _ => 0
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

def completedScalarContext : BulkBoundaryScalarContext Bool Bool where
  selectedField := false
  selectedOperator := false
  boundaryDimension := 0
  dimensionlessMassSquared := fun _ => 0
  operatorDimension := fun _ => 0
  scalarBulkField := fun _ => True
  fieldPairedWithOperator := fun _ _ => True

def completedContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool where
  boundaryContext := completedBoundaryContext
  scalarContext := completedScalarContext
  selectedField := false
  selectedOperator := false
  sourceSelectsField := fun _ _ => True
  sourceSelectsOperator := fun _ _ => True
  bulkUsesField := fun _ _ => True
  scalarTwoPointAtDimension := fun _ _ _ _ => True

def completedModel := completedContext.modelAt

def completedBoundaryDictionary :
    completedContext.BoundaryDictionaryResultAt completedModel := by
  simp [BoundaryDictionaryResultAt,
    BoundaryGeneratingFunctionalContext.FullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalContext.SelectedBoundaryGeneratingFunctionalSemanticsAt,
    BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    completedModel, completedContext, completedBoundaryContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt]
  exact ⟨false⟩

def completedScalarDictionary :
    completedContext.ScalarDictionaryResultAt completedModel := by
  simp [ScalarDictionaryResultAt,
    BulkBoundaryScalarContext.EstablishedBulkBoundaryScalarAt,
    BulkBoundaryScalarContext.SelectedBulkBoundaryScalarSemanticsAt,
    BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
    BulkBoundaryScalarModel.MassDimensionEquation,
    BulkBoundaryScalarModel.PhysicalBranch,
    completedModel, completedContext,
    completedScalarContext, modelAt,
    BulkBoundaryScalarContext.selectedModel,
    BulkBoundaryScalarContext.modelAt]

def completedLinkedSetup :
    completedContext.LinkedScalarSourceSetupAt completedModel := by
  simp [LinkedScalarSourceSetupAt,
    SelectedScalarCorrelatorCompositionSemanticsAt,
    completedModel, completedContext, completedBoundaryContext,
    completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.modelAt]

def completedScalingBridge :
    completedContext.ScalarTwoPointCalculationBridgeAt completedModel := by
  intro _ _ _
  trivial

/-- A genuine boundary dictionary whose selected scalar violates
`Delta (Delta - d) = m^2`: its left side is zero while its mass squared is one. -/
def boundaryDictionaryWithoutScalarContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool :=
  { completedContext with
    scalarContext :=
      { completedScalarContext with
        dimensionlessMassSquared := fun field => if field then 0 else 1 } }

def boundaryDictionaryWithoutScalarModel :=
  boundaryDictionaryWithoutScalarContext.modelAt

theorem boundary_dictionary_does_not_supply_scalar_dictionary :
    boundaryDictionaryWithoutScalarContext.BoundaryDictionaryResultAt
        boundaryDictionaryWithoutScalarModel ∧
      boundaryDictionaryWithoutScalarModel.scalarModel.boundaryDimension = 0 ∧
        boundaryDictionaryWithoutScalarModel.scalarModel.operatorDimension
            boundaryDictionaryWithoutScalarModel.scalarModel.operator = 0 ∧
          boundaryDictionaryWithoutScalarModel.scalarModel.dimensionlessMassSquared
              boundaryDictionaryWithoutScalarModel.scalarModel.field = 1 ∧
            ¬boundaryDictionaryWithoutScalarContext.ScalarDictionaryResultAt
              boundaryDictionaryWithoutScalarModel := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simpa [BoundaryDictionaryResultAt,
      boundaryDictionaryWithoutScalarModel,
      boundaryDictionaryWithoutScalarContext, modelAt] using
      completedBoundaryDictionary
  · intro scalar
    have massEquation := scalar.2.2.2.1
    norm_num [BulkBoundaryScalarModel.MassDimensionEquation,
      boundaryDictionaryWithoutScalarModel,
      boundaryDictionaryWithoutScalarContext, modelAt,
      completedContext, completedScalarContext,
      BulkBoundaryScalarContext.modelAt] at massEquation

/-- A complete scalar dictionary with an actual source/field mismatch. -/
def scalarDictionaryWithoutCompatibleSourceContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool :=
  { completedContext with
    sourceSelectsField := fun source field => source = true ∧ field = false }

def scalarDictionaryWithoutCompatibleSourceModel :=
  scalarDictionaryWithoutCompatibleSourceContext.modelAt

theorem scalar_dictionary_does_not_supply_source_compatibility :
    scalarDictionaryWithoutCompatibleSourceContext.ScalarDictionaryResultAt
        scalarDictionaryWithoutCompatibleSourceModel ∧
      scalarDictionaryWithoutCompatibleSourceModel.boundaryModel.source = false ∧
        scalarDictionaryWithoutCompatibleSourceModel.scalarModel.field = false ∧
          ¬scalarDictionaryWithoutCompatibleSourceModel.sourceSelectsField
              scalarDictionaryWithoutCompatibleSourceModel.boundaryModel.source
              scalarDictionaryWithoutCompatibleSourceModel.scalarModel.field ∧
            ¬scalarDictionaryWithoutCompatibleSourceContext.LinkedScalarSourceSetupAt
              scalarDictionaryWithoutCompatibleSourceModel := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simpa [ScalarDictionaryResultAt,
      scalarDictionaryWithoutCompatibleSourceModel,
      scalarDictionaryWithoutCompatibleSourceContext, modelAt] using
      completedScalarDictionary
  · simp [scalarDictionaryWithoutCompatibleSourceModel,
      scalarDictionaryWithoutCompatibleSourceContext, modelAt,
      completedContext, completedBoundaryContext, completedScalarContext,
      BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt]
  · intro linked
    have selectedField := linked.2.1
    simp [scalarDictionaryWithoutCompatibleSourceModel,
      scalarDictionaryWithoutCompatibleSourceContext, modelAt,
      completedContext, completedBoundaryContext, completedScalarContext,
      BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt] at selectedField

/-- Both child dictionaries and exact source links hold, but the selected
correlator value zero does not equal the dimension-shifted target one. -/
def childDictionariesWithoutScalingContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool :=
  { completedContext with
    scalarTwoPointAtDimension :=
      fun correlator source _operator dimension =>
        correlator source false = dimension + 1 }

def childDictionariesWithoutScalingModel :=
  childDictionariesWithoutScalingContext.modelAt

theorem child_dictionaries_do_not_supply_two_point_scaling :
    childDictionariesWithoutScalingContext.BoundaryDictionaryResultAt
        childDictionariesWithoutScalingModel ∧
      childDictionariesWithoutScalingContext.ScalarDictionaryResultAt
          childDictionariesWithoutScalingModel ∧
        childDictionariesWithoutScalingContext.LinkedScalarSourceSetupAt
            childDictionariesWithoutScalingModel ∧
          childDictionariesWithoutScalingModel.boundaryModel.boundaryCorrelator
              childDictionariesWithoutScalingModel.boundaryModel.source
                false = 0 ∧
            childDictionariesWithoutScalingModel.scalarModel.operatorDimension
                childDictionariesWithoutScalingModel.scalarModel.operator = 0 ∧
              ¬childDictionariesWithoutScalingModel.scalarTwoPointAtDimension
                  childDictionariesWithoutScalingModel.boundaryModel.boundaryCorrelator
                  childDictionariesWithoutScalingModel.boundaryModel.source
                  childDictionariesWithoutScalingModel.scalarModel.operator
                  (childDictionariesWithoutScalingModel.scalarModel.operatorDimension
                    childDictionariesWithoutScalingModel.scalarModel.operator) ∧
                ¬childDictionariesWithoutScalingContext.ScalarTwoPointCalculationBridgeAt
                  childDictionariesWithoutScalingModel := by
  have boundary :
      childDictionariesWithoutScalingContext.BoundaryDictionaryResultAt
        childDictionariesWithoutScalingModel := by
    simpa [BoundaryDictionaryResultAt,
      childDictionariesWithoutScalingModel,
      childDictionariesWithoutScalingContext, modelAt] using
      completedBoundaryDictionary
  have scalar :
      childDictionariesWithoutScalingContext.ScalarDictionaryResultAt
        childDictionariesWithoutScalingModel := by
    simpa [ScalarDictionaryResultAt,
      childDictionariesWithoutScalingModel,
      childDictionariesWithoutScalingContext, modelAt] using
      completedScalarDictionary
  have linked :
      childDictionariesWithoutScalingContext.LinkedScalarSourceSetupAt
        childDictionariesWithoutScalingModel := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [childDictionariesWithoutScalingModel,
        childDictionariesWithoutScalingContext, modelAt,
        completedContext, completedBoundaryContext, completedScalarContext,
        BoundaryGeneratingFunctionalContext.calculationModel,
        BoundaryGeneratingFunctionalContext.modelAt,
        BulkBoundaryScalarContext.modelAt]
  have noScaling :
      ¬childDictionariesWithoutScalingModel.scalarTwoPointAtDimension
        childDictionariesWithoutScalingModel.boundaryModel.boundaryCorrelator
        childDictionariesWithoutScalingModel.boundaryModel.source
        childDictionariesWithoutScalingModel.scalarModel.operator
        (childDictionariesWithoutScalingModel.scalarModel.operatorDimension
          childDictionariesWithoutScalingModel.scalarModel.operator) := by
    norm_num [childDictionariesWithoutScalingModel,
      childDictionariesWithoutScalingContext, modelAt,
      completedContext, completedBoundaryContext, completedScalarContext,
      BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt]
  refine ⟨boundary, scalar, linked, rfl, rfl, noScaling, ?_⟩
  intro bridge
  exact noScaling (bridge linked boundary scalar)

def completedSelectedSetup :
    completedContext.SelectedScalarCorrelatorCompositionSetupAt
      completedModel :=
  ⟨completedLinkedSetup,
    ⟨completedBoundaryDictionary.1, completedBoundaryDictionary.2.1,
      completedBoundaryDictionary.2.2.1,
      completedBoundaryDictionary.2.2.2.1⟩,
    ⟨completedScalarDictionary.1, completedScalarDictionary.2.1,
      completedScalarDictionary.2.2.1⟩⟩

def completedResult :
    completedContext.EstablishedScalarCorrelatorCompositionAt completedModel :=
  completedContext.applicable_composition_establishes_scalar_correlator
    (completedContext.child_results_links_and_scaling_make_composition_applicable
      completedSelectedSetup completedBoundaryDictionary
        completedScalarDictionary completedScalingBridge)

def completedNonvacuousResult :
    completedModel.NonvacuousScalarCorrelatorCompositionAt :=
  completedContext
    |>.established_composition_exhibits_nonvacuous_scalar_correlator_composition
      completedResult

/--
The finite completed route realizes the ordinary structural explanation, but
that ordinary endpoint does not choose a paper-local correlator derivation.
-/
theorem completed_route_realizes_structural_scalar_correlator_explanation :
    completedContext.RouteStructuralScalarCorrelatorExplanationAt
      completedModel := by
  apply
    completedContext
      |>.applicable_composition_realizes_structural_scalar_correlator_explanation
  exact completedContext.established_composition_exposes_complete_route
    completedResult

theorem
    completed_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedScalarCorrelatorCompositionAt completedModel ∧
      completedContext.ScalarCorrelatorCompositionRouteApplicableAt
        completedModel ∧
        completedContext.RouteStructuralScalarCorrelatorExplanationAt
          completedModel ∧
          ¬completedContext.RouteSourceStructuralScalarCorrelatorExplanationAt
            completedModel () (fun _ : Unit => False) := by
  have route :=
    completedContext.established_composition_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_composition_realizes_structural_scalar_correlator_explanation
        route
  refine ⟨completedResult, route, ordinary, ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_scalar_correlator_explanation_exposes_derivation
        completedModel sourced

def directOutputsOnUnselectedModel :
    ScalarCorrelatorCompositionModel Bool Bool Bool Real Bool Bool :=
  { completedModel with
      boundaryModel := { completedModel.boundaryModel with source := true } }

def unselectedModelHasDirectCompositionOutputs :
    directOutputsOnUnselectedModel.NonvacuousScalarCorrelatorCompositionAt := by
  simp [ScalarCorrelatorCompositionModel.NonvacuousScalarCorrelatorCompositionAt,
    BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
    BulkBoundaryScalarModel.MassDimensionEquation,
    BulkBoundaryScalarModel.PhysicalBranch, directOutputsOnUnselectedModel,
    completedModel, completedContext, completedBoundaryContext,
    completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.modelAt]
  exact ⟨false⟩

/--
With no variations, the universal differentiation data and the implication-
valued two-point bridge can be satisfied, but there is no actual correlator
variation scope and hence no direct composition.
-/
def emptyVariationBoundaryContext :
    BoundaryGeneratingFunctionalContext Bool Bool Empty Real where
  selectedSource := false
  selectedBulk := false
  boundaryGeneratingFunctional := fun _ => 0
  onShellBulkFunctional := fun _ => 0
  boundaryFunctionalDerivative := fun _ variation => nomatch variation
  onShellBulkDerivative := fun _ variation => nomatch variation
  boundaryCorrelator := fun _ variation => nomatch variation
  sourceAdmissible := fun _ => True
  extendsBoundaryData := fun _ _ => True

def emptyVariationContext :
    ScalarCorrelatorCompositionContext Bool Bool Empty Real Bool Bool where
  boundaryContext := emptyVariationBoundaryContext
  scalarContext := completedScalarContext
  selectedField := false
  selectedOperator := false
  sourceSelectsField := fun _ _ => True
  sourceSelectsOperator := fun _ _ => True
  bulkUsesField := fun _ _ => True
  scalarTwoPointAtDimension := fun _ _ _ _ => True

def emptyVariationModel := emptyVariationContext.modelAt

def emptyVariationLinkedSetup :
    emptyVariationContext.LinkedScalarSourceSetupAt emptyVariationModel := by
  simp [LinkedScalarSourceSetupAt,
    SelectedScalarCorrelatorCompositionSemanticsAt, emptyVariationModel,
    emptyVariationContext, emptyVariationBoundaryContext,
    completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.modelAt]

def emptyVariationBoundaryOutputs :
    emptyVariationModel.boundaryModel.FullBoundaryDictionaryOutputsAt := by
  simp [BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    emptyVariationModel, emptyVariationContext, emptyVariationBoundaryContext,
    completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.modelAt]

def emptyVariationScalarDictionary :
    emptyVariationContext.ScalarDictionaryResultAt emptyVariationModel := by
  simp [ScalarDictionaryResultAt,
    BulkBoundaryScalarContext.EstablishedBulkBoundaryScalarAt,
    BulkBoundaryScalarContext.SelectedBulkBoundaryScalarSemanticsAt,
    BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
    BulkBoundaryScalarModel.MassDimensionEquation,
    BulkBoundaryScalarModel.PhysicalBranch,
    emptyVariationModel, emptyVariationContext,
    emptyVariationBoundaryContext, completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.selectedModel,
    BulkBoundaryScalarContext.modelAt]

def emptyVariationScalingBridge :
    emptyVariationContext.ScalarTwoPointCalculationBridgeAt
      emptyVariationModel := by
  intro _ _ _
  trivial

theorem
    empty_variation_scope_makes_child_contracts_vacuous_but_not_composition :
    emptyVariationContext.LinkedScalarSourceSetupAt emptyVariationModel ∧
      emptyVariationContext.ScalarDictionaryResultAt emptyVariationModel ∧
        emptyVariationContext.ScalarTwoPointCalculationBridgeAt
            emptyVariationModel ∧
          emptyVariationModel.boundaryModel.FullBoundaryDictionaryOutputsAt ∧
            ¬emptyVariationContext.BoundaryDictionaryResultAt
                emptyVariationModel ∧
              ¬emptyVariationContext.ScalarCorrelatorCompositionRouteApplicableAt
                  emptyVariationModel ∧
                ¬emptyVariationModel.NonvacuousScalarCorrelatorCompositionAt := by
  refine
    ⟨emptyVariationLinkedSetup, emptyVariationScalarDictionary,
      emptyVariationScalingBridge, emptyVariationBoundaryOutputs, ?_, ?_, ?_⟩
  · intro boundary
    rcases boundary.2.1 with ⟨variation⟩
    exact nomatch variation
  · intro route
    rcases route.1.2.1.2.1 with ⟨variation⟩
    exact nomatch variation
  · intro direct
    rcases direct.1.1 with ⟨variation⟩
    exact nomatch variation

def rejectingInterpretation :
    ScalarCorrelatorCompositionInterpretation
      Unit Unit Bool Bool Bool Real Bool Bool where
  theoryUsesScalarCorrelatorModel := fun _ _ => False
  scalarCorrelatorModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completedContext.EstablishedScalarCorrelatorCompositionAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  have rejected := grounding.1.1
  simp [toTheoryModelContext, rejectingInterpretation,
    scalarCorrelatorTheoryAt] at rejected

def groundingWithoutCalculationBoundaryContext :
    BoundaryGeneratingFunctionalContext Bool Bool Bool Real :=
  { completedBoundaryContext with
      onShellBulkFunctional := fun _ => 1 }

def groundingWithoutCalculationScalarContext :
    BulkBoundaryScalarContext Bool Bool :=
  { completedScalarContext with
      dimensionlessMassSquared := fun _ => 1 }

/--
An exact inhabited composition setup with a declared final two-point output,
but with unequal boundary and on-shell functionals.
-/
def twoPointWithoutBoundaryDictionaryContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool :=
  { completedContext with
      boundaryContext := groundingWithoutCalculationBoundaryContext }

def twoPointWithoutBoundaryDictionaryModel :=
  twoPointWithoutBoundaryDictionaryContext.modelAt

def twoPointWithoutBoundaryDictionarySetup :
    twoPointWithoutBoundaryDictionaryContext
      |>.SelectedScalarCorrelatorCompositionSetupAt
        twoPointWithoutBoundaryDictionaryModel := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, ⟨false⟩, trivial, trivial⟩
  · exact ⟨rfl, trivial, trivial⟩

def groundingWithoutRouteContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool :=
  { completedContext with
      boundaryContext := groundingWithoutCalculationBoundaryContext
      scalarContext := groundingWithoutCalculationScalarContext
      scalarTwoPointAtDimension := fun _ _ _ _ => False }

def groundingWithoutRouteModel := groundingWithoutRouteContext.modelAt

def acceptingInterpretation :
    ScalarCorrelatorCompositionInterpretation
      Unit Unit Bool Bool Bool Real Bool Bool where
  theoryUsesScalarCorrelatorModel := fun _ _ => True
  scalarCorrelatorModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem direct_composition_outputs_without_selected_setup_cannot_ground :
    directOutputsOnUnselectedModel.NonvacuousScalarCorrelatorCompositionAt ∧
      ¬completedContext.SelectedScalarCorrelatorCompositionSetupAt
          directOutputsOnUnselectedModel ∧
        ¬completedContext.TheoryModelGroundingAt
          acceptingInterpretation () () directOutputsOnUnselectedModel := by
  have noSetup :
      ¬completedContext.SelectedScalarCorrelatorCompositionSetupAt
        directOutputsOnUnselectedModel := by
    intro setup
    have selected := setup.1.1
    have sourceEquality := congrArg
      (fun model => model.boundaryModel.source) selected
    simp [directOutputsOnUnselectedModel, completedModel, completedContext,
      completedBoundaryContext, completedScalarContext, modelAt,
      BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt] at sourceEquality
  refine ⟨unselectedModelHasDirectCompositionOutputs, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (completedContext
      |>.theory_model_grounding_exposes_selected_composition_setup grounding)

def groundingWithoutRouteSetup :
    groundingWithoutRouteContext.SelectedScalarCorrelatorCompositionSetupAt
      groundingWithoutRouteModel := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, ⟨false⟩, trivial, trivial⟩
  · exact ⟨rfl, trivial, trivial⟩

def groundingWithoutTechnicalRoute :
  groundingWithoutRouteContext.TheoryModelGroundingAt
      acceptingInterpretation () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    acceptingInterpretation groundingWithoutRouteSetup trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_the_technical_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.ScalarCorrelatorCompositionRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  have boundary := route.2.1
  simp [BoundaryDictionaryResultAt,
    BoundaryGeneratingFunctionalContext.FullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
    BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
    groundingWithoutRouteModel, groundingWithoutRouteContext,
    groundingWithoutCalculationBoundaryContext,
    groundingWithoutCalculationScalarContext, completedContext,
    completedBoundaryContext, completedScalarContext, modelAt,
    BoundaryGeneratingFunctionalContext.calculationModel,
    BoundaryGeneratingFunctionalContext.modelAt,
    BulkBoundaryScalarContext.modelAt] at boundary

/--
The selected dimension-indexed two-point statement can be declared at an
exact inhabited setup while the functional dictionary is false. The output
then obtains, but it does not reconstruct its structural explanation.
-/
theorem
    dimension_indexed_two_point_output_without_dictionary_does_not_explain_itself :
    SelectedScalarCorrelatorCompositionSetupAt
        twoPointWithoutBoundaryDictionaryContext
          twoPointWithoutBoundaryDictionaryModel ∧
      (twoPointWithoutBoundaryDictionaryContext.toStructuralExplanationContext
        twoPointWithoutBoundaryDictionaryModel).phenomenonObtains
          twoPointWithoutBoundaryDictionaryModel
            (ScalarCorrelatorCompositionModel.selectedDimensionIndexedScalarTwoPointPhenomenon
              twoPointWithoutBoundaryDictionaryModel)
          () ∧
        (¬ScalarCorrelatorCompositionRouteApplicableAt
          twoPointWithoutBoundaryDictionaryContext
          twoPointWithoutBoundaryDictionaryModel) ∧
          ¬RouteStructuralScalarCorrelatorExplanationAt
            twoPointWithoutBoundaryDictionaryContext
            twoPointWithoutBoundaryDictionaryModel := by
  have phenomenon :
      (twoPointWithoutBoundaryDictionaryContext.toStructuralExplanationContext
        twoPointWithoutBoundaryDictionaryModel).phenomenonObtains
          twoPointWithoutBoundaryDictionaryModel
            (ScalarCorrelatorCompositionModel.selectedDimensionIndexedScalarTwoPointPhenomenon
              twoPointWithoutBoundaryDictionaryModel)
          () :=
    ⟨rfl, rfl, rfl, trivial⟩
  have noRoute :
      ¬ScalarCorrelatorCompositionRouteApplicableAt
        twoPointWithoutBoundaryDictionaryContext
        twoPointWithoutBoundaryDictionaryModel := by
    intro route
    have boundary := route.2.1
    simp [BoundaryDictionaryResultAt,
      BoundaryGeneratingFunctionalContext.FullBoundaryDictionaryAt,
      BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
      BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
      twoPointWithoutBoundaryDictionaryModel,
      twoPointWithoutBoundaryDictionaryContext,
      groundingWithoutCalculationBoundaryContext, completedContext,
      completedBoundaryContext, completedScalarContext, modelAt,
      BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt] at boundary
  have noExplanation :
      ¬RouteStructuralScalarCorrelatorExplanationAt
        twoPointWithoutBoundaryDictionaryContext
        twoPointWithoutBoundaryDictionaryModel := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact
    ⟨twoPointWithoutBoundaryDictionarySetup, phenomenon, noRoute,
      noExplanation⟩

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      acceptingInterpretation.theoryClaim
          () groundingWithoutRouteModel claim ∧
        acceptingInterpretation.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬groundingWithoutRouteContext.ScalarCorrelatorCompositionRouteApplicableAt
        groundingWithoutRouteModel := by
  exact
    ⟨fun _ => ⟨trivial, trivial⟩,
      theory_model_grounding_does_not_supply_the_technical_route.2⟩

namespace ModelSensitivity

def sensitivityContext :
    ScalarCorrelatorCompositionContext Bool Bool Bool Real Bool Bool where
  boundaryContext :=
    { completedBoundaryContext with
        sourceAdmissible := fun _ => False
        extendsBoundaryData := fun _ _ => False }
  scalarContext :=
    { completedScalarContext with
        scalarBulkField := fun _ => False
        fieldPairedWithOperator := fun _ _ => False }
  selectedField := false
  selectedOperator := false
  sourceSelectsField := fun _ _ => False
  sourceSelectsOperator := fun _ _ => False
  bulkUsesField := fun _ _ => False
  scalarTwoPointAtDimension := fun _ _ _ _ => False

def sensitivityModel := sensitivityContext.modelAt

inductive ModelMutation where
  | boundaryModel
  | scalarModel
  | sourceSelectsField
  | sourceSelectsOperator
  | bulkUsesField
  | scalarTwoPointAtDimension
deriving DecidableEq, Repr

def mutate : ModelMutation ->
    ScalarCorrelatorCompositionModel Bool Bool Bool Real Bool Bool
  | .boundaryModel =>
      { sensitivityModel with
          boundaryModel := { sensitivityModel.boundaryModel with source := true } }
  | .scalarModel =>
      { sensitivityModel with
          scalarModel := { sensitivityModel.scalarModel with field := true } }
  | .sourceSelectsField =>
      { sensitivityModel with sourceSelectsField := fun _ _ => True }
  | .sourceSelectsOperator =>
      { sensitivityModel with sourceSelectsOperator := fun _ _ => True }
  | .bulkUsesField =>
      { sensitivityModel with bulkUsesField := fun _ _ => True }
  | .scalarTwoPointAtDimension =>
      { sensitivityModel with
          scalarTwoPointAtDimension := fun _ _ _ _ => True }

theorem every_composed_model_component_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedScalarCorrelatorCompositionSemanticsAt
        (mutate mutation) := by
  intro mutation selected
  change mutate mutation = sensitivityModel at selected
  cases mutation with
  | boundaryModel =>
      have h := congrArg (fun model => model.boundaryModel.source) selected
      simp [mutate, sensitivityModel, sensitivityContext,
        completedBoundaryContext, completedScalarContext, modelAt,
        BoundaryGeneratingFunctionalContext.calculationModel,
        BoundaryGeneratingFunctionalContext.modelAt,
        BulkBoundaryScalarContext.modelAt] at h
  | scalarModel =>
      have h := congrArg (fun model => model.scalarModel.field) selected
      simp [mutate, sensitivityModel, sensitivityContext,
        completedBoundaryContext, completedScalarContext, modelAt,
        BoundaryGeneratingFunctionalContext.calculationModel,
        BoundaryGeneratingFunctionalContext.modelAt,
        BulkBoundaryScalarContext.modelAt] at h
  | sourceSelectsField =>
      have h := congrArg (fun model => model.sourceSelectsField false false) selected
      simp [mutate, sensitivityModel, sensitivityContext, modelAt] at h
  | sourceSelectsOperator =>
      have h := congrArg
        (fun model => model.sourceSelectsOperator false false) selected
      simp [mutate, sensitivityModel, sensitivityContext, modelAt] at h
  | bulkUsesField =>
      have h := congrArg (fun model => model.bulkUsesField false false) selected
      simp [mutate, sensitivityModel, sensitivityContext, modelAt] at h
  | scalarTwoPointAtDimension =>
      have h := congrArg
        (fun model =>
          model.scalarTwoPointAtDimension (fun _ _ => 0) false false 0)
        selected
      simp [mutate, sensitivityModel, sensitivityContext, modelAt] at h

end ModelSensitivity

namespace DirectSensitivity

inductive CompositionRelationFamily where
  | boundaryDictionary
  | scalarDictionary
  | sourceSelectsField
  | sourceSelectsOperator
  | bulkUsesField
  | scalarTwoPointAtDimension
deriving DecidableEq, Repr

def mutateRelationFamily :
    CompositionRelationFamily ->
      ScalarCorrelatorCompositionModel Bool Bool Bool Real Bool Bool
  | .boundaryDictionary =>
      { completedModel with
          boundaryModel :=
            { completedModel.boundaryModel with
                sourceAdmissible := fun _ => False } }
  | .scalarDictionary =>
      { completedModel with
          scalarModel :=
            { completedModel.scalarModel with
                scalarBulkField := fun _ => False } }
  | .sourceSelectsField =>
      { completedModel with sourceSelectsField := fun _ _ => False }
  | .sourceSelectsOperator =>
      { completedModel with sourceSelectsOperator := fun _ _ => False }
  | .bulkUsesField =>
      { completedModel with bulkUsesField := fun _ _ => False }
  | .scalarTwoPointAtDimension =>
      { completedModel with
          scalarTwoPointAtDimension := fun _ _ _ _ => False }

theorem
    all_six_composition_relation_families_directly_change_nonvacuous_composition
    (family : CompositionRelationFamily) :
    completedModel.NonvacuousScalarCorrelatorCompositionAt ∧
      ¬(mutateRelationFamily family).NonvacuousScalarCorrelatorCompositionAt := by
  refine ⟨completedNonvacuousResult, ?_⟩
  cases family <;>
    simp [mutateRelationFamily,
      ScalarCorrelatorCompositionModel.NonvacuousScalarCorrelatorCompositionAt,
      BoundaryGeneratingFunctionalCalculationModel.NonvacuousFullBoundaryDictionaryAt,
      BoundaryGeneratingFunctionalCalculationModel.FullBoundaryDictionaryOutputsAt,
      BulkBoundaryScalarModel.NonvacuousBulkBoundaryScalarAt,
      BulkBoundaryScalarModel.MassDimensionEquation,
      BulkBoundaryScalarModel.PhysicalBranch, completedModel,
      completedContext, completedBoundaryContext, completedScalarContext,
      modelAt, BoundaryGeneratingFunctionalContext.calculationModel,
      BoundaryGeneratingFunctionalContext.modelAt,
      BulkBoundaryScalarContext.modelAt]

end DirectSensitivity

open BulkBoundaryScalarContext.Countermodels in
structure PhysicalScalarCorrelatorCompositionReadout where
  source : PhysicalBulkBoundaryScalarSource
  scalar : PhysicalBulkBoundaryScalarReadout
  boundaryGeneratingFunctionalDerivative : Int
  bulkOnShellFunctionalDerivative : Int
  positionSpaceTwoPointPower : Int
  momentumNonanalyticPower : Int
  momentumLogarithmRetained : Bool
  analyticContactTermDistinguished : Bool
  boundarySourceMatchesBulkSource : Bool
  boundaryOperatorMatchesSelectedScalar : Bool
  sourceLocalJoiningDerivationEstablished : Bool
  exactFiniteRankDictionaryEstablished : Bool

open BulkBoundaryScalarContext.Countermodels in
def physicalGKPMasslessScalarCorrelatorComposition :
    PhysicalScalarCorrelatorCompositionReadout where
  source := .gubserKlebanovPolyakov1998MasslessScalar
  scalar := physicalGKPMasslessBulkBoundaryScalar
  boundaryGeneratingFunctionalDerivative := 3
  bulkOnShellFunctionalDerivative := 3
  positionSpaceTwoPointPower := 8
  momentumNonanalyticPower := 4
  momentumLogarithmRetained := true
  analyticContactTermDistinguished := true
  boundarySourceMatchesBulkSource := true
  boundaryOperatorMatchesSelectedScalar := true
  sourceLocalJoiningDerivationEstablished := true
  exactFiniteRankDictionaryEstablished := false

open BulkBoundaryScalarContext.Countermodels in
def physicalWittenMassiveScalarCorrelatorComposition :
    PhysicalScalarCorrelatorCompositionReadout where
  source := .witten1998MassiveProtectedScalar
  scalar := physicalWittenMassiveBulkBoundaryScalar
  boundaryGeneratingFunctionalDerivative := 5
  bulkOnShellFunctionalDerivative := 5
  positionSpaceTwoPointPower := 6
  momentumNonanalyticPower := 0
  momentumLogarithmRetained := false
  analyticContactTermDistinguished := true
  boundarySourceMatchesBulkSource := true
  boundaryOperatorMatchesSelectedScalar := true
  sourceLocalJoiningDerivationEstablished := true
  exactFiniteRankDictionaryEstablished := false

open BulkBoundaryScalarContext.Countermodels in
def PhysicalGKPMasslessScalarCorrelatorCompositionAt
    (readout : PhysicalScalarCorrelatorCompositionReadout) : Prop :=
  readout.source = .gubserKlebanovPolyakov1998MasslessScalar ∧
    readout.scalar.source = readout.source ∧
      PhysicalGKPMasslessBulkBoundaryScalarAt readout.scalar ∧
        readout.boundaryGeneratingFunctionalDerivative =
            readout.bulkOnShellFunctionalDerivative ∧
          readout.positionSpaceTwoPointPower =
              2 * readout.scalar.operatorDimension ∧
            readout.momentumNonanalyticPower = 4 ∧
              readout.momentumLogarithmRetained = true ∧
                readout.analyticContactTermDistinguished = true ∧
                  readout.boundarySourceMatchesBulkSource = true ∧
                    readout.boundaryOperatorMatchesSelectedScalar = true ∧
                      readout.sourceLocalJoiningDerivationEstablished = true ∧
                        readout.exactFiniteRankDictionaryEstablished = false

open BulkBoundaryScalarContext.Countermodels in
def PhysicalWittenMassiveScalarCorrelatorCompositionAt
    (readout : PhysicalScalarCorrelatorCompositionReadout) : Prop :=
  readout.source = .witten1998MassiveProtectedScalar ∧
    readout.scalar.source = readout.source ∧
      PhysicalWittenMassiveBulkBoundaryScalarAt readout.scalar ∧
        readout.boundaryGeneratingFunctionalDerivative =
            readout.bulkOnShellFunctionalDerivative ∧
          readout.positionSpaceTwoPointPower =
              2 * readout.scalar.operatorDimension ∧
            readout.boundarySourceMatchesBulkSource = true ∧
              readout.boundaryOperatorMatchesSelectedScalar = true ∧
                readout.sourceLocalJoiningDerivationEstablished = true ∧
                  readout.exactFiniteRankDictionaryEstablished = false

open BulkBoundaryScalarContext.Countermodels in
theorem physical_gkp_scalar_correlator_composition_is_nonvacuous :
    PhysicalGKPMasslessScalarCorrelatorCompositionAt
      physicalGKPMasslessScalarCorrelatorComposition := by
  norm_num [PhysicalGKPMasslessScalarCorrelatorCompositionAt,
    PhysicalGKPMasslessBulkBoundaryScalarAt,
    physicalGKPMasslessScalarCorrelatorComposition,
    physicalGKPMasslessBulkBoundaryScalar]

open BulkBoundaryScalarContext.Countermodels in
theorem physical_witten_scalar_correlator_composition_is_nonvacuous :
    PhysicalWittenMassiveScalarCorrelatorCompositionAt
      physicalWittenMassiveScalarCorrelatorComposition := by
  norm_num [PhysicalWittenMassiveScalarCorrelatorCompositionAt,
    PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalWittenMassiveScalarCorrelatorComposition,
    physicalWittenMassiveBulkBoundaryScalar]

def physicalGKPScalarCompositionWrongBoundaryDerivative :
    PhysicalScalarCorrelatorCompositionReadout :=
  { physicalGKPMasslessScalarCorrelatorComposition with
    boundaryGeneratingFunctionalDerivative := 4 }

def physicalGKPScalarCompositionWithoutMomentumLogarithm :
    PhysicalScalarCorrelatorCompositionReadout :=
  { physicalGKPMasslessScalarCorrelatorComposition with
    momentumLogarithmRetained := false }

open BulkBoundaryScalarContext.Countermodels in
def physicalWittenScalarCompositionWrongPhysicalBranch :
    PhysicalScalarCorrelatorCompositionReadout :=
  { physicalWittenMassiveScalarCorrelatorComposition with
    scalar := physicalWittenMassiveScalarWrongBranch }

def physicalWittenScalarCompositionWithoutSourceHandoff :
    PhysicalScalarCorrelatorCompositionReadout :=
  { physicalWittenMassiveScalarCorrelatorComposition with
    sourceLocalJoiningDerivationEstablished := false }

open BulkBoundaryScalarContext.Countermodels in
theorem physical_scalar_composition_rejects_wrong_derivatives_branches_and_handoffs :
    ¬PhysicalGKPMasslessScalarCorrelatorCompositionAt
        physicalGKPScalarCompositionWrongBoundaryDerivative ∧
      ¬PhysicalGKPMasslessScalarCorrelatorCompositionAt
        physicalGKPScalarCompositionWithoutMomentumLogarithm ∧
        ¬PhysicalWittenMassiveScalarCorrelatorCompositionAt
          physicalWittenScalarCompositionWrongPhysicalBranch ∧
          ¬PhysicalWittenMassiveScalarCorrelatorCompositionAt
            physicalWittenScalarCompositionWithoutSourceHandoff := by
  norm_num [PhysicalGKPMasslessScalarCorrelatorCompositionAt,
    PhysicalWittenMassiveScalarCorrelatorCompositionAt,
    PhysicalGKPMasslessBulkBoundaryScalarAt,
    PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalGKPScalarCompositionWrongBoundaryDerivative,
    physicalGKPScalarCompositionWithoutMomentumLogarithm,
    physicalWittenScalarCompositionWrongPhysicalBranch,
    physicalWittenScalarCompositionWithoutSourceHandoff,
    physicalGKPMasslessScalarCorrelatorComposition,
    physicalWittenMassiveScalarCorrelatorComposition,
    physicalGKPMasslessBulkBoundaryScalar,
    physicalWittenMassiveBulkBoundaryScalar,
    physicalWittenMassiveScalarWrongBranch]

open BulkBoundaryScalarContext.Countermodels in
theorem
    scalar_correlators_distinguish_massless_flux_logs_massive_branches_and_source_handoffs :
    PhysicalGKPMasslessScalarCorrelatorCompositionAt
        physicalGKPMasslessScalarCorrelatorComposition ∧
      PhysicalWittenMassiveScalarCorrelatorCompositionAt
        physicalWittenMassiveScalarCorrelatorComposition ∧
        physicalGKPMasslessScalarCorrelatorComposition.positionSpaceTwoPointPower =
            8 ∧
          physicalGKPMasslessScalarCorrelatorComposition.momentumNonanalyticPower =
              4 ∧
            physicalWittenMassiveScalarCorrelatorComposition.positionSpaceTwoPointPower =
                6 ∧
              ¬PhysicalGKPMasslessScalarCorrelatorCompositionAt
                physicalGKPScalarCompositionWithoutMomentumLogarithm ∧
                ¬PhysicalWittenMassiveScalarCorrelatorCompositionAt
                  physicalWittenScalarCompositionWrongPhysicalBranch ∧
                  ¬PhysicalWittenMassiveScalarCorrelatorCompositionAt
                    physicalWittenScalarCompositionWithoutSourceHandoff := by
  norm_num [PhysicalGKPMasslessScalarCorrelatorCompositionAt,
    PhysicalWittenMassiveScalarCorrelatorCompositionAt,
    PhysicalGKPMasslessBulkBoundaryScalarAt,
    PhysicalWittenMassiveBulkBoundaryScalarAt,
    physicalGKPScalarCompositionWithoutMomentumLogarithm,
    physicalWittenScalarCompositionWrongPhysicalBranch,
    physicalWittenScalarCompositionWithoutSourceHandoff,
    physicalGKPMasslessScalarCorrelatorComposition,
    physicalWittenMassiveScalarCorrelatorComposition,
    physicalGKPMasslessBulkBoundaryScalar,
    physicalWittenMassiveBulkBoundaryScalar,
    physicalWittenMassiveScalarWrongBranch]

end Countermodels

end ScalarCorrelatorCompositionContext

end PhysicsLogic.Framework
