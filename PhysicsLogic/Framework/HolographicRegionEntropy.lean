import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Holographic Region Entropy

Ryu and Takayanagi 2006 and Lewkowycz and Maldacena 2013 independently use
the same narrow technical inference. A boundary region and its boundary are
paired with a selected anchored codimension-two bulk surface in a regime in
which boundary and bulk descriptions are valid. An explicit observable
dictionary relates the boundary entropy observable to the normalized bulk
area observable. A paper-local route selects a minimal or extremal surface,
and a separate paper-local bridge identifies its normalized area with the
boundary-region entropy.

The proof-free model below retains all eight selected indices and all fifteen
semantic families used by that inference. Exact model retention is required
before route applicability or theory/world grounding. RT's proposal and
checks, LM's replica symmetry and analytic continuation assumptions, density
matrices, replica geometries, Einstein equations, cone calculations, Newton's
constant, and the epistemic status of either argument remain paper-local.

The completed route also projects to the neutral duality interface: the
selected boundary entropy sector is inhabited, its translated bulk observable
exists, and the two descriptions predict the same selected entropy value.
This is deliberately weaker than preservation of the complete prediction
relation for every value.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uRegime uRegion uBoundary uSurface uArea uEntropy uObservable
  uTheory uWorld uDerivation

/--
Proof-free data selected before the holographic entropy calculation determines
the common boundary/bulk value. No duality, dictionary, surface-selection,
area, normalization, or entropy claim is stored in this structure.
-/
structure HolographicEntropyDeterminationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  boundaryDescription : Description
  bulkDescription : Description
  region : Region
  boundary : RegionBoundary
  surface : BulkSurface
  areaValue : AreaValue
  entropyValue : EntropyValue
  boundaryObservable : Observable
  bulkObservable : Observable
  regime : Regime

/-- The selected boundary/bulk entropy-value agreement explained by the route. -/
structure HolographicEntropyPredictionAgreementPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (BulkSurface : Type uSurface)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  boundaryDescription : Description
  bulkDescription : Description
  region : Region
  surface : BulkSurface
  entropyValue : EntropyValue
  boundaryObservable : Observable
  bulkObservable : Observable
  regime : Regime

/--
The ordinary entropy-determination constraint together with one typed
paper-local derivation relation. The source relation is proposition-valued
and stores no proof in the token itself.
-/
structure HolographicEntropyExplanationSourceConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable)
    (Derivation : Type uDerivation) where
  determinationConstraint :
    HolographicEntropyDeterminationConstraint
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure HolographicRegionEntropyContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  boundaryDescription : Description
  bulkDescription : Description
  selectedRegion : Region
  selectedBoundary : RegionBoundary
  selectedSurface : BulkSurface
  selectedRegime : Regime
  selectedAreaValue : AreaValue
  selectedEntropyValue : EntropyValue
  validity : ValidityContext Description Regime
  duality : DualityContext Description Observable EntropyValue Regime
  boundaryEntropyObservable : Region -> Observable
  bulkAreaEntropyObservable : BulkSurface -> Observable
  boundaryOfRegion : Region -> RegionBoundary -> Prop
  surfaceAnchoredOn : BulkSurface -> RegionBoundary -> Prop
  codimensionTwo : BulkSurface -> Prop
  surfaceSelectedForRegionAt : Region -> BulkSurface -> Regime -> Prop
  minimalOrExtremal : BulkSurface -> Prop
  surfaceArea : BulkSurface -> AreaValue
  regionEntropy : Region -> EntropyValue
  entropyFromArea : AreaValue -> EntropyValue

/-!
The selected model contains data, functions, and proposition-valued
relations, but no proofs. Flattening the duality context is intentional: it
makes each route-used dictionary component independently auditable.
-/
structure HolographicEntropyModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  boundaryDescription : Description
  bulkDescription : Description
  region : Region
  boundary : RegionBoundary
  surface : BulkSurface
  regime : Regime
  areaValue : AreaValue
  entropyValue : EntropyValue
  validity : ValidityContext Description Regime
  observableIn : Description -> Observable -> Regime -> Prop
  predicts : Description -> Observable -> EntropyValue -> Regime -> Prop
  translateObservable : Description -> Description -> Observable -> Observable
  physicallyDual : Description -> Description -> Regime -> Prop
  boundaryEntropyObservable : Region -> Observable
  bulkAreaEntropyObservable : BulkSurface -> Observable
  boundaryOfRegion : Region -> RegionBoundary -> Prop
  surfaceAnchoredOn : BulkSurface -> RegionBoundary -> Prop
  codimensionTwo : BulkSurface -> Prop
  surfaceSelectedForRegionAt : Region -> BulkSurface -> Regime -> Prop
  minimalOrExtremal : BulkSurface -> Prop
  surfaceArea : BulkSurface -> AreaValue
  regionEntropy : Region -> EntropyValue
  entropyFromArea : AreaValue -> EntropyValue

namespace HolographicEntropyModel

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Region : Type uRegion}
  {RegionBoundary : Type uBoundary}
  {BulkSurface : Type uSurface}
  {AreaValue : Type uArea}
  {EntropyValue : Type uEntropy}
  {Observable : Type uObservable}
  (model :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable)

/--
Direct content of one completed holographic region-entropy calculation.
Unlike the context-indexed route, this proposition does not use exact model
equality or count implication-valued selection and entropy bridges by
themselves. Both valid dual descriptions, the region/surface setup, the
observable dictionary and predictions, selected minimality, the area and
normalization calculations, and both entropy equalities hold together on one
proof-free model.
-/
def NonvacuousHolographicRegionEntropyAt : Prop :=
  model.validity.validAt model.boundaryDescription model.regime ∧
    model.validity.validAt model.bulkDescription model.regime ∧
      model.physicallyDual
          model.boundaryDescription model.bulkDescription model.regime ∧
        model.boundaryOfRegion model.region model.boundary ∧
          model.surfaceAnchoredOn model.surface model.boundary ∧
            model.codimensionTwo model.surface ∧
              model.surfaceSelectedForRegionAt
                  model.region model.surface model.regime ∧
                model.observableIn
                    model.boundaryDescription
                    (model.boundaryEntropyObservable model.region)
                    model.regime ∧
                  model.observableIn
                      model.bulkDescription
                      (model.bulkAreaEntropyObservable model.surface)
                      model.regime ∧
                    model.translateObservable
                        model.boundaryDescription model.bulkDescription
                        (model.boundaryEntropyObservable model.region) =
                      model.bulkAreaEntropyObservable model.surface ∧
                      model.predicts
                          model.boundaryDescription
                          (model.boundaryEntropyObservable model.region)
                          (model.regionEntropy model.region) model.regime ∧
                        model.predicts
                            model.bulkDescription
                            (model.bulkAreaEntropyObservable model.surface)
                            (model.entropyFromArea
                              (model.surfaceArea model.surface))
                            model.regime ∧
                          model.minimalOrExtremal model.surface ∧
                            model.surfaceArea model.surface =
                              model.areaValue ∧
                              model.entropyFromArea model.areaValue =
                                model.entropyValue ∧
                                model.regionEntropy model.region =
                                  model.entropyFromArea
                                    (model.surfaceArea model.surface) ∧
                                  model.regionEntropy model.region =
                                    model.entropyValue

/-- The model's flattened duality data, restored to the neutral interface. -/
def toSelectedEntropyDualityContext :
    DualityContext Description Observable EntropyValue Regime where
  observableIn := model.observableIn
  predicts := model.predicts
  translateObservable := model.translateObservable
  physicallyDual := model.physicallyDual

/-- The singleton boundary-observable sector exercised by this calculation. -/
def selectedBoundaryEntropySector : Observable -> Prop :=
  fun observable =>
    observable = model.boundaryEntropyObservable model.region

def selectedHolographicEntropyDeterminationConstraint :
    HolographicEntropyDeterminationConstraint
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable where
  boundaryDescription := model.boundaryDescription
  bulkDescription := model.bulkDescription
  region := model.region
  boundary := model.boundary
  surface := model.surface
  areaValue := model.areaValue
  entropyValue := model.entropyValue
  boundaryObservable := model.boundaryEntropyObservable model.region
  bulkObservable := model.bulkAreaEntropyObservable model.surface
  regime := model.regime

def selectedHolographicEntropyPredictionAgreementPhenomenon :
    HolographicEntropyPredictionAgreementPhenomenon
      Description Regime Region BulkSurface EntropyValue Observable where
  boundaryDescription := model.boundaryDescription
  bulkDescription := model.bulkDescription
  region := model.region
  surface := model.surface
  entropyValue := model.entropyValue
  boundaryObservable := model.boundaryEntropyObservable model.region
  bulkObservable := model.bulkAreaEntropyObservable model.surface
  regime := model.regime

/-- The selected entropy-determination constraint plus one paper derivation. -/
def selectedHolographicEntropyExplanationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    HolographicEntropyExplanationSourceConstraint
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable Derivation where
  determinationConstraint :=
    model.selectedHolographicEntropyDeterminationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/--
The calculated entropy output, kept separate from the duality, dictionary,
surface, area, and normalization route that determines it.
-/
def SelectedHolographicEntropyPredictionAgreementAt : Prop :=
  model.regionEntropy model.region = model.entropyValue ∧
    model.predicts model.boundaryDescription
        (model.boundaryEntropyObservable model.region)
        model.entropyValue model.regime ∧
      model.predicts model.bulkDescription
        (model.bulkAreaEntropyObservable model.surface)
        model.entropyValue model.regime

/--
One inhabited mapped observable and one common predicted entropy value. This
is intentionally weaker than preservation of the complete prediction relation
for every observable and value.
-/
def DirectSelectedMappedEntropyPredictionAgreementAt : Prop :=
  model.physicallyDual
      model.boundaryDescription model.bulkDescription model.regime ∧
    model.toSelectedEntropyDualityContext.DictionaryTotalAt
        model.boundaryDescription model.bulkDescription model.regime
          model.selectedBoundaryEntropySector ∧
      model.predicts model.boundaryDescription
          (model.boundaryEntropyObservable model.region)
          model.entropyValue model.regime ∧
        model.predicts model.bulkDescription
          (model.translateObservable
            model.boundaryDescription model.bulkDescription
              (model.boundaryEntropyObservable model.region))
          model.entropyValue model.regime

theorem nonvacuous_entropy_realizes_selected_mapped_prediction_agreement
    (result : model.NonvacuousHolographicRegionEntropyAt) :
    model.DirectSelectedMappedEntropyPredictionAgreementAt := by
  rcases result with
    ⟨_boundaryValid, _bulkValid, dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, boundaryObservable, bulkObservable,
      translated, boundaryPrediction, bulkPrediction, _minimal,
      areaCalculation, normalization, _entropyIdentity, entropyValue⟩
  have selectedBoundaryPrediction :
      model.predicts model.boundaryDescription
        (model.boundaryEntropyObservable model.region)
          model.entropyValue model.regime := by
    rw [entropyValue] at boundaryPrediction
    exact boundaryPrediction
  have selectedBulkPrediction :
      model.predicts model.bulkDescription
        (model.translateObservable
          model.boundaryDescription model.bulkDescription
            (model.boundaryEntropyObservable model.region))
          model.entropyValue model.regime := by
    rw [areaCalculation, normalization] at bulkPrediction
    rw [translated]
    exact bulkPrediction
  refine ⟨dual, ?_, selectedBoundaryPrediction, selectedBulkPrediction⟩
  constructor
  · exact
      ⟨model.boundaryEntropyObservable model.region, rfl,
        boundaryObservable⟩
  · intro observable selected _sourceObservable
    rcases selected with rfl
    change
      model.observableIn model.bulkDescription
        (model.translateObservable
          model.boundaryDescription model.bulkDescription
            (model.boundaryEntropyObservable model.region)) model.regime
    rw [translated]
    exact bulkObservable

end HolographicEntropyModel

structure HolographicEntropyTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  theory : Theory
  model :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable

structure HolographicEntropyWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  world : World
  model :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable

inductive HolographicEntropyClaim where
  | selectedHolographicRegionEntropySemantics
  | holographicRegionSetup
  | boundaryDescriptionValid
  | bulkDescriptionValid
  | descriptionsPhysicallyDual
  | regionHasBoundary
  | surfaceAnchoredOnBoundary
  | codimensionTwoSurface
  | surfaceSelectedForRegion
  | boundaryEntropyObservableAvailable
  | bulkAreaEntropyObservableAvailable
  | observableDictionary
  | boundaryEntropyPrediction
  | bulkAreaEntropyPrediction
  | surfaceSelectionBridge
  | areaEntropyBridge
  | entropyRouteApplicable
  | areaCalculation
  | areaNormalization
  | normalizedAreaEntropyValue
  | entropyCalculationApplicable
  | selectedMinimalOrExtremalSurface
  | regionEntropyValue
  | nonvacuousHolographicRegionEntropy
  | establishedHolographicRegionEntropy
deriving DecidableEq, Repr

structure HolographicRegionEntropyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Region : Type uRegion)
    (RegionBoundary : Type uBoundary)
    (BulkSurface : Type uSurface)
    (AreaValue : Type uArea)
    (EntropyValue : Type uEntropy)
    (Observable : Type uObservable) where
  theoryUsesEntropyModel :
    Theory ->
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable ->
      Prop
  entropyModelRepresentsWorld :
    HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable ->
      World -> Prop
  theoryEntropyClaim :
    Theory ->
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable ->
      HolographicEntropyClaim -> Prop
  physicalEntropyClaim :
    World ->
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable ->
      HolographicEntropyClaim -> Prop

namespace HolographicRegionEntropyContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Region : Type uRegion}
  {RegionBoundary : Type uBoundary}
  {BulkSurface : Type uSurface}
  {AreaValue : Type uArea}
  {EntropyValue : Type uEntropy}
  {Observable : Type uObservable}
  (context :
    HolographicRegionEntropyContext
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable)

def calculationModelAt
    (region : Region)
    (boundary : RegionBoundary)
    (surface : BulkSurface)
    (regime : Regime)
    (areaValue : AreaValue)
    (entropyValue : EntropyValue) :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable where
  boundaryDescription := context.boundaryDescription
  bulkDescription := context.bulkDescription
  region := region
  boundary := boundary
  surface := surface
  regime := regime
  areaValue := areaValue
  entropyValue := entropyValue
  validity := context.validity
  observableIn := context.duality.observableIn
  predicts := context.duality.predicts
  translateObservable := context.duality.translateObservable
  physicallyDual := context.duality.physicallyDual
  boundaryEntropyObservable := context.boundaryEntropyObservable
  bulkAreaEntropyObservable := context.bulkAreaEntropyObservable
  boundaryOfRegion := context.boundaryOfRegion
  surfaceAnchoredOn := context.surfaceAnchoredOn
  codimensionTwo := context.codimensionTwo
  surfaceSelectedForRegionAt := context.surfaceSelectedForRegionAt
  minimalOrExtremal := context.minimalOrExtremal
  surfaceArea := context.surfaceArea
  regionEntropy := context.regionEntropy
  entropyFromArea := context.entropyFromArea

def modelAt
    (region : Region)
    (boundary : RegionBoundary)
    (surface : BulkSurface)
    (regime : Regime)
    (areaValue : AreaValue)
    (entropyValue : EntropyValue) :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable :=
  context.calculationModelAt
    region boundary surface regime areaValue entropyValue

/-- The unique eight-index region-entropy model selected by the context. -/
@[simp] def selectedModel :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable :=
  context.calculationModelAt context.selectedRegion context.selectedBoundary
    context.selectedSurface context.selectedRegime context.selectedAreaValue
      context.selectedEntropyValue

/-- Compatibility name for the exact selected entropy model. -/
def entropyModelAt
    (region : Region)
    (boundary : RegionBoundary)
    (surface : BulkSurface)
    (regime : Regime)
    (areaValue : AreaValue)
    (entropyValue : EntropyValue) :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable :=
  context.modelAt region boundary surface regime areaValue entropyValue

def SelectedHolographicRegionEntropySemanticsAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  model = context.selectedModel

/-- Setup content evaluated solely through the selected proof-free model. -/
def HolographicRegionDataSetupAt
    (_context :
      HolographicRegionEntropyContext
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  model.validity.validAt model.boundaryDescription model.regime ∧
    model.validity.validAt model.bulkDescription model.regime ∧
      model.physicallyDual
          model.boundaryDescription model.bulkDescription model.regime ∧
        model.boundaryOfRegion model.region model.boundary ∧
          model.surfaceAnchoredOn model.surface model.boundary ∧
            model.codimensionTwo model.surface ∧
              model.surfaceSelectedForRegionAt
                  model.region model.surface model.regime ∧
                model.observableIn
                    model.boundaryDescription
                    (model.boundaryEntropyObservable model.region)
                    model.regime ∧
                  model.observableIn
                      model.bulkDescription
                      (model.bulkAreaEntropyObservable model.surface)
                      model.regime ∧
                    model.translateObservable
                        model.boundaryDescription model.bulkDescription
                        (model.boundaryEntropyObservable model.region) =
                      model.bulkAreaEntropyObservable model.surface ∧
                      model.predicts
                          model.boundaryDescription
                          (model.boundaryEntropyObservable model.region)
                          (model.regionEntropy model.region) model.regime ∧
                        model.predicts
                            model.bulkDescription
                            (model.bulkAreaEntropyObservable model.surface)
                            (model.entropyFromArea
                              (model.surfaceArea model.surface))
                            model.regime

/-- Context-indexed compatibility proposition used by paper-local setup data. -/
def HolographicRegionSetupAt
    (region : Region)
    (boundary : RegionBoundary)
    (surface : BulkSurface)
    (regime : Regime) : Prop :=
  context.validity.validAt context.boundaryDescription regime ∧
    context.validity.validAt context.bulkDescription regime ∧
      context.duality.physicallyDual
          context.boundaryDescription context.bulkDescription regime ∧
        context.boundaryOfRegion region boundary ∧
          context.surfaceAnchoredOn surface boundary ∧
            context.codimensionTwo surface ∧
              context.surfaceSelectedForRegionAt region surface regime ∧
                context.duality.observableIn
                    context.boundaryDescription
                    (context.boundaryEntropyObservable region) regime ∧
                  context.duality.observableIn
                      context.bulkDescription
                      (context.bulkAreaEntropyObservable surface) regime ∧
                    context.duality.translateObservable
                        context.boundaryDescription context.bulkDescription
                        (context.boundaryEntropyObservable region) =
                      context.bulkAreaEntropyObservable surface ∧
                      context.duality.predicts
                          context.boundaryDescription
                          (context.boundaryEntropyObservable region)
                          (context.regionEntropy region) regime ∧
                        context.duality.predicts
                            context.bulkDescription
                            (context.bulkAreaEntropyObservable surface)
                            (context.entropyFromArea
                              (context.surfaceArea surface)) regime

def SelectedHolographicRegionSetupAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.SelectedHolographicRegionEntropySemanticsAt model ∧
    context.HolographicRegionDataSetupAt model

theorem selected_semantics_and_context_setup_establish_model_setup
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (selected :
      context.SelectedHolographicRegionEntropySemanticsAt model)
    (setup :
      context.HolographicRegionSetupAt
        model.region model.boundary model.surface model.regime) :
    context.SelectedHolographicRegionSetupAt model := by
  refine ⟨selected, ?_⟩
  rw [selected] at setup ⊢
  simpa [HolographicRegionDataSetupAt, HolographicRegionSetupAt,
    selectedModel, calculationModelAt] using setup

theorem selected_model_setup_exposes_context_setup
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (setup : context.SelectedHolographicRegionSetupAt model) :
    context.HolographicRegionSetupAt
      model.region model.boundary model.surface model.regime := by
  rcases setup with ⟨selected, data⟩
  rw [selected] at data ⊢
  simpa [HolographicRegionDataSetupAt, HolographicRegionSetupAt,
    selectedModel, calculationModelAt] using data

def SurfaceSelectionBridgeAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.SelectedHolographicRegionSetupAt model ->
    model.minimalOrExtremal model.surface

def AreaEntropyBridgeAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.SelectedHolographicRegionSetupAt model ->
    model.minimalOrExtremal model.surface ->
      model.regionEntropy model.region =
        model.entropyFromArea (model.surfaceArea model.surface)

def AreaCalculationAt
    (_context :
      HolographicRegionEntropyContext
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  model.surfaceArea model.surface = model.areaValue

def AreaNormalizationAt
    (_context :
      HolographicRegionEntropyContext
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  model.entropyFromArea model.areaValue = model.entropyValue

def HolographicEntropyRouteApplicableAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.SelectedHolographicRegionSetupAt model ∧
    context.SurfaceSelectionBridgeAt model ∧
      context.AreaEntropyBridgeAt model

def HolographicEntropyCalculationApplicableAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.HolographicEntropyRouteApplicableAt model ∧
    context.AreaCalculationAt model ∧
      context.AreaNormalizationAt model

/-!
The structural projection is calculation-bounded. The exact selected model,
physical duality, observable dictionary, anchored surface setup, surface-
selection bridge, area-entropy bridge, area calculation, and normalization
must all be present. The final entropy equality and selected-value predictions
are absent from the constraint.
-/
def toStructuralExplanationContext
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) :
    StructuralExplanationContext
      (HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      (HolographicEntropyDeterminationConstraint
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      (HolographicEntropyPredictionAgreementPhenomenon
        Description Regime Region BulkSurface EntropyValue Observable)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedHolographicEntropyDeterminationConstraint ∧
        regime = model.regime ∧
          context.HolographicEntropyCalculationApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedHolographicEntropyPredictionAgreementPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedHolographicEntropyPredictionAgreementAt

/-- The complete calculation structurally explains the selected agreement. -/
def RouteStructuralHolographicEntropyExplanationAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedHolographicEntropyPredictionAgreementPhenomenon model.regime

/--
Source-sensitive structural semantics for one selected holographic entropy
calculation. The source constraint adds one typed paper derivation without
storing an established entropy result or selected prediction output.
-/
def toSourceStructuralExplanationContext
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      (HolographicEntropyExplanationSourceConstraint
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable Derivation)
      (HolographicEntropyPredictionAgreementPhenomenon
        Description Regime Region BulkSurface EntropyValue Observable)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedHolographicEntropyExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.HolographicEntropyCalculationApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedHolographicEntropyPredictionAgreementPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedHolographicEntropyPredictionAgreementAt

/-- Source-sensitive structural explanation of one selected entropy result. -/
def RouteSourceStructuralHolographicEntropyExplanationAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedHolographicEntropyPredictionAgreementPhenomenon model.regime

def EstablishedHolographicRegionEntropyAt
    (model :
    HolographicEntropyModel
      Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable) : Prop :=
  context.SelectedHolographicRegionSetupAt model ∧
    model.NonvacuousHolographicRegionEntropyAt

def claimHoldsAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) :
    HolographicEntropyClaim -> Prop
  | .selectedHolographicRegionEntropySemantics =>
      context.SelectedHolographicRegionEntropySemanticsAt model
  | .holographicRegionSetup =>
      context.SelectedHolographicRegionSetupAt model
  | .boundaryDescriptionValid =>
      model.validity.validAt model.boundaryDescription model.regime
  | .bulkDescriptionValid =>
      model.validity.validAt model.bulkDescription model.regime
  | .descriptionsPhysicallyDual =>
      model.physicallyDual
        model.boundaryDescription model.bulkDescription model.regime
  | .regionHasBoundary =>
      model.boundaryOfRegion model.region model.boundary
  | .surfaceAnchoredOnBoundary =>
      model.surfaceAnchoredOn model.surface model.boundary
  | .codimensionTwoSurface =>
      model.codimensionTwo model.surface
  | .surfaceSelectedForRegion =>
      model.surfaceSelectedForRegionAt
        model.region model.surface model.regime
  | .boundaryEntropyObservableAvailable =>
      model.observableIn model.boundaryDescription
        (model.boundaryEntropyObservable model.region) model.regime
  | .bulkAreaEntropyObservableAvailable =>
      model.observableIn model.bulkDescription
        (model.bulkAreaEntropyObservable model.surface) model.regime
  | .observableDictionary =>
      model.translateObservable
          model.boundaryDescription model.bulkDescription
          (model.boundaryEntropyObservable model.region) =
        model.bulkAreaEntropyObservable model.surface
  | .boundaryEntropyPrediction =>
      model.predicts model.boundaryDescription
        (model.boundaryEntropyObservable model.region)
        (model.regionEntropy model.region) model.regime
  | .bulkAreaEntropyPrediction =>
      model.predicts model.bulkDescription
        (model.bulkAreaEntropyObservable model.surface)
        (model.entropyFromArea (model.surfaceArea model.surface))
        model.regime
  | .surfaceSelectionBridge =>
      context.SurfaceSelectionBridgeAt model
  | .areaEntropyBridge =>
      context.AreaEntropyBridgeAt model
  | .entropyRouteApplicable =>
      context.HolographicEntropyRouteApplicableAt model
  | .areaCalculation =>
      context.AreaCalculationAt model
  | .areaNormalization =>
      context.AreaNormalizationAt model
  | .normalizedAreaEntropyValue =>
      context.AreaCalculationAt model ∧ context.AreaNormalizationAt model
  | .entropyCalculationApplicable =>
      context.HolographicEntropyCalculationApplicableAt model
  | .selectedMinimalOrExtremalSurface =>
      model.minimalOrExtremal model.surface
  | .regionEntropyValue =>
      model.regionEntropy model.region = model.entropyValue
  | .nonvacuousHolographicRegionEntropy =>
      model.NonvacuousHolographicRegionEntropyAt
  | .establishedHolographicRegionEntropy =>
      context.EstablishedHolographicRegionEntropyAt model

/-- Compatibility name retained for paper adapters and policy audits. -/
def HolographicEntropyClaimHoldsAt
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (claim : HolographicEntropyClaim) : Prop :=
  context.claimHoldsAt model claim

def entropyTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) :
    HolographicEntropyTheory
      Theory Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable :=
  let _retainedBoundaryDescription := context.boundaryDescription
  ⟨theory, model⟩

def entropyWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) :
    HolographicEntropyWorld
      World Description Regime Region RegionBoundary BulkSurface AreaValue
        EntropyValue Observable :=
  let _retainedBoundaryDescription := context.boundaryDescription
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable) :
    TheoryModelContext
      (HolographicEntropyWorld
        World Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      (HolographicEntropyTheory
        Theory Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      (HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
      HolographicEntropyClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedHolographicRegionSetupAt model ∧
        interpretation.theoryUsesEntropyModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedHolographicRegionSetupAt model ∧
        interpretation.entropyModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedHolographicRegionEntropySemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesEntropyModel theory.theory theory.model ∧
      interpretation.theoryEntropyClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.entropyModelRepresentsWorld world.model world.world ∧
      interpretation.physicalEntropyClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable)
    (theory : Theory)
    (world : World)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (context.entropyTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (context.entropyWorldAt world model) ()

/--
Ground the exact selected holographic setup without assuming a
surface-selection bridge, area calculation, normalization, or entropy result.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable)
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (selectedSetup : context.SelectedHolographicRegionSetupAt model)
    (theoryUse : interpretation.theoryUsesEntropyModel theory model)
    (worldRepresentation :
      interpretation.entropyModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.theoryEntropyClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.physicalEntropyClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (context.entropyTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (context.entropyWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

def TheoryModelGroundedHolographicRegionEntropyAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable)
    (theory : Theory)
    (world : World)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable) : Prop :=
  context.EstablishedHolographicRegionEntropyAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_bridges_make_entropy_route_applicable
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (setup : context.SelectedHolographicRegionSetupAt model)
    (selection : context.SurfaceSelectionBridgeAt model)
    (areaBridge : context.AreaEntropyBridgeAt model) :
    context.HolographicEntropyRouteApplicableAt model :=
  ⟨setup, selection, areaBridge⟩

theorem applicable_route_establishes_area_entropy_identity
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (applicable : context.HolographicEntropyRouteApplicableAt model) :
    model.minimalOrExtremal model.surface ∧
      model.regionEntropy model.region =
        model.entropyFromArea (model.surfaceArea model.surface) := by
  have minimal := applicable.2.1 applicable.1
  exact ⟨minimal, applicable.2.2 applicable.1 minimal⟩

theorem calculated_area_establishes_region_entropy
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (applicable :
      context.HolographicEntropyCalculationApplicableAt model) :
    context.EstablishedHolographicRegionEntropyAt model := by
  rcases applicable with
    ⟨⟨setup, selectionBridge, areaEntropyBridge⟩,
      areaCalculation, normalization⟩
  have minimal := selectionBridge setup
  have entropyIdentity := areaEntropyBridge setup minimal
  have entropyValue :=
    entropyIdentity.trans
      ((congrArg model.entropyFromArea areaCalculation).trans normalization)
  rcases setup.2 with
    ⟨boundaryValid, bulkValid, dual, boundaryOf, anchored, codimension,
      selectedSurface, boundaryObservable, bulkObservable, translated,
      boundaryPrediction, bulkPrediction⟩
  exact
    ⟨setup, boundaryValid, bulkValid, dual, boundaryOf, anchored,
      codimension, selectedSurface, boundaryObservable, bulkObservable,
      translated, boundaryPrediction, bulkPrediction, minimal,
      areaCalculation, normalization, entropyIdentity, entropyValue⟩

/--
The source-ordered calculation yields the selected entropy equality and the
same selected prediction value in the native boundary and bulk observables.
No established or model-native terminal endpoint is used.
-/
theorem applicable_calculation_establishes_selected_entropy_prediction_agreement
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (applicable :
      context.HolographicEntropyCalculationApplicableAt model) :
    model.SelectedHolographicEntropyPredictionAgreementAt := by
  rcases applicable with
    ⟨⟨setup, selectionBridge, areaEntropyBridge⟩,
      areaCalculation, normalization⟩
  have minimal := selectionBridge setup
  have entropyIdentity := areaEntropyBridge setup minimal
  have entropyValue :=
    entropyIdentity.trans
      ((congrArg model.entropyFromArea areaCalculation).trans normalization)
  rcases setup.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable, _bulkObservable,
      _translated, boundaryPrediction, bulkPrediction⟩
  have selectedBoundaryPrediction :
      model.predicts model.boundaryDescription
        (model.boundaryEntropyObservable model.region)
          model.entropyValue model.regime := by
    rw [entropyValue] at boundaryPrediction
    exact boundaryPrediction
  have selectedBulkPrediction :
      model.predicts model.bulkDescription
        (model.bulkAreaEntropyObservable model.surface)
          model.entropyValue model.regime := by
    rw [areaCalculation, normalization] at bulkPrediction
    exact bulkPrediction
  exact ⟨entropyValue, selectedBoundaryPrediction, selectedBulkPrediction⟩

/--
The applicable duality/dictionary/surface calculation is a satisfied
structural constraint necessitating the selected boundary/bulk agreement.
-/
theorem applicable_calculation_realizes_structural_holographic_entropy_explanation
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (applicable :
      context.HolographicEntropyCalculationApplicableAt model) :
    context.RouteStructuralHolographicEntropyExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedHolographicEntropyDeterminationConstraint
        model.selectedHolographicEntropyPredictionAgreementPhenomenon
          model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        candidateCalculation⟩
    have agreement :=
      context
        |>.applicable_calculation_establishes_selected_entropy_prediction_agreement
          candidateCalculation
    exact ⟨rfl, rfl, rfl, agreement⟩

/--
A realized typed paper derivation and complete raw entropy calculation
source-sensitively explain the selected boundary/bulk agreement without
consuming the established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_calculation_realize_source_structural_holographic_entropy_explanation
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.HolographicEntropyCalculationApplicableAt model) :
    context.RouteSourceStructuralHolographicEntropyExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedHolographicEntropyExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedHolographicEntropyPredictionAgreementPhenomenon
    model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateCalculation⟩
    have agreement :=
      context
        |>.applicable_calculation_establishes_selected_entropy_prediction_agreement
          candidateCalculation
    exact ⟨rfl, rfl, rfl, agreement⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_holographic_entropy_explanation_exposes_derivation
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralHolographicEntropyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary explanation. -/
theorem
    source_structural_holographic_entropy_explanation_entails_ordinary_explanation
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralHolographicEntropyExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralHolographicEntropyExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_calculation_realizes_structural_holographic_entropy_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the exact selected agreement output. -/
theorem structural_holographic_entropy_explanation_entails_selected_agreement
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (explanation :
      context.RouteStructuralHolographicEntropyExplanationAt model) :
    model.SelectedHolographicEntropyPredictionAgreementAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedHolographicEntropyPredictionAgreementPhenomenon
          model.regime explanation
  exact obtains.2.2.2

theorem established_entropy_iff_selected_setup_and_nonvacuous
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable} :
    context.EstablishedHolographicRegionEntropyAt model ↔
      context.SelectedHolographicRegionSetupAt model ∧
        model.NonvacuousHolographicRegionEntropyAt :=
  Iff.rfl

/--
An established route exposes all exercised setup, dictionary, surface, area,
normalization, and entropy facts directly on the selected proof-free model.
-/
theorem established_entropy_exhibits_nonvacuous_holographic_region_entropy
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    model.NonvacuousHolographicRegionEntropyAt :=
  established.2

/--
An established entropy calculation realizes one inhabited translated
observable and one common selected entropy prediction across the two
descriptions.
-/
theorem established_entropy_realizes_selected_mapped_prediction_agreement
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    model.DirectSelectedMappedEntropyPredictionAgreementAt :=
  model.nonvacuous_entropy_realizes_selected_mapped_prediction_agreement
    established.2

theorem theory_model_grounding_exposes_selected_holographic_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable}
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedHolographicRegionSetupAt model :=
  grounding.1.1.2.1

theorem established_entropy_and_grounding_establish_theory_model_grounded_entropy
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable)
    (theory : Theory)
    (world : World)
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (established : context.EstablishedHolographicRegionEntropyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedHolographicRegionEntropyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_entropy_exposes_selected_semantics
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.SelectedHolographicRegionEntropySemanticsAt model :=
  established.1.1

theorem established_entropy_exposes_holographic_setup
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.SelectedHolographicRegionSetupAt model :=
  established.1

theorem established_entropy_exposes_surface_selection_bridge
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.SurfaceSelectionBridgeAt model := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable,
      _bulkObservable, _translated, _boundaryPrediction,
      _bulkPrediction, minimal, _areaCalculation, _normalization,
      _entropyIdentity, _entropyValue⟩
  exact fun _setup => minimal

theorem established_entropy_exposes_area_entropy_bridge
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.AreaEntropyBridgeAt model := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable,
      _bulkObservable, _translated, _boundaryPrediction,
      _bulkPrediction, _minimal, _areaCalculation, _normalization,
      entropyIdentity, _entropyValue⟩
  exact fun _setup _minimal => entropyIdentity

theorem established_entropy_exposes_area_calculation_and_normalization
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.AreaCalculationAt model ∧ context.AreaNormalizationAt model := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable,
      _bulkObservable, _translated, _boundaryPrediction,
      _bulkPrediction, _minimal, areaCalculation, normalization,
      _entropyIdentity, _entropyValue⟩
  exact ⟨areaCalculation, normalization⟩

theorem established_entropy_exposes_region_entropy_value
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    model.regionEntropy model.region = model.entropyValue := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable,
      _bulkObservable, _translated, _boundaryPrediction,
      _bulkPrediction, _minimal, _areaCalculation, _normalization,
      _entropyIdentity, entropyValue⟩
  exact entropyValue

theorem established_entropy_exposes_selected_surface_and_value
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    model.minimalOrExtremal model.surface ∧
      model.surfaceArea model.surface = model.areaValue ∧
        model.entropyFromArea model.areaValue = model.entropyValue ∧
          model.regionEntropy model.region = model.entropyValue := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, _dual, _boundaryOf, _anchored,
      _codimension, _selectedSurface, _boundaryObservable,
      _bulkObservable, _translated, _boundaryPrediction,
      _bulkPrediction, minimal, areaCalculation, normalization,
      _entropyIdentity, entropyValue⟩
  exact ⟨minimal, areaCalculation, normalization, entropyValue⟩

theorem established_entropy_exposes_dual_observable_agreement
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    model.physicallyDual
        model.boundaryDescription model.bulkDescription model.regime ∧
      model.observableIn model.boundaryDescription
          (model.boundaryEntropyObservable model.region) model.regime ∧
        model.observableIn model.bulkDescription
            (model.bulkAreaEntropyObservable model.surface) model.regime ∧
          model.translateObservable
              model.boundaryDescription model.bulkDescription
              (model.boundaryEntropyObservable model.region) =
            model.bulkAreaEntropyObservable model.surface ∧
            model.predicts model.boundaryDescription
                (model.boundaryEntropyObservable model.region)
                (model.regionEntropy model.region) model.regime ∧
              model.predicts model.bulkDescription
                  (model.bulkAreaEntropyObservable model.surface)
                  (model.entropyFromArea (model.surfaceArea model.surface))
                  model.regime ∧
                  model.regionEntropy model.region =
                    model.entropyFromArea
                      (model.surfaceArea model.surface) := by
  rcases established.2 with
    ⟨_boundaryValid, _bulkValid, dual, _boundaryOf, _anchored,
      _codimension, _selected, boundaryObservable, bulkObservable,
      translated, boundaryPrediction, bulkPrediction, _minimal,
      _areaCalculation, _normalization, entropyIdentity, _entropyValue⟩
  exact
    ⟨dual, boundaryObservable, bulkObservable, translated,
      boundaryPrediction, bulkPrediction, entropyIdentity⟩

theorem established_entropy_exposes_complete_route
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.HolographicEntropyRouteApplicableAt model :=
  ⟨established.1,
    context.established_entropy_exposes_surface_selection_bridge established,
    context.established_entropy_exposes_area_entropy_bridge established⟩

theorem established_entropy_exposes_complete_calculation_route
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    context.HolographicEntropyCalculationApplicableAt model :=
  ⟨context.established_entropy_exposes_complete_route established,
    context.established_entropy_exposes_area_calculation_and_normalization
      established⟩

theorem established_entropy_realizes_every_shared_claim
    (model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable)
    (established : context.EstablishedHolographicRegionEntropyAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have setup := established.1
  have route := context.established_entropy_exposes_complete_route established
  have calculationRoute :=
    context.established_entropy_exposes_complete_calculation_route established
  rcases established.2 with
    ⟨boundaryValid, bulkValid, dual, boundaryOf, anchored, codimension,
      selectedSurface, boundaryObservable, bulkObservable, translated,
      boundaryPrediction, bulkPrediction, minimal, areaCalculation,
      normalization, _entropyIdentity, entropyValue⟩
  intro claim
  cases claim with
  | selectedHolographicRegionEntropySemantics => exact setup.1
  | holographicRegionSetup => exact setup
  | boundaryDescriptionValid => exact boundaryValid
  | bulkDescriptionValid => exact bulkValid
  | descriptionsPhysicallyDual => exact dual
  | regionHasBoundary => exact boundaryOf
  | surfaceAnchoredOnBoundary => exact anchored
  | codimensionTwoSurface => exact codimension
  | surfaceSelectedForRegion => exact selectedSurface
  | boundaryEntropyObservableAvailable => exact boundaryObservable
  | bulkAreaEntropyObservableAvailable => exact bulkObservable
  | observableDictionary => exact translated
  | boundaryEntropyPrediction => exact boundaryPrediction
  | bulkAreaEntropyPrediction => exact bulkPrediction
  | surfaceSelectionBridge => exact route.2.1
  | areaEntropyBridge => exact route.2.2
  | entropyRouteApplicable => exact route
  | areaCalculation => exact areaCalculation
  | areaNormalization => exact normalization
  | normalizedAreaEntropyValue => exact ⟨areaCalculation, normalization⟩
  | entropyCalculationApplicable => exact calculationRoute
  | selectedMinimalOrExtremalSurface => exact minimal
  | regionEntropyValue => exact entropyValue
  | nonvacuousHolographicRegionEntropy =>
      exact
        context
          |>.established_entropy_exhibits_nonvacuous_holographic_region_entropy
            established
  | establishedHolographicRegionEntropy => exact established

theorem grounded_entropy_exposes_complete_calculation_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable}
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (grounded :
      context.TheoryModelGroundedHolographicRegionEntropyAt
        interpretation theory world model) :
    context.HolographicEntropyCalculationApplicableAt model :=
  context.established_entropy_exposes_complete_calculation_route grounded.1

theorem grounded_entropy_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable}
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (grounded :
      context.TheoryModelGroundedHolographicRegionEntropyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_area_entropy_holds_in_boundary_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable}
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (grounded :
      context.TheoryModelGroundedHolographicRegionEntropyAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (context.entropyTheoryAt theory model) .regionEntropyValue () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (context.entropyWorldAt world model) .regionEntropyValue () := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model .regionEntropyValue () :=
    ⟨context.established_entropy_exposes_selected_semantics grounded.1,
      context.established_entropy_realizes_every_shared_claim
        model grounded.1 .regionEntropyValue⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (context.entropyTheoryAt theory model)
        .regionEntropyValue () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (context.entropyWorldAt world model)
        .regionEntropyValue () modelConclusion grounded.2.2⟩

theorem grounded_entropy_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HolographicRegionEntropyInterpretation
        Theory World Description Regime Region RegionBoundary BulkSurface
          AreaValue EntropyValue Observable)
    {theory : Theory}
    {world : World}
    {model :
      HolographicEntropyModel
        Description Regime Region RegionBoundary BulkSurface AreaValue
          EntropyValue Observable}
    (grounded :
      context.TheoryModelGroundedHolographicRegionEntropyAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (context.entropyTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (context.entropyWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_entropy_exposes_selected_semantics grounded.1,
      context.established_entropy_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact ⟨grounded.2.1.2 claim modelClaim, grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

inductive CounterDescription where
  | boundary
  | bulk
deriving DecidableEq, Repr

inductive CounterRegime where
  | controlled
  | extrapolated
deriving DecidableEq, Repr

inductive CounterSurface where
  | anchored
  | selected
deriving DecidableEq, Repr

inductive CounterEntropyValue where
  | selected
  | extra
deriving DecidableEq, Repr

inductive CounterObservable where
  | boundaryEntropy
  | bulkAreaEntropy
deriving DecidableEq, Repr

/--
The selected boundary and bulk observables share one entropy prediction, but
the bulk description also predicts an extra value that the boundary
description does not.
-/
def selectedMappedAgreementWithoutFullPredictionPreservation :
    HolographicEntropyModel
      CounterDescription CounterRegime Unit Unit Unit Unit
        CounterEntropyValue CounterObservable where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  region := ()
  boundary := ()
  surface := ()
  regime := .controlled
  areaValue := ()
  entropyValue := .selected
  validity := { validAt := fun _ _ => True }
  observableIn := fun _ _ _ => True
  predicts := fun description observable value _ =>
    (description = .boundary ∧
        observable = .boundaryEntropy ∧ value = .selected) ∨
      (description = .bulk ∧ observable = .bulkAreaEntropy)
  translateObservable := fun _ _ observable =>
    match observable with
    | .boundaryEntropy => .bulkAreaEntropy
    | .bulkAreaEntropy => .bulkAreaEntropy
  physicallyDual := fun _ _ _ => True
  boundaryEntropyObservable := fun _ => .boundaryEntropy
  bulkAreaEntropyObservable := fun _ => .bulkAreaEntropy
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => .selected
  entropyFromArea := fun _ => .selected

def selectedMappedAgreementWithoutFullPredictionPreservationIsNonvacuous :
    selectedMappedAgreementWithoutFullPredictionPreservation
      |>.NonvacuousHolographicRegionEntropyAt := by
  exact
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, rfl,
      Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
      trivial, rfl, rfl, rfl, rfl⟩

theorem selected_mapped_entropy_prediction_does_not_imply_full_prediction_preservation :
    (selectedMappedAgreementWithoutFullPredictionPreservation
        |>.DirectSelectedMappedEntropyPredictionAgreementAt) ∧
      ¬(selectedMappedAgreementWithoutFullPredictionPreservation
        |>.toSelectedEntropyDualityContext
        |>.DualityPreservesPredictionsAt
          .boundary .bulk .controlled
            (selectedMappedAgreementWithoutFullPredictionPreservation
              |>.selectedBoundaryEntropySector)) := by
  constructor
  · exact
      selectedMappedAgreementWithoutFullPredictionPreservation
        |>.nonvacuous_entropy_realizes_selected_mapped_prediction_agreement
          selectedMappedAgreementWithoutFullPredictionPreservationIsNonvacuous
  · intro preserves
    have extraPredictionAgreement :=
      preserves trivial .boundaryEntropy rfl trivial .extra
    have bulkExtraPrediction :
        selectedMappedAgreementWithoutFullPredictionPreservation.predicts
          .bulk .bulkAreaEntropy .extra .controlled :=
      Or.inr ⟨rfl, rfl⟩
    have boundaryExtraPrediction :=
      extraPredictionAgreement.mpr bulkExtraPrediction
    rcases boundaryExtraPrediction with boundaryPrediction | bulkPrediction
    · exact CounterEntropyValue.noConfusion boundaryPrediction.2.2
    · exact CounterDescription.noConfusion bulkPrediction.1

def anchoredButNotSelected :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Unit Unit CounterSurface Unit Unit
        Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := ()
  selectedBoundary := ()
  selectedSurface := .selected
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ _ => True }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ _ => True }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun surface _ => surface = .anchored
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ surface _ => surface = .selected
  minimalOrExtremal := fun surface => surface = .selected
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

theorem anchoring_and_codimension_do_not_supply_minimality :
    anchoredButNotSelected.surfaceAnchoredOn .anchored () ∧
      anchoredButNotSelected.codimensionTwo .anchored ∧
      ¬anchoredButNotSelected.surfaceSelectedForRegionAt
        () .anchored .controlled ∧
      ¬anchoredButNotSelected.minimalOrExtremal .anchored := by
  constructor
  · rfl
  constructor
  · trivial
  constructor
  · intro selected
    cases selected
  · intro minimal
    cases minimal

def selectedWithoutEntropyBridge :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Unit Unit Unit Bool Bool Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := ()
  selectedBoundary := ()
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := true
  selectedEntropyValue := true
  validity := { validAt := fun _ _ => True }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ _ => True }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => true
  regionEntropy := fun _ => false
  entropyFromArea := fun area => area

def selectedWithoutEntropyBridgeModel :=
  selectedWithoutEntropyBridge.selectedModel

theorem minimal_anchored_surface_does_not_supply_entropy_dictionary :
    selectedWithoutEntropyBridge.SelectedHolographicRegionSetupAt
        selectedWithoutEntropyBridgeModel ∧
      selectedWithoutEntropyBridgeModel.minimalOrExtremal
        selectedWithoutEntropyBridgeModel.surface ∧
      ¬selectedWithoutEntropyBridge.AreaEntropyBridgeAt
        selectedWithoutEntropyBridgeModel := by
  have setup :
      selectedWithoutEntropyBridge.SelectedHolographicRegionSetupAt
        selectedWithoutEntropyBridgeModel := by
    refine ⟨rfl, ?_⟩
    exact
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, rfl, trivial, trivial⟩
  refine ⟨setup, trivial, ?_⟩
  intro bridge
  have equality := bridge setup trivial
  cases equality

def regimeRestricted :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Unit Unit Unit Unit Unit Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := ()
  selectedBoundary := ()
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ regime => regime = .controlled }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ regime => regime = .controlled }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

def regimeRestrictedModel :=
  regimeRestricted.selectedModel

def regimeRestrictedIsEstablished :
    regimeRestricted.EstablishedHolographicRegionEntropyAt
      regimeRestrictedModel := by
  have setup :
      regimeRestricted.SelectedHolographicRegionSetupAt
        regimeRestrictedModel := by
    refine ⟨rfl, ?_⟩
    exact
      ⟨rfl, rfl, rfl, trivial, trivial, trivial, trivial,
        trivial, trivial, rfl, trivial, trivial⟩
  have route :
      regimeRestricted.HolographicEntropyRouteApplicableAt
        regimeRestrictedModel :=
    ⟨setup, fun _ => trivial, fun _ _ => rfl⟩
  exact regimeRestricted.calculated_area_establishes_region_entropy
    ⟨route, rfl, rfl⟩

theorem established_controlled_regime_does_not_make_bulk_globally_valid :
    regimeRestricted.EstablishedHolographicRegionEntropyAt
        regimeRestrictedModel ∧
      ¬regimeRestricted.validity.GloballyValid .bulk := by
  refine ⟨regimeRestrictedIsEstablished, ?_⟩
  intro global
  have invalid := global .extrapolated
  cases invalid

def equalValuesWithoutRegionMap :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Bool Bool Unit Unit Unit Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := true
  selectedBoundary := true
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ _ => True }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ _ => True }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun region boundary => region = boundary
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

theorem equal_entropy_and_area_values_do_not_supply_region_boundary_map :
    equalValuesWithoutRegionMap.regionEntropy true =
        equalValuesWithoutRegionMap.entropyFromArea
          (equalValuesWithoutRegionMap.surfaceArea ()) ∧
      ¬equalValuesWithoutRegionMap.HolographicRegionSetupAt
        true false () .controlled := by
  refine ⟨rfl, ?_⟩
  intro setup
  cases setup.2.2.2.1

def physicallyDualWithoutObservableDictionary :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Unit Unit Unit Unit Unit Bool where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := ()
  selectedBoundary := ()
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ _ => True }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun first second _ =>
        first = .boundary ∧ second = .bulk }
  boundaryEntropyObservable := fun _ => false
  bulkAreaEntropyObservable := fun _ => true
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

theorem physical_duality_does_not_supply_observable_dictionary :
    physicallyDualWithoutObservableDictionary.duality.physicallyDual
        .boundary .bulk .controlled ∧
      ¬physicallyDualWithoutObservableDictionary.HolographicRegionSetupAt
        () () () .controlled := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro setup
  cases setup.2.2.2.2.2.2.2.2.2.1

def vacuousBridgesWithoutSetup :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Unit Unit Unit Unit Unit Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := ()
  selectedBoundary := ()
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ _ => False }
  duality :=
    { observableIn := fun _ _ _ => False
      predicts := fun _ _ _ _ => False
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ _ => False }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun _ _ => False
  surfaceAnchoredOn := fun _ _ => False
  codimensionTwo := fun _ => False
  surfaceSelectedForRegionAt := fun _ _ _ => False
  minimalOrExtremal := fun _ => False
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

def vacuousEntropyModel :=
  vacuousBridgesWithoutSetup.selectedModel

theorem implication_valued_bridges_without_setup_are_not_applicable :
    vacuousBridgesWithoutSetup.SurfaceSelectionBridgeAt
        vacuousEntropyModel ∧
      vacuousBridgesWithoutSetup.AreaEntropyBridgeAt
        vacuousEntropyModel ∧
      ¬vacuousBridgesWithoutSetup.SelectedHolographicRegionSetupAt
        vacuousEntropyModel ∧
      ¬vacuousBridgesWithoutSetup.HolographicEntropyRouteApplicableAt
        vacuousEntropyModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact setup.2.1
  · intro route
    exact route.1.2.1

theorem implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousBridgesWithoutSetup.SurfaceSelectionBridgeAt
        vacuousEntropyModel ∧
      vacuousBridgesWithoutSetup.AreaEntropyBridgeAt
        vacuousEntropyModel ∧
      ¬vacuousEntropyModel.NonvacuousHolographicRegionEntropyAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro nonvacuous
    exact nonvacuous.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedEntropy :
    HolographicRegionEntropyInterpretation
      TestTheory TestWorld CounterDescription CounterRegime Unit Unit Unit
        Unit Unit Unit where
  theoryUsesEntropyModel := fun _ _ => True
  entropyModelRepresentsWorld := fun _ _ => True
  theoryEntropyClaim := fun _ _ claim =>
    match claim with
    | .establishedHolographicRegionEntropy => False
    | _ => True
  physicalEntropyClaim := fun _ _ _ => True

theorem completed_entropy_does_not_supply_theory_model_grounding :
    regimeRestricted.EstablishedHolographicRegionEntropyAt
        regimeRestrictedModel ∧
      ¬regimeRestricted.TheoryModelGroundingAt
        theoryRejectsEstablishedEntropy .selected .selected
          regimeRestrictedModel := by
  refine ⟨regimeRestrictedIsEstablished, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 .establishedHolographicRegionEntropy
      ⟨rfl, regimeRestrictedIsEstablished⟩
  exact transferred.2

def allHolographicClaimsDeclaredTrue
    {Region : Type}
    {RegionBoundary : Type}
    {BulkSurface : Type}
    {AreaValue : Type}
    {EntropyValue : Type}
    {Observable : Type} :
    HolographicRegionEntropyInterpretation
      TestTheory TestWorld CounterDescription CounterRegime Region
        RegionBoundary BulkSurface AreaValue EntropyValue Observable where
  theoryUsesEntropyModel := fun _ _ => True
  entropyModelRepresentsWorld := fun _ _ => True
  theoryEntropyClaim := fun _ _ _ => True
  physicalEntropyClaim := fun _ _ _ => True

def selectedGroundingWithoutEntropyRoute :
    selectedWithoutEntropyBridge.TheoryModelGroundingAt
      allHolographicClaimsDeclaredTrue .selected .selected
        selectedWithoutEntropyBridgeModel := by
  apply selectedWithoutEntropyBridge.theory_model_inputs_establish_grounding
    allHolographicClaimsDeclaredTrue
  · exact
      (minimal_anchored_surface_does_not_supply_entropy_dictionary).1
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_holographic_route :
    selectedWithoutEntropyBridge.TheoryModelGroundingAt
        allHolographicClaimsDeclaredTrue .selected .selected
          selectedWithoutEntropyBridgeModel ∧
      ¬selectedWithoutEntropyBridge.HolographicEntropyRouteApplicableAt
        selectedWithoutEntropyBridgeModel := by
  exact
    ⟨selectedGroundingWithoutEntropyRoute,
      fun route =>
        (minimal_anchored_surface_does_not_supply_entropy_dictionary).2.2
          route.2.2⟩

theorem boundary_entropy_truth_does_not_reconstruct_holographic_route :
    (vacuousBridgesWithoutSetup.toTheoryModelContext
      allHolographicClaimsDeclaredTrue).trueIn
        (vacuousBridgesWithoutSetup.entropyWorldAt
          TestWorld.selected vacuousEntropyModel)
        .regionEntropyValue () ∧
      ¬vacuousBridgesWithoutSetup.HolographicEntropyRouteApplicableAt
        vacuousEntropyModel := by
  exact ⟨⟨trivial, trivial⟩, fun route => route.1.2.1⟩

theorem theory_and_world_holographic_claims_do_not_reconstruct_route :
    (∀ claim,
      (selectedWithoutEntropyBridge.toTheoryModelContext
        allHolographicClaimsDeclaredTrue).theoryEntails
          (selectedWithoutEntropyBridge.entropyTheoryAt
            TestTheory.selected selectedWithoutEntropyBridgeModel)
          claim () ∧
        (selectedWithoutEntropyBridge.toTheoryModelContext
          allHolographicClaimsDeclaredTrue).trueIn
            (selectedWithoutEntropyBridge.entropyWorldAt
              TestWorld.selected selectedWithoutEntropyBridgeModel)
            claim ()) ∧
      ¬selectedWithoutEntropyBridge.HolographicEntropyRouteApplicableAt
        selectedWithoutEntropyBridgeModel := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact
      (minimal_anchored_surface_does_not_supply_entropy_dictionary).2.2
        route.2.2

def directOutputsAtUnselectedRegion :
    HolographicRegionEntropyContext
      CounterDescription CounterRegime Bool Unit Unit Unit Unit Unit where
  boundaryDescription := .boundary
  bulkDescription := .bulk
  selectedRegion := true
  selectedBoundary := ()
  selectedSurface := ()
  selectedRegime := .controlled
  selectedAreaValue := ()
  selectedEntropyValue := ()
  validity := { validAt := fun _ _ => True }
  duality :=
    { observableIn := fun _ _ _ => True
      predicts := fun _ _ _ _ => True
      translateObservable := fun _ _ observable => observable
      physicallyDual := fun _ _ _ => True }
  boundaryEntropyObservable := fun _ => ()
  bulkAreaEntropyObservable := fun _ => ()
  boundaryOfRegion := fun _ _ => True
  surfaceAnchoredOn := fun _ _ => True
  codimensionTwo := fun _ => True
  surfaceSelectedForRegionAt := fun _ _ _ => True
  minimalOrExtremal := fun _ => True
  surfaceArea := fun _ => ()
  regionEntropy := fun _ => ()
  entropyFromArea := fun _ => ()

def directOutputsOnUnselectedModel :=
  { directOutputsAtUnselectedRegion.selectedModel with region := false }

theorem direct_holographic_outputs_without_selected_setup_cannot_ground :
    directOutputsOnUnselectedModel.NonvacuousHolographicRegionEntropyAt ∧
      ¬directOutputsAtUnselectedRegion.SelectedHolographicRegionSetupAt
        directOutputsOnUnselectedModel ∧
      ¬directOutputsAtUnselectedRegion.TheoryModelGroundingAt
        allHolographicClaimsDeclaredTrue .selected .selected
          directOutputsOnUnselectedModel := by
  have direct :
      directOutputsOnUnselectedModel.NonvacuousHolographicRegionEntropyAt := by
    simp [HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt,
      directOutputsOnUnselectedModel, directOutputsAtUnselectedRegion,
      selectedModel, calculationModelAt]
  have noSetup :
      ¬directOutputsAtUnselectedRegion.SelectedHolographicRegionSetupAt
        directOutputsOnUnselectedModel := by
    intro setup
    have regionEquality := congrArg (fun model => model.region) setup.1
    simp [directOutputsOnUnselectedModel,
      directOutputsAtUnselectedRegion, selectedModel, calculationModelAt]
      at regionEquality
  refine ⟨direct, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (directOutputsAtUnselectedRegion
      |>.theory_model_grounding_exposes_selected_holographic_setup grounding)

theorem
    holographic_entropy_outputs_without_selected_route_do_not_realize_structural_explanation :
    (directOutputsAtUnselectedRegion.toStructuralExplanationContext
        directOutputsOnUnselectedModel).phenomenonObtains
          directOutputsOnUnselectedModel
            (directOutputsOnUnselectedModel.selectedHolographicEntropyPredictionAgreementPhenomenon)
            directOutputsOnUnselectedModel.regime ∧
      ¬(directOutputsAtUnselectedRegion
          |>.HolographicEntropyCalculationApplicableAt
            directOutputsOnUnselectedModel) ∧
        ¬(directOutputsAtUnselectedRegion
          |>.RouteStructuralHolographicEntropyExplanationAt
            directOutputsOnUnselectedModel) := by
  have agreement :
      directOutputsOnUnselectedModel
        |>.SelectedHolographicEntropyPredictionAgreementAt := by
    exact ⟨rfl, trivial, trivial⟩
  have phenomenon :
      (directOutputsAtUnselectedRegion.toStructuralExplanationContext
          directOutputsOnUnselectedModel).phenomenonObtains
            directOutputsOnUnselectedModel
              (directOutputsOnUnselectedModel.selectedHolographicEntropyPredictionAgreementPhenomenon)
              directOutputsOnUnselectedModel.regime :=
    ⟨rfl, rfl, rfl, agreement⟩
  have noCalculation :
      ¬(directOutputsAtUnselectedRegion
          |>.HolographicEntropyCalculationApplicableAt
            directOutputsOnUnselectedModel) := by
    intro calculation
    have selected := calculation.1.1.1
    have regionEquality := congrArg (fun model => model.region) selected
    change false = true at regionEquality
    exact Bool.noConfusion regionEquality
  have noExplanation :
      ¬(directOutputsAtUnselectedRegion
          |>.RouteStructuralHolographicEntropyExplanationAt
            directOutputsOnUnselectedModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noCalculation satisfied.2.2.2
  exact ⟨phenomenon, noCalculation, noExplanation⟩

/-!
The sensitivity audit uses a nonvacuous finite realization of the shared
paper route. The boundary and bulk descriptions are distinct, their native
entropy observables are distinct, and the dictionary translates the selected
boundary observable to the selected bulk observable. Every setup relation,
surface-selection fact, area calculation, and normalization fact holds at the
selected data, and each mutation below falsifies a route-used selected fact.
-/
def selectedHolographicSemanticsContext :
    HolographicRegionEntropyContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  boundaryDescription := false
  bulkDescription := true
  selectedRegion := true
  selectedBoundary := true
  selectedSurface := true
  selectedRegime := true
  selectedAreaValue := true
  selectedEntropyValue := true
  validity := { validAt := fun _ regime => regime = true }
  duality :=
    { observableIn := fun description observable regime =>
        regime = true ∧
          ((description = false ∧ observable = false) ∨
            (description = true ∧ observable = true))
      predicts := fun description observable entropy regime =>
        regime = true ∧ entropy = true ∧
          ((description = false ∧ observable = false) ∨
            (description = true ∧ observable = true))
      translateObservable := fun boundary bulk observable =>
        !boundary && bulk && !observable
      physicallyDual := fun boundary bulk regime =>
        boundary = false ∧ bulk = true ∧ regime = true }
  boundaryEntropyObservable := fun region => !region
  bulkAreaEntropyObservable := fun surface => surface
  boundaryOfRegion := fun region boundary =>
    region = true ∧ boundary = true
  surfaceAnchoredOn := fun surface boundary =>
    surface = true ∧ boundary = true
  codimensionTwo := fun surface => surface = true
  surfaceSelectedForRegionAt := fun region surface regime =>
    region = true ∧ surface = true ∧ regime = true
  minimalOrExtremal := fun surface => surface = true
  surfaceArea := fun surface => surface
  regionEntropy := fun region => region
  entropyFromArea := fun area => area

def selectedHolographicSemanticsModel :=
  selectedHolographicSemanticsContext.selectedModel

def changedBoundaryDescriptionModel :=
  { selectedHolographicSemanticsModel with boundaryDescription := true }

def changedBulkDescriptionModel :=
  { selectedHolographicSemanticsModel with bulkDescription := false }

def changedRegionModel :=
  { selectedHolographicSemanticsModel with region := false }

def changedBoundaryModel :=
  { selectedHolographicSemanticsModel with boundary := false }

def changedSurfaceModel :=
  { selectedHolographicSemanticsModel with surface := false }

def changedRegimeModel :=
  { selectedHolographicSemanticsModel with regime := false }

def changedAreaValueModel :=
  { selectedHolographicSemanticsModel with areaValue := false }

def changedEntropyValueModel :=
  { selectedHolographicSemanticsModel with entropyValue := false }

def changedValidityModel :=
  { selectedHolographicSemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedObservableInModel :=
  { selectedHolographicSemanticsModel with
      observableIn := fun _ _ _ => False }

def changedPredictionModel :=
  { selectedHolographicSemanticsModel with
      predicts := fun _ _ _ _ => False }

def changedObservableTranslationModel :=
  { selectedHolographicSemanticsModel with
      translateObservable := fun _ _ _ => false }

def changedPhysicalDualityModel :=
  { selectedHolographicSemanticsModel with
      physicallyDual := fun _ _ _ => False }

def changedBoundaryEntropyObservableModel :=
  { selectedHolographicSemanticsModel with
      boundaryEntropyObservable := fun _ => true }

def changedBulkAreaEntropyObservableModel :=
  { selectedHolographicSemanticsModel with
      bulkAreaEntropyObservable := fun _ => false }

def changedBoundaryOfRegionModel :=
  { selectedHolographicSemanticsModel with
      boundaryOfRegion := fun _ _ => False }

def changedSurfaceAnchoringModel :=
  { selectedHolographicSemanticsModel with
      surfaceAnchoredOn := fun _ _ => False }

def changedCodimensionModel :=
  { selectedHolographicSemanticsModel with
      codimensionTwo := fun _ => False }

def changedSurfaceSelectionModel :=
  { selectedHolographicSemanticsModel with
      surfaceSelectedForRegionAt := fun _ _ _ => False }

def changedMinimalityModel :=
  { selectedHolographicSemanticsModel with
      minimalOrExtremal := fun _ => False }

def changedSurfaceAreaModel :=
  { selectedHolographicSemanticsModel with
      surfaceArea := fun _ => false }

def changedRegionEntropyModel :=
  { selectedHolographicSemanticsModel with
      regionEntropy := fun _ => false }

def changedEntropyFromAreaModel :=
  { selectedHolographicSemanticsModel with
      entropyFromArea := fun _ => false }

theorem selected_semantics_model_has_nonvacuous_holographic_region_entropy_route :
    (selectedHolographicSemanticsContext
      |>.EstablishedHolographicRegionEntropyAt
        selectedHolographicSemanticsModel) ∧
      selectedHolographicSemanticsModel.boundaryDescription ≠
        selectedHolographicSemanticsModel.bulkDescription ∧
      selectedHolographicSemanticsModel.boundaryEntropyObservable
          selectedHolographicSemanticsModel.region ≠
        selectedHolographicSemanticsModel.bulkAreaEntropyObservable
          selectedHolographicSemanticsModel.surface := by
  simp [EstablishedHolographicRegionEntropyAt,
    SelectedHolographicRegionSetupAt,
    SelectedHolographicRegionEntropySemanticsAt,
    HolographicRegionDataSetupAt,
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt,
    selectedHolographicSemanticsModel, selectedHolographicSemanticsContext,
    selectedModel, calculationModelAt]

theorem
    selected_semantics_model_realizes_structural_holographic_entropy_explanation :
    selectedHolographicSemanticsContext
      |>.RouteStructuralHolographicEntropyExplanationAt
        selectedHolographicSemanticsModel := by
  apply
    selectedHolographicSemanticsContext
      |>.applicable_calculation_realizes_structural_holographic_entropy_explanation
  exact
    selectedHolographicSemanticsContext
      |>.established_entropy_exposes_complete_calculation_route
        selected_semantics_model_has_nonvacuous_holographic_region_entropy_route.1

/--
The completed entropy route and ordinary explanation do not manufacture
paper provenance when the selected source relation is false.
-/
theorem
    completed_entropy_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    (selectedHolographicSemanticsContext
      |>.RouteStructuralHolographicEntropyExplanationAt
        selectedHolographicSemanticsModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.RouteSourceStructuralHolographicEntropyExplanationAt
          selectedHolographicSemanticsModel ()
            (fun _derivation : Unit => False)) := by
  refine
    ⟨selected_semantics_model_realizes_structural_holographic_entropy_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    selectedHolographicSemanticsContext
      |>.source_structural_holographic_entropy_explanation_exposes_derivation
        selectedHolographicSemanticsModel sourceExplanation

theorem selected_semantics_model_exhibits_nonvacuous_holographic_region_entropy :
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
      selectedHolographicSemanticsModel := by
  simp [HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt,
    selectedHolographicSemanticsModel, selectedHolographicSemanticsContext,
    selectedModel, calculationModelAt]

theorem all_eight_selected_holographic_indices_directly_change_nonvacuous_entropy :
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        selectedHolographicSemanticsModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBoundaryDescriptionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBulkDescriptionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedRegionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBoundaryModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedSurfaceModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedRegimeModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedAreaValueModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedEntropyValueModel := by
  simp [HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt,
    selectedHolographicSemanticsModel,
    changedBoundaryDescriptionModel, changedBulkDescriptionModel,
    changedRegionModel, changedBoundaryModel, changedSurfaceModel,
    changedRegimeModel, changedAreaValueModel, changedEntropyValueModel,
    selectedHolographicSemanticsContext, selectedModel, calculationModelAt]

theorem all_fifteen_holographic_maps_and_relations_directly_change_nonvacuous_entropy :
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        selectedHolographicSemanticsModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedValidityModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedObservableInModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedPredictionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedObservableTranslationModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedPhysicalDualityModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBoundaryEntropyObservableModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBulkAreaEntropyObservableModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedBoundaryOfRegionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedSurfaceAnchoringModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedCodimensionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedSurfaceSelectionModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedMinimalityModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedSurfaceAreaModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedRegionEntropyModel ∧
      ¬HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
        changedEntropyFromAreaModel := by
  simp [HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt,
    selectedHolographicSemanticsModel, changedValidityModel,
    changedObservableInModel, changedPredictionModel,
    changedObservableTranslationModel, changedPhysicalDualityModel,
    changedBoundaryEntropyObservableModel,
    changedBulkAreaEntropyObservableModel, changedBoundaryOfRegionModel,
    changedSurfaceAnchoringModel, changedCodimensionModel,
    changedSurfaceSelectionModel, changedMinimalityModel,
    changedSurfaceAreaModel, changedRegionEntropyModel,
    changedEntropyFromAreaModel, selectedHolographicSemanticsContext,
    selectedModel, calculationModelAt]

theorem all_eight_selected_holographic_indices_are_semantically_active :
    let selected := selectedHolographicSemanticsModel
    selected.physicallyDual selected.boundaryDescription
        selected.bulkDescription selected.regime ∧
      ¬changedBoundaryDescriptionModel.physicallyDual
        changedBoundaryDescriptionModel.boundaryDescription
          changedBoundaryDescriptionModel.bulkDescription
            changedBoundaryDescriptionModel.regime ∧
      selected.physicallyDual selected.boundaryDescription
        selected.bulkDescription selected.regime ∧
      ¬changedBulkDescriptionModel.physicallyDual
        changedBulkDescriptionModel.boundaryDescription
          changedBulkDescriptionModel.bulkDescription
            changedBulkDescriptionModel.regime ∧
      selected.boundaryOfRegion selected.region selected.boundary ∧
      ¬changedRegionModel.boundaryOfRegion
        changedRegionModel.region changedRegionModel.boundary ∧
      selected.boundaryOfRegion selected.region selected.boundary ∧
      ¬changedBoundaryModel.boundaryOfRegion
        changedBoundaryModel.region changedBoundaryModel.boundary ∧
      selected.codimensionTwo selected.surface ∧
      ¬changedSurfaceModel.codimensionTwo changedSurfaceModel.surface ∧
      selected.validity.validAt selected.boundaryDescription selected.regime ∧
      ¬changedRegimeModel.validity.validAt
        changedRegimeModel.boundaryDescription changedRegimeModel.regime ∧
      selected.surfaceArea selected.surface = selected.areaValue ∧
      changedAreaValueModel.surfaceArea changedAreaValueModel.surface ≠
        changedAreaValueModel.areaValue ∧
      selected.entropyFromArea selected.areaValue = selected.entropyValue ∧
      changedEntropyValueModel.entropyFromArea
          changedEntropyValueModel.areaValue ≠
        changedEntropyValueModel.entropyValue := by
  dsimp
  simp [selectedHolographicSemanticsModel,
    changedBoundaryDescriptionModel, changedBulkDescriptionModel,
    changedRegionModel, changedBoundaryModel, changedSurfaceModel,
    changedRegimeModel, changedAreaValueModel, changedEntropyValueModel,
    selectedHolographicSemanticsContext, selectedModel, calculationModelAt]

theorem all_fifteen_holographic_maps_and_relations_change_selected_route_semantics :
    let selected := selectedHolographicSemanticsModel
    selected.validity.validAt false true ∧
      ¬changedValidityModel.validity.validAt false true ∧
      selected.observableIn false false true ∧
      ¬changedObservableInModel.observableIn false false true ∧
      selected.predicts false false true true ∧
      ¬changedPredictionModel.predicts false false true true ∧
      selected.translateObservable false true false = true ∧
      changedObservableTranslationModel.translateObservable
          false true false = false ∧
      selected.physicallyDual false true true ∧
      ¬changedPhysicalDualityModel.physicallyDual false true true ∧
      selected.boundaryEntropyObservable true = false ∧
      changedBoundaryEntropyObservableModel.boundaryEntropyObservable
          true = true ∧
      selected.bulkAreaEntropyObservable true = true ∧
      changedBulkAreaEntropyObservableModel.bulkAreaEntropyObservable
          true = false ∧
      selected.boundaryOfRegion true true ∧
      ¬changedBoundaryOfRegionModel.boundaryOfRegion true true ∧
      selected.surfaceAnchoredOn true true ∧
      ¬changedSurfaceAnchoringModel.surfaceAnchoredOn true true ∧
      selected.codimensionTwo true ∧
      ¬changedCodimensionModel.codimensionTwo true ∧
      selected.surfaceSelectedForRegionAt true true true ∧
      ¬changedSurfaceSelectionModel.surfaceSelectedForRegionAt
        true true true ∧
      selected.minimalOrExtremal true ∧
      ¬changedMinimalityModel.minimalOrExtremal true ∧
      selected.surfaceArea true = true ∧
      changedSurfaceAreaModel.surfaceArea true = false ∧
      selected.regionEntropy true = true ∧
      changedRegionEntropyModel.regionEntropy true = false ∧
      selected.entropyFromArea true = true ∧
      changedEntropyFromAreaModel.entropyFromArea true = false := by
  dsimp
  simp [selectedHolographicSemanticsModel, changedValidityModel,
    changedObservableInModel, changedPredictionModel,
    changedObservableTranslationModel, changedPhysicalDualityModel,
    changedBoundaryEntropyObservableModel,
    changedBulkAreaEntropyObservableModel, changedBoundaryOfRegionModel,
    changedSurfaceAnchoringModel, changedCodimensionModel,
    changedSurfaceSelectionModel, changedMinimalityModel,
    changedSurfaceAreaModel, changedRegionEntropyModel,
    changedEntropyFromAreaModel, selectedHolographicSemanticsContext,
    selectedModel, calculationModelAt]

theorem selected_holographic_indices_maps_and_relations_are_not_semantically_inert :
    (¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBoundaryDescriptionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBulkDescriptionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedRegionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBoundaryModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedSurfaceModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedRegimeModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedAreaValueModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedEntropyValueModel)) ∧
    (¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt changedValidityModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedObservableInModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedPredictionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedObservableTranslationModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedPhysicalDualityModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBoundaryEntropyObservableModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBulkAreaEntropyObservableModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedBoundaryOfRegionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedSurfaceAnchoringModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedCodimensionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedSurfaceSelectionModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedMinimalityModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedSurfaceAreaModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedRegionEntropyModel) ∧
      ¬(selectedHolographicSemanticsContext
        |>.SelectedHolographicRegionEntropySemanticsAt
          changedEntropyFromAreaModel)) := by
  constructor
  · constructor
    · intro equality
      have h := congrArg (fun model => model.boundaryDescription) equality
      simp [selectedHolographicSemanticsModel,
        changedBoundaryDescriptionModel,
        selectedHolographicSemanticsContext, calculationModelAt] at h
    · constructor
      · intro equality
        have h := congrArg (fun model => model.bulkDescription) equality
        simp [selectedHolographicSemanticsModel, changedBulkDescriptionModel,
          selectedHolographicSemanticsContext,
          calculationModelAt] at h
      · constructor
        · intro equality
          have h := congrArg (fun model => model.region) equality
          simp [selectedHolographicSemanticsModel, changedRegionModel,
            selectedHolographicSemanticsContext,
            calculationModelAt] at h
        · constructor
          · intro equality
            have h := congrArg (fun model => model.boundary) equality
            simp [selectedHolographicSemanticsModel, changedBoundaryModel,
              selectedHolographicSemanticsContext,
              calculationModelAt] at h
          · constructor
            · intro equality
              have h := congrArg (fun model => model.surface) equality
              simp [selectedHolographicSemanticsModel, changedSurfaceModel,
                selectedHolographicSemanticsContext,
                calculationModelAt] at h
            · constructor
              · intro equality
                have h := congrArg (fun model => model.regime) equality
                simp [selectedHolographicSemanticsModel, changedRegimeModel,
                  selectedHolographicSemanticsContext,
                  calculationModelAt] at h
              · constructor
                · intro equality
                  have h := congrArg (fun model => model.areaValue) equality
                  simp [selectedHolographicSemanticsModel,
                    changedAreaValueModel,
                    selectedHolographicSemanticsContext,
                    calculationModelAt] at h
                · intro equality
                  have h := congrArg (fun model => model.entropyValue) equality
                  simp [selectedHolographicSemanticsModel,
                    changedEntropyValueModel,
                    selectedHolographicSemanticsContext,
                    calculationModelAt] at h
  · constructor
    · intro retained
      have h := congrArg
        (fun model => model.validity.validAt false true) retained
      simp [selectedHolographicSemanticsModel, changedValidityModel,
        selectedHolographicSemanticsContext, calculationModelAt] at h
    · constructor
      · intro retained
        have h := congrArg
          (fun model => model.observableIn false false true) retained
        simp [selectedHolographicSemanticsModel, changedObservableInModel,
          selectedHolographicSemanticsContext, calculationModelAt] at h
      · constructor
        · intro retained
          have h := congrArg
            (fun model => model.predicts false false true true) retained
          simp [selectedHolographicSemanticsModel, changedPredictionModel,
            selectedHolographicSemanticsContext,
            calculationModelAt] at h
        · constructor
          · intro retained
            have h := congrArg
              (fun model => model.translateObservable false true false)
              retained
            simp [selectedHolographicSemanticsModel,
              changedObservableTranslationModel,
              selectedHolographicSemanticsContext,
              calculationModelAt] at h
          · constructor
            · intro retained
              have h := congrArg
                (fun model => model.physicallyDual false true true) retained
              simp [selectedHolographicSemanticsModel,
                changedPhysicalDualityModel,
                selectedHolographicSemanticsContext,
                calculationModelAt] at h
            · constructor
              · intro retained
                have h := congrArg
                  (fun model => model.boundaryEntropyObservable true)
                  retained
                simp [selectedHolographicSemanticsModel,
                  changedBoundaryEntropyObservableModel,
                  selectedHolographicSemanticsContext,
                  calculationModelAt] at h
              · constructor
                · intro retained
                  have h := congrArg
                    (fun model => model.bulkAreaEntropyObservable true)
                    retained
                  simp [selectedHolographicSemanticsModel,
                    changedBulkAreaEntropyObservableModel,
                    selectedHolographicSemanticsContext,
                    calculationModelAt] at h
                · constructor
                  · intro retained
                    have h := congrArg
                      (fun model => model.boundaryOfRegion true true)
                      retained
                    simp [selectedHolographicSemanticsModel,
                      changedBoundaryOfRegionModel,
                      selectedHolographicSemanticsContext,
                      calculationModelAt] at h
                  · constructor
                    · intro retained
                      have h := congrArg
                        (fun model => model.surfaceAnchoredOn true true)
                        retained
                      simp [selectedHolographicSemanticsModel,
                        changedSurfaceAnchoringModel,
                        selectedHolographicSemanticsContext,
                        calculationModelAt] at h
                    · constructor
                      · intro retained
                        have h := congrArg
                          (fun model => model.codimensionTwo true) retained
                        simp [selectedHolographicSemanticsModel,
                          changedCodimensionModel,
                          selectedHolographicSemanticsContext,
                          calculationModelAt] at h
                      · constructor
                        · intro retained
                          have h := congrArg
                            (fun model =>
                              model.surfaceSelectedForRegionAt
                                true true true) retained
                          simp [selectedHolographicSemanticsModel,
                            changedSurfaceSelectionModel,
                            selectedHolographicSemanticsContext,
                            calculationModelAt] at h
                        · constructor
                          · intro retained
                            have h := congrArg
                              (fun model => model.minimalOrExtremal true)
                              retained
                            simp [selectedHolographicSemanticsModel,
                              changedMinimalityModel,
                              selectedHolographicSemanticsContext,
                              calculationModelAt] at h
                          · constructor
                            · intro retained
                              have h := congrArg
                                (fun model => model.surfaceArea true) retained
                              simp [selectedHolographicSemanticsModel,
                                changedSurfaceAreaModel,
                                selectedHolographicSemanticsContext,
                                calculationModelAt] at h
                            · constructor
                              · intro retained
                                have h := congrArg
                                  (fun model => model.regionEntropy true)
                                  retained
                                simp [selectedHolographicSemanticsModel,
                                  changedRegionEntropyModel,
                                  selectedHolographicSemanticsContext,
                                  calculationModelAt] at h
                              · intro retained
                                have h := congrArg
                                  (fun model => model.entropyFromArea true)
                                  retained
                                simp [selectedHolographicSemanticsModel,
                                  changedEntropyFromAreaModel,
                                  selectedHolographicSemanticsContext,
                                  calculationModelAt] at h

inductive PhysicalHolographicRegionEntropySource where
  | ryuTakayanagi2006AdS3Interval
  | lewkowyczMaldacena2013ReplicaEinsteinGravity
deriving DecidableEq, Repr

structure PhysicalHolographicRegionEntropyReadout where
  source : PhysicalHolographicRegionEntropySource
  boundaryDimension : Nat
  bulkDimension : Nat
  surfaceCodimension : Nat
  regionBoundaryComponents : Nat
  adsRadius : Real
  newtonConstant : Real
  centralCharge : Real
  intervalLength : Real
  ultravioletCutoff : Real
  selectedSurfaceArea : Real
  selectedRegionEntropy : Real
  integerReplicaIndex : Nat
  replicaTracePowerNumerator : Nat
  replicaTracePowerDenominator : Nat
  firstNormalExtrinsicCurvatureTrace : Int
  secondNormalExtrinsicCurvatureTrace : Int
  anchoredSurfaceSelected : Bool
  minimalOrExtremalSurfaceEstablished : Bool
  normalizedDensityMatrixPrepared : Bool
  integerReplicaGeometryConstructed : Bool
  replicaSymmetryAssumed : Bool
  analyticContinuationAssumed : Bool
  universalAnalyticContinuationProved : Bool
  fullTimeDependentPrescriptionEstablished : Bool
  higherDerivativePrescriptionEstablished : Bool
  regionEntropyDerivedWithoutSourceLocalBridge : Bool

noncomputable def physicalRyuTakayanagi2006AdS3Interval :
    PhysicalHolographicRegionEntropyReadout where
  source := .ryuTakayanagi2006AdS3Interval
  boundaryDimension := 2
  bulkDimension := 3
  surfaceCodimension := 2
  regionBoundaryComponents := 2
  adsRadius := 4
  newtonConstant := 1
  centralCharge := 6
  intervalLength := Real.exp 3
  ultravioletCutoff := 1
  selectedSurfaceArea := 24
  selectedRegionEntropy := 6
  integerReplicaIndex := 0
  replicaTracePowerNumerator := 0
  replicaTracePowerDenominator := 1
  firstNormalExtrinsicCurvatureTrace := 0
  secondNormalExtrinsicCurvatureTrace := 0
  anchoredSurfaceSelected := true
  minimalOrExtremalSurfaceEstablished := true
  normalizedDensityMatrixPrepared := false
  integerReplicaGeometryConstructed := false
  replicaSymmetryAssumed := false
  analyticContinuationAssumed := false
  universalAnalyticContinuationProved := false
  fullTimeDependentPrescriptionEstablished := false
  higherDerivativePrescriptionEstablished := false
  regionEntropyDerivedWithoutSourceLocalBridge := false

noncomputable def physicalLewkowyczMaldacena2013ReplicaSurface :
    PhysicalHolographicRegionEntropyReadout where
  source := .lewkowyczMaldacena2013ReplicaEinsteinGravity
  boundaryDimension := 4
  bulkDimension := 5
  surfaceCodimension := 2
  regionBoundaryComponents := 2
  adsRadius := 1
  newtonConstant := 1
  centralCharge := 0
  intervalLength := 0
  ultravioletCutoff := 1
  selectedSurfaceArea := 20
  selectedRegionEntropy := 5
  integerReplicaIndex := 2
  replicaTracePowerNumerator := 1
  replicaTracePowerDenominator := 2
  firstNormalExtrinsicCurvatureTrace := 0
  secondNormalExtrinsicCurvatureTrace := 0
  anchoredSurfaceSelected := true
  minimalOrExtremalSurfaceEstablished := true
  normalizedDensityMatrixPrepared := true
  integerReplicaGeometryConstructed := true
  replicaSymmetryAssumed := true
  analyticContinuationAssumed := true
  universalAnalyticContinuationProved := false
  fullTimeDependentPrescriptionEstablished := false
  higherDerivativePrescriptionEstablished := false
  regionEntropyDerivedWithoutSourceLocalBridge := false

def PhysicalRyuTakayanagiAdS3IntervalAt
    (readout : PhysicalHolographicRegionEntropyReadout) : Prop :=
  readout.source = .ryuTakayanagi2006AdS3Interval ∧
    readout.boundaryDimension = 2 ∧
      readout.bulkDimension = 3 ∧
        readout.surfaceCodimension = 2 ∧
          readout.regionBoundaryComponents = 2 ∧
            readout.newtonConstant > 0 ∧
              readout.ultravioletCutoff > 0 ∧
                readout.intervalLength > readout.ultravioletCutoff ∧
                  readout.centralCharge =
                      3 * readout.adsRadius /
                        (2 * readout.newtonConstant) ∧
                    readout.selectedRegionEntropy =
                        readout.centralCharge / 3 *
                          Real.log
                            (readout.intervalLength /
                              readout.ultravioletCutoff) ∧
                      readout.selectedSurfaceArea =
                          4 * readout.newtonConstant *
                            readout.selectedRegionEntropy ∧
                        readout.anchoredSurfaceSelected = true ∧
                          readout.minimalOrExtremalSurfaceEstablished = true ∧
                            readout.fullTimeDependentPrescriptionEstablished =
                                false ∧
                              readout.regionEntropyDerivedWithoutSourceLocalBridge =
                                false

def PhysicalLewkowyczMaldacenaReplicaSurfaceAt
    (readout : PhysicalHolographicRegionEntropyReadout) : Prop :=
  readout.source = .lewkowyczMaldacena2013ReplicaEinsteinGravity ∧
    readout.boundaryDimension = 4 ∧
      readout.bulkDimension = 5 ∧
        readout.surfaceCodimension = 2 ∧
          readout.newtonConstant > 0 ∧
            readout.integerReplicaIndex = 2 ∧
              readout.replicaTracePowerNumerator > 0 ∧
                readout.replicaTracePowerDenominator > 0 ∧
                  readout.normalizedDensityMatrixPrepared = true ∧
                    readout.integerReplicaGeometryConstructed = true ∧
                      readout.replicaSymmetryAssumed = true ∧
                        readout.analyticContinuationAssumed = true ∧
                          readout.firstNormalExtrinsicCurvatureTrace = 0 ∧
                            readout.secondNormalExtrinsicCurvatureTrace = 0 ∧
                              readout.minimalOrExtremalSurfaceEstablished =
                                  true ∧
                                readout.selectedSurfaceArea =
                                    4 * readout.newtonConstant *
                                      readout.selectedRegionEntropy ∧
                                  readout.universalAnalyticContinuationProved =
                                      false ∧
                                    readout.fullTimeDependentPrescriptionEstablished =
                                        false ∧
                                      readout.higherDerivativePrescriptionEstablished =
                                        false

theorem physical_ryu_takayanagi_ads3_interval_is_nonvacuous :
    PhysicalRyuTakayanagiAdS3IntervalAt
      physicalRyuTakayanagi2006AdS3Interval := by
  norm_num [PhysicalRyuTakayanagiAdS3IntervalAt,
    physicalRyuTakayanagi2006AdS3Interval, Real.one_lt_exp_iff]
  exact ⟨rfl, (by norm_num : (6 : Real) = 2 * 3)⟩

theorem physical_lewkowycz_maldacena_replica_surface_is_nonvacuous :
    PhysicalLewkowyczMaldacenaReplicaSurfaceAt
      physicalLewkowyczMaldacena2013ReplicaSurface := by
  norm_num [PhysicalLewkowyczMaldacenaReplicaSurfaceAt,
    physicalLewkowyczMaldacena2013ReplicaSurface]

noncomputable def physicalRTWrongBrownHenneauxCentralCharge :
    PhysicalHolographicRegionEntropyReadout :=
  { physicalRyuTakayanagi2006AdS3Interval with centralCharge := 3 }

noncomputable def physicalRTWrongAreaNormalization :
    PhysicalHolographicRegionEntropyReadout :=
  { physicalRyuTakayanagi2006AdS3Interval with selectedSurfaceArea := 12 }

noncomputable def physicalLMReplicaWithoutContinuation :
    PhysicalHolographicRegionEntropyReadout :=
  { physicalLewkowyczMaldacena2013ReplicaSurface with
    analyticContinuationAssumed := false }

noncomputable def physicalLMReplicaWithNonzeroExtrinsicCurvature :
    PhysicalHolographicRegionEntropyReadout :=
  { physicalLewkowyczMaldacena2013ReplicaSurface with
    firstNormalExtrinsicCurvatureTrace := 1 }

noncomputable def physicalLMUniversalContinuationOverclaim :
    PhysicalHolographicRegionEntropyReadout :=
  { physicalLewkowyczMaldacena2013ReplicaSurface with
    universalAnalyticContinuationProved := true }

theorem physical_holographic_entropies_reject_wrong_area_replica_and_scope_data :
    ¬PhysicalRyuTakayanagiAdS3IntervalAt
        physicalRTWrongBrownHenneauxCentralCharge ∧
      ¬PhysicalRyuTakayanagiAdS3IntervalAt
        physicalRTWrongAreaNormalization ∧
        ¬PhysicalLewkowyczMaldacenaReplicaSurfaceAt
          physicalLMReplicaWithoutContinuation ∧
          ¬PhysicalLewkowyczMaldacenaReplicaSurfaceAt
            physicalLMReplicaWithNonzeroExtrinsicCurvature ∧
            ¬PhysicalLewkowyczMaldacenaReplicaSurfaceAt
              physicalLMUniversalContinuationOverclaim := by
  norm_num [PhysicalRyuTakayanagiAdS3IntervalAt,
    PhysicalLewkowyczMaldacenaReplicaSurfaceAt,
    physicalRTWrongBrownHenneauxCentralCharge,
    physicalRTWrongAreaNormalization,
    physicalLMReplicaWithoutContinuation,
    physicalLMReplicaWithNonzeroExtrinsicCurvature,
    physicalLMUniversalContinuationOverclaim,
    physicalRyuTakayanagi2006AdS3Interval,
    physicalLewkowyczMaldacena2013ReplicaSurface,
    Real.one_lt_exp_iff]

theorem
    holographic_entropies_distinguish_ads3_interval_logs_replica_assumptions_and_einstein_surfaces :
    PhysicalRyuTakayanagiAdS3IntervalAt
        physicalRyuTakayanagi2006AdS3Interval ∧
      PhysicalLewkowyczMaldacenaReplicaSurfaceAt
        physicalLewkowyczMaldacena2013ReplicaSurface ∧
        physicalRyuTakayanagi2006AdS3Interval.centralCharge = 6 ∧
          physicalRyuTakayanagi2006AdS3Interval.selectedRegionEntropy =
              6 ∧
            physicalLewkowyczMaldacena2013ReplicaSurface.integerReplicaIndex =
                2 ∧
              physicalLewkowyczMaldacena2013ReplicaSurface.selectedRegionEntropy =
                  5 ∧
                ¬PhysicalRyuTakayanagiAdS3IntervalAt
                  physicalRTWrongAreaNormalization ∧
                  ¬PhysicalLewkowyczMaldacenaReplicaSurfaceAt
                    physicalLMReplicaWithoutContinuation ∧
                    ¬PhysicalLewkowyczMaldacenaReplicaSurfaceAt
                      physicalLMUniversalContinuationOverclaim := by
  norm_num [PhysicalRyuTakayanagiAdS3IntervalAt,
    PhysicalLewkowyczMaldacenaReplicaSurfaceAt,
    physicalRTWrongAreaNormalization,
    physicalLMReplicaWithoutContinuation,
    physicalLMUniversalContinuationOverclaim,
    physicalRyuTakayanagi2006AdS3Interval,
    physicalLewkowyczMaldacena2013ReplicaSurface,
    Real.one_lt_exp_iff]
  exact ⟨rfl, (by norm_num : (6 : Real) = 2 * 3)⟩

end Countermodels

end HolographicRegionEntropyContext

end PhysicsLogic.Framework
