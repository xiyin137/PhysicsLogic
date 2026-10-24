import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Coarse-Grained Scaling

Kadanoff's cell construction and the dynamic renormalization group of
Forster, Nelson, and Stephen independently use the same narrow inference:
a controlled elimination of short-distance variables is followed by a
rescaling, and a paper-local calculation identifies the predictions of the
resulting description with transformed predictions of the original one.

The proof-free shared model retains all six selected data components and all
ten map or relation families used by this inference. Theory/model/world
grounding consumes the exact controlled and inhabited setup but no
prediction-scaling output or bridge; a final result combines that certificate
with the separately completed technical calculation.

The neutral shared route does not require a block spin, a momentum shell, a
fixed point, a critical exponent, or a hydrodynamic mode. Separate governed
source-valued witnesses preserve Kadanoff's cell assumptions and the
Forster-Nelson-Stephen transverse stochastic-fluid formulas without adding
either paper's specialized physics to the common inference.
It also distinguishes the scaling calculation from the theory using it and
the physical system it represents. The complete shared route transfers only
through explicit paper-local interpretation bridges. This does not identify
coarse-graining with a literal physical elimination process: theory and world
claims state that the selected controlled calculation is applicable to, and
sound for, the represented physical system.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uMicro uReduced uEffective uScale uRegime uObservable uValue
  uTheory uWorld uDerivation

/--
Proof-free data selected by one controlled coarse-graining argument.

Besides the original, reduced, and rescaled descriptions, scale, regime, and
observable sector, the model retains all ten map and relation families used
by the shared route. It stores no proof that either transformation is
controlled or that any prediction equivalence holds.
-/
structure CoarseGrainedScalingModel
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  microscopicDescription : Microdescription
  reducedDescription : ReducedDescription
  effectiveDescription : EffectiveDescription
  scale : Scale
  regime : Regime
  sector : Observable → Prop
  coarseGrain : Scale → Microdescription → ReducedDescription
  rescaleDescription : Scale → ReducedDescription → EffectiveDescription
  rescaleObservable : Scale → Observable → Observable
  rescaleValue : Scale → Value → Value
  microscopicPredicts : Microdescription → Observable → Value → Prop
  effectivePredicts : EffectiveDescription → Observable → Value → Prop
  regimeSelected : Regime → Prop
  observableIn : Observable → Regime → Prop
  coarseGrainingControlledAt :
    Microdescription → Scale → Regime → Prop
  rescalingControlledAt :
    ReducedDescription → Scale → Regime → Prop

/--
Proof-free ordinary structure for one coarse-grained scale-matching argument.
It retains the exact selected model, but no paper-local derivation or
prediction-matching conclusion.
-/
structure CoarseGrainedScalingConstraint
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  model :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value

/--
Source-sensitive refinement pairing the exact ordinary scaling constraint with
one typed paper-local derivation and its proposition-valued realization
relation.
-/
structure CoarseGrainedScalingSourceConstraint
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Derivation : Type uDerivation) where
  scalingConstraint :
    CoarseGrainedScalingConstraint
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The selected-sector prediction-matching phenomenon, separated from the
controlled transformation and paper-local derivation that explain it.
-/
structure SelectedSectorScaleMatchingPhenomenon
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  model :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value

namespace CoarseGrainedScalingModel

variable
  {Microdescription : Type uMicro}
  {ReducedDescription : Type uReduced}
  {EffectiveDescription : Type uEffective}
  {Scale : Type uScale}
  {Regime : Type uRegime}
  {Observable : Type uObservable}
  {Value : Type uValue}

/-- The stored descriptions are the outputs of one controlled two-step map. -/
def SelectedTransformationContentAt
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  model.coarseGrain model.scale model.microscopicDescription =
      model.reducedDescription ∧
    model.rescaleDescription model.scale model.reducedDescription =
        model.effectiveDescription ∧
      model.regimeSelected model.regime ∧
        model.coarseGrainingControlledAt
            model.microscopicDescription model.scale model.regime ∧
          model.rescalingControlledAt
            model.reducedDescription model.scale model.regime

/--
The selected sector is inhabited, and every observable in it realizes the
reexpressed prediction law. Inhabitation prevents an empty sector from making
the universal scaling statement vacuous.
-/
def SelectedSectorScalingContentAt
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  (∃ observable, model.sector observable) ∧
    ∀ observable,
      model.sector observable →
        model.observableIn observable model.regime ∧
          ∀ value,
            model.effectivePredicts model.effectiveDescription
                (model.rescaleObservable model.scale observable)
                (model.rescaleValue model.scale value) ↔
              model.microscopicPredicts
                model.microscopicDescription observable value

/--
The selected route is nonvacuous when its two transformations are the stored
ones, both are controlled, and an inhabited observable sector satisfies the
paper-local prediction-scaling relation.
-/
def NonvacuousControlledSectorScalingAt
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  model.SelectedTransformationContentAt ∧
    model.SelectedSectorScalingContentAt

end CoarseGrainedScalingModel

/-- The theory using a scaling model is distinct from that model. -/
structure CoarseGrainedScalingTheory
    (Theory : Type uTheory)
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  theory : Theory
  model :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value

/-- The represented physical system is distinct from model and theory. -/
structure CoarseGrainedScalingWorld
    (World : Type uWorld)
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  world : World
  model :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value

/-- The complete shared claim vocabulary for one selected scaling model. -/
inductive CoarseGrainedScalingClaim where
  | selectedCoarseGrainedScalingSemantics
  | selectedControlledScalingSetup
  | selectedRegime
  | coarseGrainingControlled
  | rescalingControlled
  | scalingBridge
  | selectedSectorPredictionScaling
  | nonvacuousControlledSectorScaling
  | establishedSectorScaling
deriving DecidableEq, Repr

/--
Paper-local interpretation of a selected scaling model.

Theory use, representation of a physical system, and interpretation of the
prediction-scaling claim are independent proposition-valued relations.
-/
structure CoarseGrainedScalingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Microdescription : Type uMicro)
    (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective)
    (Scale : Type uScale)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  theoryUsesScalingModel :
    Theory →
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value →
      Prop
  scalingModelRepresentsWorld :
    CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value →
      World → Prop
  theoryClaim :
    Theory →
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value →
        CoarseGrainedScalingClaim → Prop
  physicalClaim :
    World →
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value →
        CoarseGrainedScalingClaim → Prop

structure CoarseGrainedScalingContext
    (Microdescription : Type uMicro) (ReducedDescription : Type uReduced)
    (EffectiveDescription : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  selectedMicroscopicDescription : Microdescription
  selectedScale : Scale
  selectedRegime : Regime
  selectedSector : Observable → Prop
  coarseGrain : Scale → Microdescription → ReducedDescription
  rescaleDescription : Scale → ReducedDescription → EffectiveDescription
  rescaleObservable : Scale → Observable → Observable
  rescaleValue : Scale → Value → Value
  microscopicPredicts : Microdescription → Observable → Value → Prop
  effectivePredicts : EffectiveDescription → Observable → Value → Prop
  regimeSelected : Regime → Prop
  observableIn : Observable → Regime → Prop
  coarseGrainingControlledAt :
    Microdescription → Scale → Regime → Prop
  rescalingControlledAt :
    ReducedDescription → Scale → Regime → Prop

namespace CoarseGrainedScalingContext

variable
  {Microdescription : Type uMicro}
  {ReducedDescription : Type uReduced}
  {EffectiveDescription : Type uEffective}
  {Scale : Type uScale} {Regime : Type uRegime}
  {Observable : Type uObservable} {Value : Type uValue}

def effectiveAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (scale : Scale) (description : Microdescription) :
    EffectiveDescription :=
  context.rescaleDescription scale
    (context.coarseGrain scale description)

/--
The neutral renormalization-group semantics realized by this technical
context.  Observable and value reexpression are retained explicitly rather
than treating the same Lean term as the physical comparison at every scale.
-/
def toReexpressedScaleMatchingContext
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    PhysicsLogic.Paradigm.RenormalizationGroup.ReexpressedScaleMatchingContext
      Microdescription EffectiveDescription Scale Regime Observable Value where
  effectiveAt := context.effectiveAt
  reexpressObservable := context.rescaleObservable
  reexpressValue := context.rescaleValue
  observableIn := context.observableIn
  targetPredicts := context.microscopicPredicts
  effectivePredicts := context.effectivePredicts

/-- The four independent indices fixed before one scaling route is used. -/
def SelectedScalingDataAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  description = context.selectedMicroscopicDescription ∧
    scale = context.selectedScale ∧
      regime = context.selectedRegime ∧
        sector = context.selectedSector

def ScalingStepApplicableAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) : Prop :=
  context.regimeSelected regime ∧
    context.coarseGrainingControlledAt description scale regime ∧
      context.rescalingControlledAt
        (context.coarseGrain scale description) scale regime

def PredictionScalingAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (observable : Observable) : Prop :=
  context.observableIn observable regime ∧
    ∀ value,
      context.effectivePredicts
          (context.effectiveAt scale description)
          (context.rescaleObservable scale observable)
          (context.rescaleValue scale value) ↔
        context.microscopicPredicts description observable value

def SectorScalingAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  ∀ observable,
    sector observable →
      context.PredictionScalingAt description scale regime observable

def ScalingBridgeAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  context.ScalingStepApplicableAt description scale regime →
    context.SectorScalingAt description scale regime sector

/-- The selected observable sector has at least one concrete member. -/
def SectorInhabitedAt
    (_context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (sector : Observable → Prop) : Prop :=
  ∃ observable, sector observable

/--
The exact selected descriptions, scale, regime, controlled transformation,
and inhabited observable sector before the scaling calculation is used.
-/
def SelectedScalingSetupAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  context.SelectedScalingDataAt description scale regime sector ∧
    context.ScalingStepApplicableAt description scale regime ∧
      context.SectorInhabitedAt sector

def ScalingRouteApplicableAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  context.SelectedScalingSetupAt description scale regime sector ∧
    context.ScalingBridgeAt description scale regime sector

def scalingModelAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription)
    (scale : Scale)
    (regime : Regime)
    (sector : Observable → Prop) :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value where
  microscopicDescription := description
  reducedDescription := context.coarseGrain scale description
  effectiveDescription := context.effectiveAt scale description
  scale := scale
  regime := regime
  sector := sector
  coarseGrain := context.coarseGrain
  rescaleDescription := context.rescaleDescription
  rescaleObservable := context.rescaleObservable
  rescaleValue := context.rescaleValue
  microscopicPredicts := context.microscopicPredicts
  effectivePredicts := context.effectivePredicts
  regimeSelected := context.regimeSelected
  observableIn := context.observableIn
  coarseGrainingControlledAt := context.coarseGrainingControlledAt
  rescalingControlledAt := context.rescalingControlledAt

/-- The unique model generated from the context-owned scaling indices. -/
def selectedModel
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    CoarseGrainedScalingModel
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value :=
  context.scalingModelAt context.selectedMicroscopicDescription
    context.selectedScale context.selectedRegime context.selectedSector

/-- The exact ordinary constraint selected for one scaling model. -/
def selectedCoarseGrainedScalingConstraint
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    CoarseGrainedScalingConstraint
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value where
  model := model

/-- The exact source-sensitive constraint selected for one scaling model. -/
def selectedCoarseGrainedScalingSourceConstraint
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    CoarseGrainedScalingSourceConstraint
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value Derivation where
  scalingConstraint := selectedCoarseGrainedScalingConstraint model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side phenomenon selected for one scaling model. -/
def selectedSectorScaleMatchingPhenomenon
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    SelectedSectorScaleMatchingPhenomenon
      Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value where
  model := model

/--
The model carries exactly the context maps and relations at its declared
indices. This proposition supplies no controlled-step or prediction-scaling
premise.
-/
def SelectedCoarseGrainedScalingSemanticsAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  model = context.selectedModel

/--
The exact selected controlled transformation and inhabited sector before any
prediction-scaling output is supplied.
-/
def SelectedCoarseGrainedScalingSetupAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  context.SelectedCoarseGrainedScalingSemanticsAt model ∧
    model.SelectedTransformationContentAt ∧
      ∃ observable, model.sector observable

/--
The output-led shared result: exact selected semantics together with a direct
inhabited controlled transformation whose whole selected sector satisfies the
prediction-scaling law.
-/
def EstablishedSectorScalingAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  let model := context.scalingModelAt description scale regime sector
  context.SelectedCoarseGrainedScalingSemanticsAt model ∧
    model.NonvacuousControlledSectorScalingAt

/--
Direct occurrence of selected-sector scale matching. Exact model selection
and an inhabited prediction-matching sector are part of the phenomenon;
control and the paper-local derivation remain explanatory premises.
-/
def SelectedSectorScaleMatchingPhenomenonAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  context.SelectedCoarseGrainedScalingSemanticsAt model ∧
    model.SelectedSectorScalingContentAt

/--
The complete controlled scaling route is the ordinary explanatory constraint.
The selected-sector matching output is not; paper provenance is retained only
by the source-sensitive refinement below.
-/
def toStructuralExplanationContext
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    StructuralExplanationContext
      (CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      (CoarseGrainedScalingConstraint
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      (SelectedSectorScaleMatchingPhenomenon
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = selectedCoarseGrainedScalingConstraint model ∧
        regime = model.regime ∧
          context.SelectedCoarseGrainedScalingSemanticsAt candidate ∧
            context.ScalingRouteApplicableAt
              candidate.microscopicDescription candidate.scale
                candidate.regime candidate.sector
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = selectedSectorScaleMatchingPhenomenon model ∧
        regime = model.regime ∧
          context.SelectedSectorScaleMatchingPhenomenonAt candidate

/-- Ordinary route explanation of selected-sector scale matching. -/
def DirectStructuralSelectedSectorScaleMatchingExplanationAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      (selectedSectorScaleMatchingPhenomenon model) model.regime

def toSourceSensitiveStructuralExplanationContext
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      (CoarseGrainedScalingSourceConstraint
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value Derivation)
      (SelectedSectorScaleMatchingPhenomenon
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          selectedCoarseGrainedScalingSourceConstraint
            model sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate (selectedCoarseGrainedScalingConstraint model)
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of selected-sector scale matching. -/
def DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      (selectedSectorScaleMatchingPhenomenon model) model.regime

theorem established_sector_scaling_iff_selected_nonvacuous
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop) :
    context.EstablishedSectorScalingAt description scale regime sector ↔
      let model := context.scalingModelAt description scale regime sector
      context.SelectedCoarseGrainedScalingSemanticsAt model ∧
        model.NonvacuousControlledSectorScalingAt :=
  Iff.rfl

theorem selected_semantics_expose_selected_scaling_data
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {description : Microdescription} {scale : Scale}
    {regime : Regime} {sector : Observable → Prop}
    (selected :
      context.SelectedCoarseGrainedScalingSemanticsAt
        (context.scalingModelAt description scale regime sector)) :
    context.SelectedScalingDataAt description scale regime sector := by
  exact
    ⟨congrArg CoarseGrainedScalingModel.microscopicDescription selected,
      congrArg CoarseGrainedScalingModel.scale selected,
      congrArg CoarseGrainedScalingModel.regime selected,
      congrArg CoarseGrainedScalingModel.sector selected⟩

def ScalingClaimHoldsAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    CoarseGrainedScalingClaim → Prop
  | .selectedCoarseGrainedScalingSemantics =>
      context.SelectedCoarseGrainedScalingSemanticsAt model
  | .selectedControlledScalingSetup =>
      context.SelectedCoarseGrainedScalingSetupAt model
  | .selectedRegime =>
      context.regimeSelected model.regime
  | .coarseGrainingControlled =>
      context.coarseGrainingControlledAt
        model.microscopicDescription model.scale model.regime
  | .rescalingControlled =>
      context.rescalingControlledAt
        model.reducedDescription model.scale model.regime
  | .scalingBridge =>
      context.ScalingBridgeAt
        model.microscopicDescription model.scale model.regime model.sector
  | .selectedSectorPredictionScaling =>
      context.SectorScalingAt
        model.microscopicDescription model.scale model.regime model.sector
  | .nonvacuousControlledSectorScaling =>
      model.NonvacuousControlledSectorScalingAt
  | .establishedSectorScaling =>
      context.EstablishedSectorScalingAt
        model.microscopicDescription model.scale model.regime model.sector

def scalingTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    CoarseGrainedScalingTheory
      Theory Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value :=
  ⟨theory, model⟩

def scalingWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value) :
    CoarseGrainedScalingWorld
      World Microdescription ReducedDescription EffectiveDescription
        Scale Regime Observable Value :=
  ⟨world, model⟩

/--
Interpret a controlled scaling model without identifying its construction
with either the containing theory or the represented world.
-/
def toTheoryModelContext
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value) :
    TheoryModelContext
      (CoarseGrainedScalingWorld
        World Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      (CoarseGrainedScalingTheory
        Theory Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      (CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
      CoarseGrainedScalingClaim
      Regime where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedCoarseGrainedScalingSetupAt model ∧
        interpretation.theoryUsesScalingModel theory.theory model
  represents model world regime :=
    model = world.model ∧
      model.regime = regime ∧
        context.SelectedCoarseGrainedScalingSetupAt model ∧
          interpretation.scalingModelRepresentsWorld model world.world
  modelEntails model claim regime :=
    model.regime = regime ∧
      context.SelectedCoarseGrainedScalingSemanticsAt model ∧
        context.ScalingClaimHoldsAt model claim
  theoryEntails theory claim regime :=
    theory.model.regime = regime ∧
      interpretation.theoryUsesScalingModel theory.theory theory.model ∧
        interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim regime :=
    world.model.regime = regime ∧
      interpretation.scalingModelRepresentsWorld world.model world.world ∧
        interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value)
    (theory : Theory)
    (world : World)
    (description : Microdescription)
    (scale : Scale)
    (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  let model := context.scalingModelAt description scale regime sector
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (scalingTheoryAt theory model) regime) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (scalingWorldAt world model) regime)

/--
Ground the exact selected scaling model and its inhabited controlled
transformation through paper-local theory use, world representation, and
conditional claim transfer. No scaling bridge, sector-prediction calculation,
route, or established conclusion is used.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value)
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (selectedSetup :
      context.SelectedCoarseGrainedScalingSetupAt
        (context.scalingModelAt description scale regime sector))
    (theoryUse :
      interpretation.theoryUsesScalingModel theory
        (context.scalingModelAt description scale regime sector))
    (worldRepresentation :
      interpretation.scalingModelRepresentsWorld
        (context.scalingModelAt description scale regime sector) world)
    (theoryTransfer :
      ∀ claim,
        context.ScalingClaimHoldsAt
            (context.scalingModelAt description scale regime sector) claim →
          interpretation.theoryClaim theory
            (context.scalingModelAt description scale regime sector) claim)
    (worldTransfer :
      ∀ claim,
        context.ScalingClaimHoldsAt
            (context.scalingModelAt description scale regime sector) claim →
          interpretation.physicalClaim world
            (context.scalingModelAt description scale regime sector) claim) :
    context.TheoryModelGroundingAt
      interpretation theory world description scale regime sector := by
  let model := context.scalingModelAt description scale regime sector
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (scalingTheoryAt theory model) regime ∧
      semantics.ModelConclusionsAreWorldSound
        model (scalingWorldAt world model) regime
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact
        ⟨rfl, theoryUse, theoryTransfer claim modelConclusion.2.2⟩
  · constructor
    · exact ⟨rfl, rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨rfl, worldRepresentation, worldTransfer claim modelConclusion.2.2⟩

theorem theory_model_grounding_exposes_selected_scaling_setup
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value}
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description scale regime sector) :
    context.SelectedCoarseGrainedScalingSetupAt
      (context.scalingModelAt description scale regime sector) :=
  grounding.1.1.2.1

def TheoryModelGroundedSectorScalingAt
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value)
    (theory : Theory)
    (world : World)
    (description : Microdescription)
    (scale : Scale)
    (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.EstablishedSectorScalingAt description scale regime sector ∧
    context.TheoryModelGroundingAt
      interpretation theory world description scale regime sector

theorem controlled_step_and_bridge_make_scaling_route_applicable
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (selected :
      context.SelectedScalingDataAt description scale regime sector)
    (applicable :
      context.ScalingStepApplicableAt description scale regime)
    (sectorWitness : context.SectorInhabitedAt sector)
    (bridge :
      context.ScalingBridgeAt description scale regime sector) :
    context.ScalingRouteApplicableAt
      description scale regime sector :=
  ⟨⟨selected, applicable, sectorWitness⟩, bridge⟩

/--
The controlled source route directly exhibits selected-sector prediction
matching without passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_selected_sector_scale_matching_phenomenon
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (route :
      context.ScalingRouteApplicableAt
        description scale regime sector) :
    context.SelectedSectorScaleMatchingPhenomenonAt
      (context.scalingModelAt description scale regime sector) := by
  rcases route with
    ⟨⟨selectedData, step, sectorWitness⟩, bridge⟩
  have selected :
      context.SelectedCoarseGrainedScalingSemanticsAt
        (context.scalingModelAt description scale regime sector) := by
    rcases selectedData with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have scaling := bridge step
  exact ⟨selected, sectorWitness, scaling⟩

/-- The complete controlled route realizes ordinary scale-matching explanation. -/
theorem
    applicable_route_realizes_structural_sector_scale_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (route :
      context.ScalingRouteApplicableAt
        description scale regime sector) :
    context.DirectStructuralSelectedSectorScaleMatchingExplanationAt
      (context.scalingModelAt description scale regime sector) := by
  let model :=
    context.scalingModelAt description scale regime sector
  have phenomenon :=
    context.applicable_route_exhibits_selected_sector_scale_matching_phenomenon
      description scale regime sector route
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedCoarseGrainedScalingConstraint model)
      (selectedSectorScaleMatchingPhenomenon model) model.regime
  · exact ⟨rfl, rfl, rfl, phenomenon.1, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_selected_sector_scale_matching_phenomenon
            description scale regime sector candidateRoute⟩

/--
A realized paper-local derivation and complete controlled scaling route
source-sensitively explain the selected-sector matching phenomenon.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_sector_scale_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.ScalingRouteApplicableAt
        description scale regime sector) :
    context.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
      (context.scalingModelAt description scale regime sector)
        sourceDerivation derivationObtains := by
  let model :=
    context.scalingModelAt description scale regime sector
  have phenomenon :=
    context.applicable_route_exhibits_selected_sector_scale_matching_phenomenon
      description scale regime sector route
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (selectedCoarseGrainedScalingSourceConstraint
        model sourceDerivation derivationObtains)
      (selectedSectorScaleMatchingPhenomenon model) model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, phenomenon.1, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_selected_sector_scale_matching_phenomenon
            description scale regime sector candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_sector_scale_matching_explanation_exposes_derivation
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_sector_scale_matching_explanation_entails_ordinary_explanation
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralSelectedSectorScaleMatchingExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedCoarseGrainedScalingConstraint model)
      (selectedSectorScaleMatchingPhenomenon model) model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨rfl, _constraint, _regime, candidateSemantics, candidateRoute⟩
    have sameModel :
        candidate =
          context.scalingModelAt
            candidate.microscopicDescription candidate.scale
              candidate.regime candidate.sector := by
      rw [candidateSemantics]
      rfl
    exact
      ⟨rfl, rfl, rfl,
        sameModel.symm ▸
          (context
            |>.applicable_route_exhibits_selected_sector_scale_matching_phenomenon
              candidate.microscopicDescription candidate.scale
                candidate.regime candidate.sector candidateRoute)⟩

/-- A structural explanation entails the selected matching phenomenon. -/
theorem structural_explanation_entails_selected_sector_scale_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (model :
      CoarseGrainedScalingModel
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (explanation :
      context.DirectStructuralSelectedSectorScaleMatchingExplanationAt
        model) :
    context.SelectedSectorScaleMatchingPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model (selectedSectorScaleMatchingPhenomenon model)
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_sector_scaling
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (route :
      context.ScalingRouteApplicableAt
        description scale regime sector) :
    context.EstablishedSectorScalingAt
      description scale regime sector := by
  rcases route with ⟨⟨selectedData, step, sectorWitness⟩, bridge⟩
  have selected :
      context.SelectedCoarseGrainedScalingSemanticsAt
        (context.scalingModelAt description scale regime sector) := by
    rcases selectedData with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have scaling := bridge step
  exact
    ⟨selected,
      ⟨⟨rfl, rfl, step.1, step.2.1, step.2.2⟩,
        ⟨sectorWitness, scaling⟩⟩⟩

theorem controlled_step_and_bridge_establish_sector_scaling
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (selected :
      context.SelectedScalingDataAt description scale regime sector)
    (applicable :
      context.ScalingStepApplicableAt description scale regime)
    (sectorWitness : context.SectorInhabitedAt sector)
    (bridge :
      context.ScalingBridgeAt description scale regime sector) :
    context.EstablishedSectorScalingAt
      description scale regime sector :=
  applicable_route_establishes_sector_scaling
    context description scale regime sector
      (controlled_step_and_bridge_make_scaling_route_applicable
        context description scale regime sector selected applicable
          sectorWitness bridge)

theorem established_sector_scaling_exposes_complete_route
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    context.ScalingRouteApplicableAt
      description scale regime sector := by
  have selectedData :=
    context.selected_semantics_expose_selected_scaling_data established.1
  have transformation := established.2.1
  have step :
      context.ScalingStepApplicableAt description scale regime :=
    ⟨transformation.2.2.1,
      transformation.2.2.2.1,
      transformation.2.2.2.2⟩
  have sectorWitness : context.SectorInhabitedAt sector :=
    established.2.2.1
  have bridge :
      context.ScalingBridgeAt description scale regime sector :=
    fun _step => established.2.2.2
  exact ⟨⟨selectedData, step, sectorWitness⟩, bridge⟩

theorem established_sector_scaling_exhibits_nonvacuous_controlled_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    (context.scalingModelAt description scale regime sector)
      |>.NonvacuousControlledSectorScalingAt :=
  established.2

theorem established_sector_scaling_realizes_every_shared_claim
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    ∀ claim,
      context.ScalingClaimHoldsAt
        (context.scalingModelAt description scale regime sector) claim := by
  intro claim
  cases claim with
  | selectedCoarseGrainedScalingSemantics =>
      exact established.1
  | selectedControlledScalingSetup =>
      exact ⟨established.1, established.2.1, established.2.2.1⟩
  | selectedRegime => exact established.2.1.2.2.1
  | coarseGrainingControlled => exact established.2.1.2.2.2.1
  | rescalingControlled => exact established.2.1.2.2.2.2
  | scalingBridge =>
      exact
        (context.established_sector_scaling_exposes_complete_route
          description scale regime sector established).2
  | selectedSectorPredictionScaling => exact established.2.2.2
  | nonvacuousControlledSectorScaling => exact established.2
  | establishedSectorScaling => exact established

theorem established_scaling_and_grounding_establish_theory_model_grounded_scaling
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value)
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description scale regime sector) :
    context.TheoryModelGroundedSectorScalingAt
      interpretation theory world description scale regime sector :=
  ⟨established, grounding⟩

theorem grounded_scaling_exposes_complete_technical_route
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value}
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (grounded :
      context.TheoryModelGroundedSectorScalingAt
        interpretation theory world description scale regime sector) :
    context.ScalingRouteApplicableAt
      description scale regime sector :=
  context.established_sector_scaling_exposes_complete_route
    description scale regime sector grounded.1

theorem grounded_scaling_exposes_theory_and_world_bridges
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value}
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (grounded :
      context.TheoryModelGroundedSectorScalingAt
        interpretation theory world description scale regime sector) :
    context.TheoryModelGroundingAt
      interpretation theory world description scale regime sector :=
  grounded.2

theorem grounded_scaling_transfers_every_shared_claim
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value}
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (grounded :
      context.TheoryModelGroundedSectorScalingAt
        interpretation theory world description scale regime sector) :
    ∀ claim,
    let model := context.scalingModelAt description scale regime sector
    (context.toTheoryModelContext interpretation
      |>.theoryEntails
        (scalingTheoryAt theory model)
        claim regime) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (scalingWorldAt world model)
          claim regime) := by
  intro claim
  dsimp only
  let model := context.scalingModelAt description scale regime sector
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          model claim regime :=
    ⟨rfl,
      context.established_sector_scaling_realizes_every_shared_claim
        grounded.1 .selectedCoarseGrainedScalingSemantics,
      context.established_sector_scaling_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (scalingTheoryAt theory model)
        claim regime
        modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (scalingWorldAt world model)
        claim regime
        modelConclusion grounded.2.2⟩

theorem grounded_scaling_transfers_selected_prediction_to_theory_and_world
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CoarseGrainedScalingInterpretation
        Theory World Microdescription ReducedDescription
          EffectiveDescription Scale Regime Observable Value}
    {theory : Theory}
    {world : World}
    {description : Microdescription}
    {scale : Scale}
    {regime : Regime}
    {sector : Observable → Prop}
    (grounded :
      context.TheoryModelGroundedSectorScalingAt
        interpretation theory world description scale regime sector) :
    let model := context.scalingModelAt description scale regime sector
    (interpretation.theoryUsesScalingModel theory model ∧
      interpretation.theoryClaim theory model
        .selectedSectorPredictionScaling) ∧
      (interpretation.scalingModelRepresentsWorld model world ∧
        interpretation.physicalClaim world model
          .selectedSectorPredictionScaling) := by
  dsimp only
  have transferred :=
    context.grounded_scaling_transfers_every_shared_claim
      grounded CoarseGrainedScalingClaim.selectedSectorPredictionScaling
  exact
    ⟨⟨transferred.1.2.1, transferred.1.2.2⟩,
      ⟨transferred.2.2.1, transferred.2.2.2⟩⟩

theorem established_sector_scaling_exposes_controlled_step
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    context.regimeSelected regime ∧
      context.coarseGrainingControlledAt description scale regime ∧
      context.rescalingControlledAt
          (context.coarseGrain scale description) scale regime :=
  ⟨established.2.1.2.2.1,
    established.2.1.2.2.2.1,
    established.2.1.2.2.2.2⟩

theorem established_sector_scaling_exposes_scaling_bridge
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    context.ScalingBridgeAt description scale regime sector :=
  (context.established_sector_scaling_exposes_complete_route
    description scale regime sector established).2

theorem established_sector_scaling_exposes_sector_predictions
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    context.SectorScalingAt description scale regime sector :=
  established.2.2.2

theorem sector_scaling_establishes_reexpressed_scale_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (scaling : context.SectorScalingAt description scale regime sector) :
    context.toReexpressedScaleMatchingContext.MatchedAt
      description scale regime sector := by
  intro observable inSector observableIn value
  exact (scaling observable inSector).2 value

theorem reexpressed_scale_matching_and_sector_membership_establish_sector_scaling
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (sectorInRegime :
      ∀ observable, sector observable → context.observableIn observable regime)
    (matched :
      context.toReexpressedScaleMatchingContext.MatchedAt
        description scale regime sector) :
    context.SectorScalingAt description scale regime sector := by
  intro observable inSector
  have observableIn := sectorInRegime observable inSector
  exact ⟨observableIn, matched observable inSector observableIn⟩

theorem established_sector_scaling_establishes_reexpressed_scale_matching
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector) :
    context.toReexpressedScaleMatchingContext.MatchedAt
      description scale regime sector :=
  context.sector_scaling_establishes_reexpressed_scale_matching
    description scale regime sector established.2.2.2

theorem sector_scaling_at_every_scale_establishes_reexpressed_prediction_agreement
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (regime : Regime)
    (sector : Observable → Prop)
    (scaling :
      ∀ scale, context.SectorScalingAt description scale regime sector) :
    context.toReexpressedScaleMatchingContext.PredictionAgreementAtEveryScale
      description regime sector :=
  PhysicsLogic.Paradigm.RenormalizationGroup.reexpressed_matching_at_every_scale_implies_prediction_agreement
      context.toReexpressedScaleMatchingContext description regime sector
      (fun scale =>
        context.sector_scaling_establishes_reexpressed_scale_matching
          description scale regime sector (scaling scale))

theorem sector_scaling_at_every_scale_with_active_target_establishes_nonvacuous_scale_independent_predictions
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (regime : Regime)
    (sector : Observable → Prop)
    (distinctScales : ∃ leftScale rightScale : Scale, leftScale ≠ rightScale)
    (targetActive :
      context.toReexpressedScaleMatchingContext.TargetPredictionActiveAt
        description regime sector)
    (scaling :
      ∀ scale, context.SectorScalingAt description scale regime sector) :
    context.toReexpressedScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt
      description regime sector :=
  PhysicsLogic.Paradigm.RenormalizationGroup.reexpressed_all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      context.toReexpressedScaleMatchingContext description regime sector
      distinctScales targetActive
      (fun scale =>
        context.sector_scaling_establishes_reexpressed_scale_matching
          description scale regime sector (scaling scale))

theorem established_sector_scaling_gives_selected_prediction_equivalence
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector)
    (observable : Observable) (selected : sector observable) :
    context.PredictionScalingAt description scale regime observable :=
  established_sector_scaling_exposes_sector_predictions
    context description scale regime sector established observable selected

theorem established_sector_scaling_exposes_selected_predictions
    (context :
      CoarseGrainedScalingContext
        Microdescription ReducedDescription EffectiveDescription
          Scale Regime Observable Value)
    (description : Microdescription) (scale : Scale)
    (regime : Regime) (sector : Observable → Prop)
    (established :
      context.EstablishedSectorScalingAt
        description scale regime sector)
    (observable : Observable) (selected : sector observable) :
    context.observableIn observable regime ∧
      ∀ value,
        context.effectivePredicts
            (context.effectiveAt scale description)
            (context.rescaleObservable scale observable)
            (context.rescaleValue scale value) ↔
          context.microscopicPredicts description observable value :=
  established_sector_scaling_exposes_sector_predictions
    context description scale regime sector established observable selected

namespace Countermodels

def uncontrolledMatching :
    CoarseGrainedScalingContext
      Unit Unit Unit Unit Unit Bool Bool where
  selectedMicroscopicDescription := ()
  selectedScale := ()
  selectedRegime := ()
  selectedSector := fun _ => True
  coarseGrain := fun _ _ => ()
  rescaleDescription := fun _ _ => ()
  rescaleObservable := fun _ observable => observable
  rescaleValue := fun _ value => value
  microscopicPredicts := fun _ _ value => value = true
  effectivePredicts := fun _ _ value => value = true
  regimeSelected := fun _ => False
  observableIn := fun _ _ => True
  coarseGrainingControlledAt := fun _ _ _ => False
  rescalingControlledAt := fun _ _ _ => False

theorem prediction_matching_without_control_does_not_establish_scaling :
    uncontrolledMatching.SectorScalingAt
        () () () (fun _ => True) ∧
      ¬uncontrolledMatching.EstablishedSectorScalingAt
        () () () (fun _ => True) := by
  constructor
  · intro observable selected
    simp [PredictionScalingAt, uncontrolledMatching]
  · intro established
    exact established.2.1.2.2.1

theorem a_scaling_bridge_can_be_vacuous_without_a_controlled_step :
    uncontrolledMatching.ScalingBridgeAt
        () () () (fun _ => True) ∧
      ¬uncontrolledMatching.ScalingRouteApplicableAt
        () () () (fun _ => True) ∧
      ¬uncontrolledMatching.EstablishedSectorScalingAt
        () () () (fun _ => True) := by
  constructor
  · intro applicable
    simp [ScalingStepApplicableAt, uncontrolledMatching] at applicable
  · constructor
    · intro route
      exact route.1.2.1.1
    · intro established
      exact established.2.1.2.2.1

def uncontrolledMatchingModel :=
  uncontrolledMatching.selectedModel

/--
A prediction-matching bridge can be vacuously true without a controlled
transformation step, but it cannot realize the direct controlled-sector
scaling endpoint.
-/
theorem
    vacuous_scaling_bridge_without_control_is_not_directly_nonvacuous :
    uncontrolledMatching.ScalingBridgeAt
        () () () (fun _ => True) ∧
      ¬(uncontrolledMatchingModel
        |>.NonvacuousControlledSectorScalingAt) := by
  refine ⟨a_scaling_bridge_can_be_vacuous_without_a_controlled_step.1, ?_⟩
  intro nonvacuous
  exact nonvacuous.1.2.2.1

def controlledWithoutPredictionMatching :
    CoarseGrainedScalingContext
      Unit Unit Unit Unit Unit Bool Bool where
  selectedMicroscopicDescription := ()
  selectedScale := ()
  selectedRegime := ()
  selectedSector := fun _ => True
  coarseGrain := fun _ _ => ()
  rescaleDescription := fun _ _ => ()
  rescaleObservable := fun _ observable => observable
  rescaleValue := fun _ value => value
  microscopicPredicts := fun _ _ value => value = true
  effectivePredicts := fun _ _ value => value = false
  regimeSelected := fun _ => True
  observableIn := fun _ _ => True
  coarseGrainingControlledAt := fun _ _ _ => True
  rescalingControlledAt := fun _ _ _ => True

theorem controlled_transformations_do_not_supply_prediction_scaling :
    controlledWithoutPredictionMatching.ScalingStepApplicableAt
        () () () ∧
      ¬controlledWithoutPredictionMatching.ScalingBridgeAt
        () () () (fun _ => True) := by
  constructor
  · simp [
      ScalingStepApplicableAt, controlledWithoutPredictionMatching]
  · intro bridge
    have scaling :=
      bridge
        (by
          simp [
            ScalingStepApplicableAt,
            controlledWithoutPredictionMatching])
        false trivial
    have predictionEquivalence := scaling.2 true
    simp [controlledWithoutPredictionMatching] at predictionEquivalence

def selectedSectorOnly :
    CoarseGrainedScalingContext
      Unit Unit Unit Unit Unit Bool Bool where
  selectedMicroscopicDescription := ()
  selectedScale := ()
  selectedRegime := ()
  selectedSector := fun observable => observable
  coarseGrain := fun _ _ => ()
  rescaleDescription := fun _ _ => ()
  rescaleObservable := fun _ observable => observable
  rescaleValue := fun _ value => value
  microscopicPredicts := fun _ observable value =>
    if observable then value = true else value = false
  effectivePredicts := fun _ _ value => value = true
  regimeSelected := fun _ => True
  observableIn := fun _ _ => True
  coarseGrainingControlledAt := fun _ _ _ => True
  rescalingControlledAt := fun _ _ _ => True

theorem selected_sector_scaling_does_not_imply_total_scaling :
    selectedSectorOnly.EstablishedSectorScalingAt
        () () () (fun observable => observable) ∧
      ¬selectedSectorOnly.EstablishedSectorScalingAt
        () () () (fun _ => True) := by
  constructor
  · have step :
        selectedSectorOnly.ScalingStepApplicableAt () () () := by
      simp [ScalingStepApplicableAt, selectedSectorOnly]
    have sectorScaling :
        selectedSectorOnly.SectorScalingAt
          () () () (fun observable => observable) := by
      intro observable selected
      cases observable <;>
        simp_all [PredictionScalingAt, selectedSectorOnly]
    exact
      selectedSectorOnly.controlled_step_and_bridge_establish_sector_scaling
        () () () (fun observable => observable)
        ⟨rfl, rfl, rfl, rfl⟩ step ⟨true, rfl⟩
        (fun _applicable => sectorScaling)
  · intro total
    have falseScaling := total.2.2.2 false trivial
    have prediction := falseScaling.2 true
    simp [selectedSectorOnly, scalingModelAt, effectiveAt] at prediction

def selectedScaleOnly :
    CoarseGrainedScalingContext
      Unit Unit Bool Bool Unit Unit Bool where
  selectedMicroscopicDescription := ()
  selectedScale := true
  selectedRegime := ()
  selectedSector := fun _ => True
  coarseGrain := fun _ _ => ()
  rescaleDescription := fun scale _ => scale
  rescaleObservable := fun _ observable => observable
  rescaleValue := fun _ value => value
  microscopicPredicts := fun _ _ value => value = true
  effectivePredicts := fun description _ value =>
    if description then value = true else value = false
  regimeSelected := fun _ => True
  observableIn := fun _ _ => True
  coarseGrainingControlledAt := fun _ scale _ => scale = true
  rescalingControlledAt := fun _ scale _ => scale = true

theorem established_scaling_at_one_scale_does_not_transfer_to_another :
    selectedScaleOnly.EstablishedSectorScalingAt
        () true () (fun _ => True) ∧
      ¬selectedScaleOnly.EstablishedSectorScalingAt
        () false () (fun _ => True) := by
  constructor
  · have step :
        selectedScaleOnly.ScalingStepApplicableAt () true () := by
      simp [ScalingStepApplicableAt, selectedScaleOnly]
    have sectorScaling :
        selectedScaleOnly.SectorScalingAt
          () true () (fun _ => True) := by
      intro observable selected
      simp [PredictionScalingAt, effectiveAt, selectedScaleOnly]
    exact
      selectedScaleOnly.controlled_step_and_bridge_establish_sector_scaling
        () true () (fun _ => True)
        ⟨rfl, rfl, rfl, rfl⟩ step ⟨(), trivial⟩
        (fun _applicable => sectorScaling)
  · intro established
    have selected :=
      selectedScaleOnly.selected_semantics_expose_selected_scaling_data
        established.1
    exact Bool.noConfusion selected.2.1

def rejectsTransferredScaling :
    CoarseGrainedScalingInterpretation
      Unit Unit Unit Unit Bool Bool Unit Unit Bool where
  theoryUsesScalingModel := fun _ _ => True
  scalingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .selectedSectorPredictionScaling => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem established_scaling_does_not_supply_theory_model_grounding :
    selectedScaleOnly.EstablishedSectorScalingAt
        () true () (fun _ => True) ∧
      ¬selectedScaleOnly.TheoryModelGroundingAt
        rejectsTransferredScaling () () () true () (fun _ => True) := by
  have established :
      selectedScaleOnly.EstablishedSectorScalingAt
        () true () (fun _ => True) :=
    established_scaling_at_one_scale_does_not_transfer_to_another.1
  refine ⟨established, ?_⟩
  intro grounding
  let model :=
    selectedScaleOnly.scalingModelAt
      () true () (fun _ => True)
  have modelConclusion :
      selectedScaleOnly.toTheoryModelContext rejectsTransferredScaling
        |>.modelEntails
          model (.selectedSectorPredictionScaling) () :=
    ⟨rfl,
      selectedScaleOnly.established_sector_scaling_realizes_every_shared_claim
        established .selectedCoarseGrainedScalingSemantics,
      selectedScaleOnly.established_sector_scaling_realizes_every_shared_claim
        established .selectedSectorPredictionScaling⟩
  have transferred :=
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (selectedScaleOnly.toTheoryModelContext rejectsTransferredScaling)
      model (scalingTheoryAt () model)
      (.selectedSectorPredictionScaling) () modelConclusion grounding.1
  exact transferred.2.2

def allScalingClaimsDeclaredTrue :
    CoarseGrainedScalingInterpretation
      Unit Unit Unit Unit Unit Unit Unit Bool Bool where
  theoryUsesScalingModel := fun _ _ => True
  scalingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedGroundingWithoutControlledScalingRoute :
    controlledWithoutPredictionMatching.TheoryModelGroundingAt
      allScalingClaimsDeclaredTrue () () () () () (fun _ => True) := by
  apply
    controlledWithoutPredictionMatching.theory_model_inputs_establish_grounding
      allScalingClaimsDeclaredTrue
  · exact
      ⟨rfl, ⟨rfl, rfl, trivial, trivial, trivial⟩, ⟨false, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_controlled_scaling_route :
    controlledWithoutPredictionMatching.TheoryModelGroundingAt
        allScalingClaimsDeclaredTrue () () () () () (fun _ => True) ∧
      ¬controlledWithoutPredictionMatching.ScalingRouteApplicableAt
        () () () (fun _ => True) := by
  refine ⟨selectedGroundingWithoutControlledScalingRoute, ?_⟩
  intro route
  exact controlled_transformations_do_not_supply_prediction_scaling.2 route.2

theorem selected_controlled_scaling_setup_can_ground_without_scaling_output :
    controlledWithoutPredictionMatching.SelectedCoarseGrainedScalingSetupAt
        controlledWithoutPredictionMatching.selectedModel ∧
      controlledWithoutPredictionMatching.TheoryModelGroundingAt
        allScalingClaimsDeclaredTrue () () () () () (fun _ => True) ∧
        ¬controlledWithoutPredictionMatching.EstablishedSectorScalingAt
          () () () (fun _ => True) := by
  refine
    ⟨⟨rfl, ⟨rfl, rfl, trivial, trivial, trivial⟩, ⟨false, trivial⟩⟩,
      selectedGroundingWithoutControlledScalingRoute, ?_⟩
  intro established
  exact
    controlled_transformations_do_not_supply_prediction_scaling.2
      (controlledWithoutPredictionMatching
        |>.established_sector_scaling_exposes_complete_route
          () () () (fun _ => True) established).2

theorem theory_and_world_scaling_claims_do_not_reconstruct_controlled_route :
    let model :=
      controlledWithoutPredictionMatching.scalingModelAt
        () () () (fun _ => True)
    let semantic :=
      controlledWithoutPredictionMatching.toTheoryModelContext
        allScalingClaimsDeclaredTrue
    (∀ claim,
      semantic.theoryEntails
        (scalingTheoryAt () model) claim ()) ∧
      (∀ claim,
        semantic.trueIn
          (scalingWorldAt () model) claim ()) ∧
        ¬controlledWithoutPredictionMatching.EstablishedSectorScalingAt
          () () () (fun _ => True) := by
  dsimp
  constructor
  · intro claim
    exact ⟨rfl, trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨rfl, trivial, trivial⟩
    · intro established
      exact
        controlled_transformations_do_not_supply_prediction_scaling.2
          (controlledWithoutPredictionMatching
            |>.established_sector_scaling_exposes_complete_route
              () () () (fun _ => True) established).2

theorem scaling_outputs_without_controlled_setup_cannot_ground :
    uncontrolledMatching.SectorScalingAt
        () () () (fun _ => True) ∧
      ¬uncontrolledMatching.SelectedCoarseGrainedScalingSetupAt
        uncontrolledMatching.selectedModel ∧
      ¬uncontrolledMatching.TheoryModelGroundingAt
        allScalingClaimsDeclaredTrue () () () () () (fun _ => True) := by
  refine
    ⟨prediction_matching_without_control_does_not_establish_scaling.1,
      ?_, ?_⟩
  · intro setup
    exact setup.2.1.2.2.1
  · intro grounding
    exact
      (uncontrolledMatching
        |>.theory_model_grounding_exposes_selected_scaling_setup
          grounding).2.1.2.2.1

/--
A distinguishable context used to audit all six selected data components and
all ten retained map and relation families.
-/
def selectedScalingSemanticsContext :
    CoarseGrainedScalingContext Bool Bool Bool Bool Bool Bool Bool where
  selectedMicroscopicDescription := true
  selectedScale := true
  selectedRegime := true
  selectedSector := fun observable => observable
  coarseGrain := fun scale description => scale && description
  rescaleDescription := fun scale description => scale && description
  rescaleObservable := fun scale observable => scale && observable
  rescaleValue := fun scale value => scale && value
  microscopicPredicts :=
    fun description observable value => description && observable && value
  effectivePredicts :=
    fun description observable value => description && observable && value
  regimeSelected := fun regime => regime
  observableIn := fun observable regime => observable && regime
  coarseGrainingControlledAt :=
    fun description scale regime => description && scale && regime
  rescalingControlledAt :=
    fun description scale regime => description && scale && regime

def selectedScalingSemanticsModel :=
  selectedScalingSemanticsContext.selectedModel

def changedScalingMicroscopicDescriptionModel :=
  { selectedScalingSemanticsModel with microscopicDescription := false }

def changedScalingReducedDescriptionModel :=
  { selectedScalingSemanticsModel with reducedDescription := false }

def changedScalingEffectiveDescriptionModel :=
  { selectedScalingSemanticsModel with effectiveDescription := false }

def changedScalingScaleModel :=
  { selectedScalingSemanticsModel with scale := false }

def changedScalingRegimeModel :=
  { selectedScalingSemanticsModel with regime := false }

def changedScalingSectorModel :=
  { selectedScalingSemanticsModel with sector := fun _ => False }

def changedScalingCoarseGrainModel :=
  { selectedScalingSemanticsModel with coarseGrain := fun _ _ => false }

def changedScalingRescaleDescriptionModel :=
  { selectedScalingSemanticsModel with
      rescaleDescription := fun _ _ => false }

def changedScalingRescaleObservableModel :=
  { selectedScalingSemanticsModel with
      rescaleObservable := fun _ _ => false }

def changedScalingRescaleValueModel :=
  { selectedScalingSemanticsModel with rescaleValue := fun _ _ => false }

def changedScalingMicroscopicPredictionModel :=
  { selectedScalingSemanticsModel with
      microscopicPredicts := fun _ _ _ => False }

def changedScalingEffectivePredictionModel :=
  { selectedScalingSemanticsModel with
      effectivePredicts := fun _ _ _ => False }

def changedScalingRegimeSelectionModel :=
  { selectedScalingSemanticsModel with regimeSelected := fun _ => False }

def changedScalingObservableMembershipModel :=
  { selectedScalingSemanticsModel with observableIn := fun _ _ => False }

def changedScalingCoarseGrainingControlModel :=
  { selectedScalingSemanticsModel with
      coarseGrainingControlledAt := fun _ _ _ => False }

def changedScalingRescalingControlModel :=
  { selectedScalingSemanticsModel with
      rescalingControlledAt := fun _ _ _ => False }

inductive SelectedScalingIndex where
  | microscopicDescription
  | reducedDescription
  | effectiveDescription
  | scale
  | regime
  | sector
deriving DecidableEq, Repr

def mutateSelectedScalingIndex :
    SelectedScalingIndex →
      CoarseGrainedScalingModel Bool Bool Bool Bool Bool Bool Bool
  | .microscopicDescription => changedScalingMicroscopicDescriptionModel
  | .reducedDescription => changedScalingReducedDescriptionModel
  | .effectiveDescription => changedScalingEffectiveDescriptionModel
  | .scale => changedScalingScaleModel
  | .regime => changedScalingRegimeModel
  | .sector => changedScalingSectorModel

inductive ScalingMapRelationFamily where
  | coarseGrain
  | rescaleDescription
  | rescaleObservable
  | rescaleValue
  | microscopicPrediction
  | effectivePrediction
  | regimeSelection
  | observableMembership
  | coarseGrainingControl
  | rescalingControl
deriving DecidableEq, Repr

def mutateScalingMapRelationFamily :
    ScalingMapRelationFamily →
      CoarseGrainedScalingModel Bool Bool Bool Bool Bool Bool Bool
  | .coarseGrain => changedScalingCoarseGrainModel
  | .rescaleDescription => changedScalingRescaleDescriptionModel
  | .rescaleObservable => changedScalingRescaleObservableModel
  | .rescaleValue => changedScalingRescaleValueModel
  | .microscopicPrediction => changedScalingMicroscopicPredictionModel
  | .effectivePrediction => changedScalingEffectivePredictionModel
  | .regimeSelection => changedScalingRegimeSelectionModel
  | .observableMembership => changedScalingObservableMembershipModel
  | .coarseGrainingControl => changedScalingCoarseGrainingControlModel
  | .rescalingControl => changedScalingRescalingControlModel

theorem selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling :
    (selectedScalingSemanticsContext.EstablishedSectorScalingAt
      true true true (fun observable => observable)) ∧
      selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt := by
  let context := selectedScalingSemanticsContext
  have selected :
      context.SelectedScalingDataAt
        true true true (fun observable => observable) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have step :
      context.ScalingStepApplicableAt true true true := by
    simp [context, selectedScalingSemanticsContext, ScalingStepApplicableAt]
  have bridge :
      context.ScalingBridgeAt
        true true true (fun observable => observable) := by
    intro _step observable inSector
    cases observable <;>
      simp_all [context, selectedScalingSemanticsContext,
        PredictionScalingAt, effectiveAt]
  have established :=
    context.controlled_step_and_bridge_establish_sector_scaling
      true true true (fun observable => observable) selected step
        ⟨true, rfl⟩ bridge
  exact
    ⟨established,
      context
        |>.established_sector_scaling_exhibits_nonvacuous_controlled_matching
          true true true (fun observable => observable) established⟩

theorem selected_scaling_route_is_applicable :
    selectedScalingSemanticsContext.ScalingRouteApplicableAt
      true true true (fun observable => observable) :=
  selectedScalingSemanticsContext
    |>.established_sector_scaling_exposes_complete_route
      true true true (fun observable => observable)
      selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.1

theorem selected_scaling_model_realizes_ordinary_structural_explanation :
    selectedScalingSemanticsContext
      |>.DirectStructuralSelectedSectorScaleMatchingExplanationAt
        selectedScalingSemanticsModel :=
  selectedScalingSemanticsContext
    |>.applicable_route_realizes_structural_sector_scale_matching
      true true true (fun observable => observable)
      selected_scaling_route_is_applicable

def absentCoarseGrainedScalingDerivation : Unit → Prop :=
  fun _ => False

/--
The complete output-led result and ordinary route explanation do not
reconstruct a missing paper-local source derivation.
-/
theorem
    complete_scaling_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    selectedScalingSemanticsContext.EstablishedSectorScalingAt
        true true true (fun observable => observable) ∧
      (selectedScalingSemanticsContext
        |>.DirectStructuralSelectedSectorScaleMatchingExplanationAt
          selectedScalingSemanticsModel) ∧
        ¬(selectedScalingSemanticsContext
          |>.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
            selectedScalingSemanticsModel ()
              absentCoarseGrainedScalingDerivation) := by
  refine
    ⟨selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.1,
      selected_scaling_model_realizes_ordinary_structural_explanation, ?_⟩
  intro sourceExplanation
  exact
    selectedScalingSemanticsContext
      |>.source_structural_sector_scale_matching_explanation_exposes_derivation
        selectedScalingSemanticsModel sourceExplanation

theorem selected_scaling_data_maps_and_relations_are_not_semantically_inert :
    (¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingMicroscopicDescriptionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingReducedDescriptionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingEffectiveDescriptionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingScaleModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRegimeModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingSectorModel)) ∧
    (¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingCoarseGrainModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRescaleDescriptionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRescaleObservableModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRescaleValueModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingMicroscopicPredictionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingEffectivePredictionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRegimeSelectionModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingObservableMembershipModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingCoarseGrainingControlModel) ∧
      ¬(selectedScalingSemanticsContext
        |>.SelectedCoarseGrainedScalingSemanticsAt
          changedScalingRescalingControlModel)) := by
  constructor
  · constructor
    · intro equality
      have fieldEquality :=
        congrArg (fun model => model.microscopicDescription) equality
      simp [selectedScalingSemanticsModel,
        changedScalingMicroscopicDescriptionModel,
        selectedScalingSemanticsContext, selectedModel,
        scalingModelAt] at fieldEquality
    · constructor
      · intro equality
        have fieldEquality :=
          congrArg (fun model => model.reducedDescription) equality
        simp [selectedScalingSemanticsModel,
          changedScalingReducedDescriptionModel,
          selectedScalingSemanticsContext, selectedModel,
          scalingModelAt] at fieldEquality
      · constructor
        · intro equality
          have fieldEquality :=
            congrArg (fun model => model.effectiveDescription) equality
          simp [selectedScalingSemanticsModel,
            changedScalingEffectiveDescriptionModel,
            selectedScalingSemanticsContext, selectedModel,
            scalingModelAt, effectiveAt]
              at fieldEquality
        · constructor
          · intro equality
            have fieldEquality := congrArg (fun model => model.scale) equality
            simp [selectedScalingSemanticsModel, changedScalingScaleModel,
              selectedScalingSemanticsContext, selectedModel,
              scalingModelAt] at fieldEquality
          · constructor
            · intro equality
              have fieldEquality :=
                congrArg (fun model => model.regime) equality
              simp [selectedScalingSemanticsModel, changedScalingRegimeModel,
                selectedScalingSemanticsContext, selectedModel,
                scalingModelAt] at fieldEquality
            · intro equality
              have fieldEquality :=
                congrArg (fun model => model.sector true) equality
              simp [selectedScalingSemanticsModel, changedScalingSectorModel,
                selectedScalingSemanticsContext, selectedModel,
                scalingModelAt] at fieldEquality
  · constructor
    · intro retained
      unfold SelectedCoarseGrainedScalingSemanticsAt at retained
      have fieldEquality :=
        congrArg (fun model => model.coarseGrain true true) retained
      simp [selectedScalingSemanticsModel, changedScalingCoarseGrainModel,
        selectedScalingSemanticsContext, selectedModel,
        scalingModelAt] at fieldEquality
    · constructor
      · intro retained
        unfold SelectedCoarseGrainedScalingSemanticsAt at retained
        have fieldEquality :=
          congrArg (fun model => model.rescaleDescription true true) retained
        simp [selectedScalingSemanticsModel,
          changedScalingRescaleDescriptionModel,
          selectedScalingSemanticsContext, selectedModel,
          scalingModelAt] at fieldEquality
      · constructor
        · intro retained
          unfold SelectedCoarseGrainedScalingSemanticsAt at retained
          have fieldEquality :=
            congrArg (fun model => model.rescaleObservable true true) retained
          simp [selectedScalingSemanticsModel,
            changedScalingRescaleObservableModel,
            selectedScalingSemanticsContext, selectedModel,
            scalingModelAt] at fieldEquality
        · constructor
          · intro retained
            unfold SelectedCoarseGrainedScalingSemanticsAt at retained
            have fieldEquality :=
              congrArg (fun model => model.rescaleValue true true) retained
            simp [selectedScalingSemanticsModel,
              changedScalingRescaleValueModel,
              selectedScalingSemanticsContext, selectedModel,
              scalingModelAt] at fieldEquality
          · constructor
            · intro retained
              unfold SelectedCoarseGrainedScalingSemanticsAt at retained
              have fieldEquality :=
                congrArg
                  (fun model => model.microscopicPredicts true true true)
                  retained
              simp [selectedScalingSemanticsModel,
                changedScalingMicroscopicPredictionModel,
                selectedScalingSemanticsContext, selectedModel,
                scalingModelAt]
                  at fieldEquality
            · constructor
              · intro retained
                unfold SelectedCoarseGrainedScalingSemanticsAt at retained
                have fieldEquality :=
                  congrArg
                    (fun model => model.effectivePredicts true true true)
                    retained
                simp [selectedScalingSemanticsModel,
                  changedScalingEffectivePredictionModel,
                  selectedScalingSemanticsContext, selectedModel,
                  scalingModelAt]
                    at fieldEquality
              · constructor
                · intro retained
                  unfold SelectedCoarseGrainedScalingSemanticsAt at retained
                  have fieldEquality :=
                    congrArg (fun model => model.regimeSelected true) retained
                  simp [selectedScalingSemanticsModel,
                    changedScalingRegimeSelectionModel,
                    selectedScalingSemanticsContext, selectedModel,
                    scalingModelAt]
                      at fieldEquality
                · constructor
                  · intro retained
                    unfold SelectedCoarseGrainedScalingSemanticsAt at retained
                    have fieldEquality :=
                      congrArg
                        (fun model => model.observableIn true true) retained
                    simp [selectedScalingSemanticsModel,
                      changedScalingObservableMembershipModel,
                      selectedScalingSemanticsContext, selectedModel,
                      scalingModelAt]
                        at fieldEquality
                  · constructor
                    · intro retained
                      unfold SelectedCoarseGrainedScalingSemanticsAt at retained
                      have fieldEquality :=
                        congrArg
                          (fun model =>
                            model.coarseGrainingControlledAt
                              true true true)
                          retained
                      simp [selectedScalingSemanticsModel,
                        changedScalingCoarseGrainingControlModel,
                        selectedScalingSemanticsContext, selectedModel,
                        scalingModelAt]
                          at fieldEquality
                    · intro retained
                      unfold SelectedCoarseGrainedScalingSemanticsAt at retained
                      have fieldEquality :=
                        congrArg
                          (fun model =>
                            model.rescalingControlledAt true true true)
                          retained
                      simp [selectedScalingSemanticsModel,
                        changedScalingRescalingControlModel,
                        selectedScalingSemanticsContext, selectedModel,
                        scalingModelAt]
                          at fieldEquality

theorem all_six_selected_scaling_components_change_route_used_semantics :
    selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
      ¬(changedScalingMicroscopicDescriptionModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingReducedDescriptionModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingEffectiveDescriptionModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingScaleModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingRegimeModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingSectorModel
        |>.SelectedSectorScalingContentAt) := by
  refine
    ⟨selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CoarseGrainedScalingModel.SelectedTransformationContentAt,
      CoarseGrainedScalingModel.SelectedSectorScalingContentAt,
      changedScalingMicroscopicDescriptionModel,
      changedScalingReducedDescriptionModel,
      changedScalingEffectiveDescriptionModel, changedScalingScaleModel,
      changedScalingRegimeModel, changedScalingSectorModel,
      selectedScalingSemanticsModel, selectedScalingSemanticsContext,
      selectedModel, scalingModelAt, effectiveAt]

theorem all_ten_scaling_maps_and_relations_change_route_used_semantics :
    selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
      ¬(changedScalingCoarseGrainModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingRescaleDescriptionModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingRescaleObservableModel
        |>.SelectedSectorScalingContentAt) ∧
      ¬(changedScalingRescaleValueModel
        |>.SelectedSectorScalingContentAt) ∧
      ¬(changedScalingMicroscopicPredictionModel
        |>.SelectedSectorScalingContentAt) ∧
      ¬(changedScalingEffectivePredictionModel
        |>.SelectedSectorScalingContentAt) ∧
      ¬(changedScalingRegimeSelectionModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingObservableMembershipModel
        |>.SelectedSectorScalingContentAt) ∧
      ¬(changedScalingCoarseGrainingControlModel
        |>.SelectedTransformationContentAt) ∧
      ¬(changedScalingRescalingControlModel
        |>.SelectedTransformationContentAt) := by
  refine
    ⟨selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CoarseGrainedScalingModel.SelectedTransformationContentAt,
      CoarseGrainedScalingModel.SelectedSectorScalingContentAt,
      changedScalingCoarseGrainModel,
      changedScalingRescaleDescriptionModel,
      changedScalingRescaleObservableModel, changedScalingRescaleValueModel,
      changedScalingMicroscopicPredictionModel,
      changedScalingEffectivePredictionModel,
      changedScalingRegimeSelectionModel,
      changedScalingObservableMembershipModel,
      changedScalingCoarseGrainingControlModel,
      changedScalingRescalingControlModel,
      selectedScalingSemanticsModel, selectedScalingSemanticsContext,
      selectedModel, scalingModelAt, effectiveAt]

theorem
    every_selected_scaling_index_directly_changes_nonvacuous_controlled_scaling :
    ∀ index : SelectedScalingIndex,
      selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
        ¬((mutateSelectedScalingIndex index)
          |>.NonvacuousControlledSectorScalingAt) := by
  intro index
  constructor
  · exact
      selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.2
  · cases index <;>
      simp [
        CoarseGrainedScalingModel.NonvacuousControlledSectorScalingAt,
        CoarseGrainedScalingModel.SelectedTransformationContentAt,
        CoarseGrainedScalingModel.SelectedSectorScalingContentAt,
        mutateSelectedScalingIndex,
        changedScalingMicroscopicDescriptionModel,
        changedScalingReducedDescriptionModel,
        changedScalingEffectiveDescriptionModel, changedScalingScaleModel,
        changedScalingRegimeModel, changedScalingSectorModel,
        selectedScalingSemanticsModel, selectedScalingSemanticsContext,
        selectedModel, scalingModelAt, effectiveAt]

theorem
    every_scaling_map_relation_family_directly_changes_nonvacuous_controlled_scaling :
    ∀ relation : ScalingMapRelationFamily,
      selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
        ¬((mutateScalingMapRelationFamily relation)
          |>.NonvacuousControlledSectorScalingAt) := by
  intro relation
  constructor
  · exact
      selected_scaling_model_realizes_nonvacuous_controlled_sector_scaling.2
  · cases relation <;>
      simp [
        CoarseGrainedScalingModel.NonvacuousControlledSectorScalingAt,
        CoarseGrainedScalingModel.SelectedTransformationContentAt,
        CoarseGrainedScalingModel.SelectedSectorScalingContentAt,
        mutateScalingMapRelationFamily,
        changedScalingCoarseGrainModel,
        changedScalingRescaleDescriptionModel,
        changedScalingRescaleObservableModel, changedScalingRescaleValueModel,
        changedScalingMicroscopicPredictionModel,
        changedScalingEffectivePredictionModel,
        changedScalingRegimeSelectionModel,
        changedScalingObservableMembershipModel,
        changedScalingCoarseGrainingControlModel,
        changedScalingRescalingControlModel,
        selectedScalingSemanticsModel, selectedScalingSemanticsContext,
        selectedModel, scalingModelAt, effectiveAt]

theorem
    all_sixteen_scaling_components_directly_change_nonvacuous_controlled_scaling :
    (∀ index : SelectedScalingIndex,
      selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
        ¬((mutateSelectedScalingIndex index)
          |>.NonvacuousControlledSectorScalingAt)) ∧
      (∀ relation : ScalingMapRelationFamily,
        selectedScalingSemanticsModel.NonvacuousControlledSectorScalingAt ∧
          ¬((mutateScalingMapRelationFamily relation)
            |>.NonvacuousControlledSectorScalingAt)) :=
  ⟨every_selected_scaling_index_directly_changes_nonvacuous_controlled_scaling,
    every_scaling_map_relation_family_directly_changes_nonvacuous_controlled_scaling⟩

inductive PhysicalScalingMicroscopicDescription where
  | criticalIsingLattice
  | randomlyStirredIncompressibleFluid
deriving DecidableEq, Repr

inductive PhysicalScalingReducedDescription where
  | selectedBlockSpinCell
  | alternativeBlockSpinCell
  | eliminatedHydrodynamicMomentumShell
  | uncontrolledReduction
deriving DecidableEq, Repr

inductive PhysicalScalingEffectiveDescription where
  | restoredCriticalIsingModel
  | alternativeCriticalIsingModel
  | rescaledStochasticHydrodynamics
  | uncontrolledEffectiveDescription
deriving DecidableEq, Repr

inductive PhysicalScalingScale where
  | selectedKadanoffCellScale
  | alternativeKadanoffCellScale
  | selectedHydrodynamicMomentumShell
deriving DecidableEq, Repr

inductive PhysicalScalingRegime where
  | equilibriumCriticalScaling
  | stochasticInfraredHydrodynamics
deriving DecidableEq, Repr

inductive PhysicalScalingObservable where
  | singularFreeEnergy
  | longDistanceSpinCorrelation
  | dynamicVelocityCorrelation
  | rescaledSingularFreeEnergy
  | rescaledSpinCorrelation
  | rescaledDynamicVelocityCorrelation
  | excludedMicroscopicEnergyDensity
deriving DecidableEq, Repr

inductive PhysicalScalingValue where
  | singularFreeEnergyValue
  | longDistanceSpinCorrelationValue
  | dynamicVelocitySpectrumValue
  | restoredSingularFreeEnergyValue
  | restoredSpinCorrelationValue
  | rescaledDynamicVelocitySpectrumValue
  | excludedMicroscopicEnergyValue
deriving DecidableEq, Repr

def physicalKadanoffBlockScalingContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue where
  selectedMicroscopicDescription := .criticalIsingLattice
  selectedScale := .selectedKadanoffCellScale
  selectedRegime := .equilibriumCriticalScaling
  selectedSector := fun observable =>
    match observable with
    | .singularFreeEnergy | .longDistanceSpinCorrelation => True
    | _ => False
  coarseGrain := fun scale description =>
    match scale, description with
    | .selectedKadanoffCellScale, .criticalIsingLattice =>
        .selectedBlockSpinCell
    | .alternativeKadanoffCellScale, .criticalIsingLattice =>
        .alternativeBlockSpinCell
    | .selectedHydrodynamicMomentumShell,
        .randomlyStirredIncompressibleFluid =>
        .eliminatedHydrodynamicMomentumShell
    | _, _ => .uncontrolledReduction
  rescaleDescription := fun scale reduced =>
    match scale, reduced with
    | .selectedKadanoffCellScale, .selectedBlockSpinCell =>
        .restoredCriticalIsingModel
    | .alternativeKadanoffCellScale, .alternativeBlockSpinCell =>
        .alternativeCriticalIsingModel
    | .selectedHydrodynamicMomentumShell,
        .eliminatedHydrodynamicMomentumShell =>
        .rescaledStochasticHydrodynamics
    | _, _ => .uncontrolledEffectiveDescription
  rescaleObservable := fun scale observable =>
    match scale, observable with
    | .selectedKadanoffCellScale, .singularFreeEnergy =>
        .rescaledSingularFreeEnergy
    | .selectedKadanoffCellScale, .rescaledSingularFreeEnergy =>
        .singularFreeEnergy
    | .selectedKadanoffCellScale, .longDistanceSpinCorrelation =>
        .rescaledSpinCorrelation
    | .selectedKadanoffCellScale, .rescaledSpinCorrelation =>
        .longDistanceSpinCorrelation
    | .selectedHydrodynamicMomentumShell, .dynamicVelocityCorrelation =>
        .rescaledDynamicVelocityCorrelation
    | .selectedHydrodynamicMomentumShell,
        .rescaledDynamicVelocityCorrelation =>
        .dynamicVelocityCorrelation
    | _, observable => observable
  rescaleValue := fun scale value =>
    match scale, value with
    | .selectedKadanoffCellScale, .singularFreeEnergyValue =>
        .restoredSingularFreeEnergyValue
    | .selectedKadanoffCellScale, .restoredSingularFreeEnergyValue =>
        .singularFreeEnergyValue
    | .selectedKadanoffCellScale, .longDistanceSpinCorrelationValue =>
        .restoredSpinCorrelationValue
    | .selectedKadanoffCellScale, .restoredSpinCorrelationValue =>
        .longDistanceSpinCorrelationValue
    | .selectedHydrodynamicMomentumShell, .dynamicVelocitySpectrumValue =>
        .rescaledDynamicVelocitySpectrumValue
    | .selectedHydrodynamicMomentumShell,
        .rescaledDynamicVelocitySpectrumValue =>
        .dynamicVelocitySpectrumValue
    | _, value => value
  microscopicPredicts := fun description observable value =>
    match description, observable, value with
    | .criticalIsingLattice, .singularFreeEnergy,
        .singularFreeEnergyValue => True
    | .criticalIsingLattice, .longDistanceSpinCorrelation,
        .longDistanceSpinCorrelationValue => True
    | .criticalIsingLattice, .excludedMicroscopicEnergyDensity,
        .excludedMicroscopicEnergyValue => True
    | .randomlyStirredIncompressibleFluid, .dynamicVelocityCorrelation,
        .dynamicVelocitySpectrumValue => True
    | _, _, _ => False
  effectivePredicts := fun description observable value =>
    match description, observable, value with
    | .restoredCriticalIsingModel, .rescaledSingularFreeEnergy,
        .restoredSingularFreeEnergyValue => True
    | .restoredCriticalIsingModel, .rescaledSpinCorrelation,
        .restoredSpinCorrelationValue => True
    | .rescaledStochasticHydrodynamics, .rescaledDynamicVelocityCorrelation,
        .rescaledDynamicVelocitySpectrumValue => True
    | _, _, _ => False
  regimeSelected := fun _ => True
  observableIn := fun observable regime =>
    match observable, regime with
    | .singularFreeEnergy, .equilibriumCriticalScaling => True
    | .longDistanceSpinCorrelation, .equilibriumCriticalScaling => True
    | .excludedMicroscopicEnergyDensity, .equilibriumCriticalScaling => True
    | .dynamicVelocityCorrelation, .stochasticInfraredHydrodynamics => True
    | _, _ => False
  coarseGrainingControlledAt := fun description scale regime =>
    match description, scale, regime with
    | .criticalIsingLattice, .selectedKadanoffCellScale,
        .equilibriumCriticalScaling => True
    | .randomlyStirredIncompressibleFluid,
        .selectedHydrodynamicMomentumShell,
        .stochasticInfraredHydrodynamics => True
    | _, _, _ => False
  rescalingControlledAt := fun description scale regime =>
    match description, scale, regime with
    | .selectedBlockSpinCell, .selectedKadanoffCellScale,
        .equilibriumCriticalScaling => True
    | .eliminatedHydrodynamicMomentumShell,
        .selectedHydrodynamicMomentumShell,
        .stochasticInfraredHydrodynamics => True
    | _, _, _ => False

def physicalKadanoffBlockScalingModel :=
  physicalKadanoffBlockScalingContext.selectedModel

def physicalBlockWithoutCoarseGrainingControlContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    coarseGrainingControlledAt := fun description scale regime =>
      match description, scale, regime with
      | .randomlyStirredIncompressibleFluid,
          .selectedHydrodynamicMomentumShell,
          .stochasticInfraredHydrodynamics => True
      | _, _, _ => False }

def physicalBlockWithoutCoarseGrainingControlModel :=
  physicalBlockWithoutCoarseGrainingControlContext.selectedModel

def physicalBlockWithoutRescalingControlContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    rescalingControlledAt := fun description scale regime =>
      match description, scale, regime with
      | .eliminatedHydrodynamicMomentumShell,
          .selectedHydrodynamicMomentumShell,
          .stochasticInfraredHydrodynamics => True
      | _, _, _ => False }

def physicalBlockWithoutRescalingControlModel :=
  physicalBlockWithoutRescalingControlContext.selectedModel

def physicalBlockWithoutPredictionMatchingContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    effectivePredicts := fun description observable value =>
      match description, observable, value with
      | .rescaledStochasticHydrodynamics,
          .rescaledDynamicVelocityCorrelation,
          .rescaledDynamicVelocitySpectrumValue => True
      | _, _, _ => False }

def physicalBlockWithoutPredictionMatchingModel :=
  physicalBlockWithoutPredictionMatchingContext.selectedModel

def physicalEmptyCriticalObservableSectorContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    selectedSector := fun _ => False }

def physicalEmptyCriticalObservableSectorModel :=
  physicalEmptyCriticalObservableSectorContext.selectedModel

def physicalUncontrolledAlternativeBlockScaleContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    selectedScale := .alternativeKadanoffCellScale }

def physicalUncontrolledAlternativeBlockScaleModel :=
  physicalUncontrolledAlternativeBlockScaleContext.selectedModel

def dynamicHydrodynamicShellScalingControlContext :
    CoarseGrainedScalingContext
      PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
      PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue :=
  { physicalKadanoffBlockScalingContext with
    selectedMicroscopicDescription := .randomlyStirredIncompressibleFluid
    selectedScale := .selectedHydrodynamicMomentumShell
    selectedRegime := .stochasticInfraredHydrodynamics
    selectedSector := fun observable =>
      match observable with
      | .dynamicVelocityCorrelation => True
      | _ => False }

def dynamicHydrodynamicShellScalingControlModel :=
  dynamicHydrodynamicShellScalingControlContext.selectedModel

theorem
    coarse_graining_distinguishes_block_spins_shells_scales_observables_and_reexpressed_predictions :
    physicalKadanoffBlockScalingModel.microscopicDescription ≠
        dynamicHydrodynamicShellScalingControlModel.microscopicDescription ∧
      physicalKadanoffBlockScalingModel.reducedDescription ≠
          dynamicHydrodynamicShellScalingControlModel.reducedDescription ∧
        physicalKadanoffBlockScalingModel.effectiveDescription ≠
            dynamicHydrodynamicShellScalingControlModel.effectiveDescription ∧
          physicalKadanoffBlockScalingModel.scale ≠
              dynamicHydrodynamicShellScalingControlModel.scale ∧
            physicalKadanoffBlockScalingModel.regime ≠
                dynamicHydrodynamicShellScalingControlModel.regime ∧
              physicalKadanoffBlockScalingModel.sector .singularFreeEnergy ∧
                physicalKadanoffBlockScalingModel.sector
                    .longDistanceSpinCorrelation ∧
                  ¬physicalKadanoffBlockScalingModel.sector
                      .dynamicVelocityCorrelation ∧
                    dynamicHydrodynamicShellScalingControlModel.sector
                        .dynamicVelocityCorrelation ∧
                      ¬dynamicHydrodynamicShellScalingControlModel.sector
                          .singularFreeEnergy ∧
                        physicalKadanoffBlockScalingModel.rescaleObservable
                            .selectedKadanoffCellScale .singularFreeEnergy ≠
                              .singularFreeEnergy ∧
                          physicalKadanoffBlockScalingModel.rescaleValue
                              .selectedKadanoffCellScale
                                .singularFreeEnergyValue ≠
                                  .singularFreeEnergyValue ∧
                            physicalKadanoffBlockScalingModel.microscopicPredicts
                                .criticalIsingLattice .singularFreeEnergy
                                  .singularFreeEnergyValue ∧
                              physicalKadanoffBlockScalingModel.effectivePredicts
                                  .restoredCriticalIsingModel
                                    .rescaledSingularFreeEnergy
                                      .restoredSingularFreeEnergyValue ∧
                                ¬physicalKadanoffBlockScalingModel.effectivePredicts
                                    .restoredCriticalIsingModel
                                      .singularFreeEnergy
                                        .singularFreeEnergyValue ∧
                                  ¬physicalBlockWithoutCoarseGrainingControlModel.coarseGrainingControlledAt
                                      .criticalIsingLattice
                                        .selectedKadanoffCellScale
                                          .equilibriumCriticalScaling ∧
                                    ¬physicalBlockWithoutCoarseGrainingControlModel.NonvacuousControlledSectorScalingAt ∧
                                      ¬physicalBlockWithoutRescalingControlModel.rescalingControlledAt
                                          .selectedBlockSpinCell
                                            .selectedKadanoffCellScale
                                              .equilibriumCriticalScaling ∧
                                        ¬physicalBlockWithoutRescalingControlModel.NonvacuousControlledSectorScalingAt ∧
                                          physicalBlockWithoutPredictionMatchingModel.SelectedTransformationContentAt ∧
                                            ¬physicalBlockWithoutPredictionMatchingModel.NonvacuousControlledSectorScalingAt ∧
                                              ¬physicalEmptyCriticalObservableSectorModel.NonvacuousControlledSectorScalingAt ∧
                                                ¬physicalUncontrolledAlternativeBlockScaleModel.NonvacuousControlledSectorScalingAt ∧
                                                  physicalKadanoffBlockScalingContext.EstablishedSectorScalingAt
                                                      .criticalIsingLattice
                                                        .selectedKadanoffCellScale
                                                          .equilibriumCriticalScaling
                                                            physicalKadanoffBlockScalingContext.selectedSector ∧
                                                    dynamicHydrodynamicShellScalingControlContext.EstablishedSectorScalingAt
                                                        .randomlyStirredIncompressibleFluid
                                                          .selectedHydrodynamicMomentumShell
                                                            .stochasticInfraredHydrodynamics
                                                              dynamicHydrodynamicShellScalingControlContext.selectedSector ∧
                                                      physicalKadanoffBlockScalingContext.toReexpressedScaleMatchingContext.MatchedAt
                                                          .criticalIsingLattice
                                                            .selectedKadanoffCellScale
                                                              .equilibriumCriticalScaling
                                                                physicalKadanoffBlockScalingContext.selectedSector ∧
                                                        dynamicHydrodynamicShellScalingControlContext.toReexpressedScaleMatchingContext.MatchedAt
                                                            .randomlyStirredIncompressibleFluid
                                                              .selectedHydrodynamicMomentumShell
                                                                .stochasticInfraredHydrodynamics
                                                                  dynamicHydrodynamicShellScalingControlContext.selectedSector := by
  have blockEstablished :
      physicalKadanoffBlockScalingContext.EstablishedSectorScalingAt
        .criticalIsingLattice .selectedKadanoffCellScale
          .equilibriumCriticalScaling
            physicalKadanoffBlockScalingContext.selectedSector := by
    unfold EstablishedSectorScalingAt
    constructor
    · rfl
    constructor
    · simp [CoarseGrainedScalingModel.SelectedTransformationContentAt,
        physicalKadanoffBlockScalingContext, scalingModelAt, effectiveAt]
    constructor
    · exact ⟨.singularFreeEnergy, trivial⟩
    intro observable inSector
    cases observable <;>
      simp_all [physicalKadanoffBlockScalingContext,
        scalingModelAt, effectiveAt]
    all_goals
      intro value
      cases value <;> simp
  have dynamicEstablished :
      dynamicHydrodynamicShellScalingControlContext.EstablishedSectorScalingAt
        .randomlyStirredIncompressibleFluid
          .selectedHydrodynamicMomentumShell
            .stochasticInfraredHydrodynamics
              dynamicHydrodynamicShellScalingControlContext.selectedSector := by
    unfold EstablishedSectorScalingAt
    constructor
    · rfl
    constructor
    · simp [CoarseGrainedScalingModel.SelectedTransformationContentAt,
        dynamicHydrodynamicShellScalingControlContext,
        physicalKadanoffBlockScalingContext, scalingModelAt, effectiveAt]
    constructor
    · exact ⟨.dynamicVelocityCorrelation, trivial⟩
    intro observable inSector
    cases observable <;>
      simp_all [dynamicHydrodynamicShellScalingControlContext,
        physicalKadanoffBlockScalingContext, scalingModelAt, effectiveAt]
    all_goals
      intro value
      cases value <;> simp
  have blockMatching :=
    physicalKadanoffBlockScalingContext
      |>.established_sector_scaling_establishes_reexpressed_scale_matching
        .criticalIsingLattice .selectedKadanoffCellScale
          .equilibriumCriticalScaling
            physicalKadanoffBlockScalingContext.selectedSector blockEstablished
  have dynamicMatching :=
    dynamicHydrodynamicShellScalingControlContext
      |>.established_sector_scaling_establishes_reexpressed_scale_matching
        .randomlyStirredIncompressibleFluid
          .selectedHydrodynamicMomentumShell
            .stochasticInfraredHydrodynamics
              dynamicHydrodynamicShellScalingControlContext.selectedSector
                dynamicEstablished
  have noPredictionMatching :
      ¬physicalBlockWithoutPredictionMatchingModel.NonvacuousControlledSectorScalingAt := by
    intro nonvacuous
    have prediction :=
      (nonvacuous.2.2 .singularFreeEnergy trivial).2
        .singularFreeEnergyValue
    simp [physicalBlockWithoutPredictionMatchingModel,
      physicalBlockWithoutPredictionMatchingContext,
      physicalKadanoffBlockScalingContext,
      selectedModel, scalingModelAt, effectiveAt] at prediction
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    trivial, trivial, id, trivial, id, by decide, by decide,
    trivial, trivial, id, id, ?_, id, ?_, ?_,
    noPredictionMatching, ?_, ?_, blockEstablished,
    dynamicEstablished, blockMatching, dynamicMatching⟩
  · intro nonvacuous
    exact nonvacuous.1.2.2.2.1
  · intro nonvacuous
    exact nonvacuous.1.2.2.2.2
  · simp [CoarseGrainedScalingModel.SelectedTransformationContentAt,
      physicalBlockWithoutPredictionMatchingModel,
      physicalBlockWithoutPredictionMatchingContext,
      physicalKadanoffBlockScalingContext,
      selectedModel, scalingModelAt, effectiveAt]
  · intro nonvacuous
    exact nonvacuous.2.1.choose_spec
  · intro nonvacuous
    exact nonvacuous.1.2.2.2.1

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalScalingSource where
  | kadanoff1966
  | forsterNelsonStephen1977
deriving DecidableEq, Repr

inductive PhysicalScalingDerivation where
  | twoValuedCriticalCellAndNeighborClosure
  | transverseStochasticFluidAndDynamicMomentumShell
deriving DecidableEq, Repr

inductive PhysicalFluidForcingClass where
  | thermalModelA
  | constantModelB
  | bandLimitedModelC
deriving DecidableEq, Repr

inductive PhysicalScalingSourceBranch where
  | kadanoffSeparatedCriticalCell
  | kadanoffTwoValuedCellAndEffectiveField
  | kadanoffNearestNeighborFreeEnergyAndCorrelation
  | kadanoffConditionalExponentIdentity
  | kadanoffLogarithmicRegularCompensation
  | fnsTransverseIncompressibleProjector
  | fnsDistinctForcingUniversalityClasses
  | fnsDynamicShellAndGalileanVertex
  | fnsThermalEquilibriumNoiseRelation
  | fnsDimensionDependentCriticalClasses
deriving DecidableEq, Repr

inductive PhysicalScalingScopeClaim where
  | kadanoffCellLiesBetweenLatticeAndCoherenceLengths
  | kadanoffCellSpinIsTwoValuedWithNearestNeighborClosure
  | kadanoffSingularScalingRequiresItsModelAssumptions
  | logarithmicBranchNeedsSeparateRegularCancellation
  | fnsIncompressibilityRequiresTransverseNoise
  | fnsThermalAndConstantNoiseHaveDifferentCriticalDimensions
  | fnsGalileanSymmetryProtectsTheAdvectiveVertex
  | fnsEquilibriumNoiseRelationRequiresThermalForcing
  | blockTransformationIsAnExactMicroscopicSemigroup
  | dubiousRegularityProvesEqualLogarithmicAmplitudes
  | constantRandomStirringAutomaticallySatisfiesFluctuationDissipation
  | galileanProtectionPreventsViscosityRenormalization
  | oneDimensionalIncompressibleFluidIsTheBurgersEquation
  | infraredDynamicRGSolvesFullyDevelopedUltravioletTurbulence
deriving DecidableEq, Repr

abbrev PhysicalSharedScalingModel :=
  CoarseGrainedScalingModel
    PhysicalScalingMicroscopicDescription PhysicalScalingReducedDescription
      PhysicalScalingEffectiveDescription PhysicalScalingScale
        PhysicalScalingRegime PhysicalScalingObservable PhysicalScalingValue

/-- Static cell scaling and dynamical shell scaling retain different values. -/
structure PhysicalScalingSourceReadout where
  source : PhysicalScalingSource
  derivation : PhysicalScalingDerivation
  branch : PhysicalScalingSourceBranch
  model : PhysicalSharedScalingModel
  forcingClass : PhysicalFluidForcingClass
  latticeSpacingValue : Real
  blockSideLengthValue : Real
  coherenceLengthValue : Real
  spatialDimensionValue : Nat
  blockSiteCountValue : Nat
  blockSpinValue : Int
  averageCellSpinValue : Real
  microscopicCellSpinSumValue : Real
  externalFieldValue : Real
  effectiveFieldValue : Real
  regularCellFreeEnergyValue : Real
  neighborInteractionFreeEnergyValue : Real
  effectiveCellFreeEnergyValue : Real
  microscopicFreeEnergyValue : Real
  microscopicCorrelationValue : Real
  effectiveCorrelationValue : Real
  microscopicCorrelationDistanceValue : Real
  effectiveCorrelationDistanceValue : Real
  coherenceExponentValue : Real
  susceptibilityExponentValue : Real
  magnetizationExponentValue : Real
  logarithmicScaleContributionValue : Real
  regularLogarithmicCompensationValue : Real
  logarithmicResidualValue : Real
  aboveCriticalLogAmplitudeValue : Real
  belowCriticalLogAmplitudeValue : Real
  waveVectorXValue : Real
  waveVectorYValue : Real
  waveVectorSquareValue : Real
  velocityXValue : Real
  velocityYValue : Real
  transverseProjectorXXValue : Real
  transverseProjectorXYValue : Real
  transverseProjectorYYValue : Real
  noiseStrengthValue : Real
  thermalForceAtWaveVectorValue : Real
  constantForceAtWaveVectorValue : Real
  thermalForceAtZeroMomentumValue : Real
  constantForceAtZeroMomentumValue : Real
  bareViscosityValue : Real
  renormalizedViscosityValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  fluidDensityValue : Real
  ultravioletCutoffValue : Real
  scaleFactorValue : Real
  eliminatedShellMomentumValue : Real
  retainedInfraredMomentumValue : Real
  dynamicExponentValue : Nat
  frequencyRescalingValue : Real
  bareAdvectiveVertexValue : Real
  renormalizedAdvectiveVertexValue : Real
  thermalCriticalDimensionValue : Nat
  constantNoiseCriticalDimensionValue : Nat
  oneDimensionalIncompressibleModeCountValue : Nat
  burgersScalarModeCountValue : Nat
  twoValuedCellAssumptionRetained : Bool
  nearestNeighborClosureAssumed : Bool
  additionalLongRangeCellInteractionRetained : Bool
  dubiousEffectiveCouplingRegularityEstablished : Bool
  equalLogarithmicAmplitudesEstablished : Bool
  exactMicroscopicDecimationClaimed : Bool
  forcingWhiteInTime : Bool
  forcingGaussian : Bool
  transverseProjectionRetained : Bool
  thermalEquilibriumAssumptionSupplied : Bool
  bandLimitedNoiseFlowsToThermalInfraredClass : Bool
  galileanVertexProtected : Bool
  viscosityRenormalizationAllowed : Bool
  fullyDevelopedUltravioletTurbulenceSolved : Bool

def PhysicalKadanoffSeparatedCriticalCellAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .kadanoff1966 ∧
    readout.derivation = .twoValuedCriticalCellAndNeighborClosure ∧
      readout.branch = .kadanoffSeparatedCriticalCell ∧
        readout.model = physicalKadanoffBlockScalingModel ∧
          0 < readout.latticeSpacingValue ∧
            readout.latticeSpacingValue < readout.blockSideLengthValue ∧
              readout.blockSideLengthValue < readout.coherenceLengthValue ∧
                0 < readout.spatialDimensionValue ∧
                  (readout.blockSiteCountValue : Real) =
                    readout.blockSideLengthValue ^ readout.spatialDimensionValue

def PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .kadanoff1966 ∧
    readout.derivation = .twoValuedCriticalCellAndNeighborClosure ∧
      readout.branch = .kadanoffTwoValuedCellAndEffectiveField ∧
        readout.model = physicalKadanoffBlockScalingModel ∧
          (readout.blockSpinValue = 1 ∨ readout.blockSpinValue = -1) ∧
            readout.microscopicCellSpinSumValue =
                (readout.blockSpinValue : Real) * readout.averageCellSpinValue *
                  (readout.blockSiteCountValue : Real) ∧
              readout.effectiveFieldValue =
                  readout.externalFieldValue * readout.averageCellSpinValue *
                    (readout.blockSiteCountValue : Real) ∧
                readout.twoValuedCellAssumptionRetained = true

def PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .kadanoff1966 ∧
    readout.derivation = .twoValuedCriticalCellAndNeighborClosure ∧
      readout.branch = .kadanoffNearestNeighborFreeEnergyAndCorrelation ∧
        readout.model = physicalKadanoffBlockScalingModel ∧
          readout.microscopicFreeEnergyValue =
              readout.regularCellFreeEnergyValue +
                ((readout.spatialDimensionValue : Real) *
                    readout.neighborInteractionFreeEnergyValue +
                  readout.effectiveCellFreeEnergyValue) /
                    readout.blockSideLengthValue ^ readout.spatialDimensionValue ∧
            readout.microscopicCorrelationValue =
                readout.averageCellSpinValue ^ 2 *
                  readout.effectiveCorrelationValue ∧
              readout.microscopicCorrelationDistanceValue =
                  readout.blockSideLengthValue *
                    readout.effectiveCorrelationDistanceValue ∧
                readout.nearestNeighborClosureAssumed = true ∧
                  readout.additionalLongRangeCellInteractionRetained = false

def PhysicalKadanoffConditionalExponentIdentityAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .kadanoff1966 ∧
    readout.derivation = .twoValuedCriticalCellAndNeighborClosure ∧
      readout.branch = .kadanoffConditionalExponentIdentity ∧
        readout.model = physicalKadanoffBlockScalingModel ∧
          (readout.spatialDimensionValue : Real) * readout.coherenceExponentValue =
              readout.susceptibilityExponentValue +
                2 * readout.magnetizationExponentValue ∧
            readout.nearestNeighborClosureAssumed = true ∧
              readout.exactMicroscopicDecimationClaimed = false

def PhysicalKadanoffLogarithmicRegularCompensationAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .kadanoff1966 ∧
    readout.derivation = .twoValuedCriticalCellAndNeighborClosure ∧
      readout.branch = .kadanoffLogarithmicRegularCompensation ∧
        readout.model = physicalKadanoffBlockScalingModel ∧
          readout.logarithmicScaleContributionValue ≠ 0 ∧
            readout.logarithmicScaleContributionValue +
                readout.regularLogarithmicCompensationValue =
              readout.logarithmicResidualValue ∧
              readout.logarithmicResidualValue = 0 ∧
                readout.aboveCriticalLogAmplitudeValue ≠
                    readout.belowCriticalLogAmplitudeValue ∧
                  readout.dubiousEffectiveCouplingRegularityEstablished = false ∧
                    readout.equalLogarithmicAmplitudesEstablished = false

def PhysicalFNSTransverseIncompressibleProjectorAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 ∧
    readout.derivation = .transverseStochasticFluidAndDynamicMomentumShell ∧
      readout.branch = .fnsTransverseIncompressibleProjector ∧
        readout.model = dynamicHydrodynamicShellScalingControlModel ∧
          0 < readout.waveVectorSquareValue ∧
            readout.waveVectorSquareValue =
                readout.waveVectorXValue ^ 2 + readout.waveVectorYValue ^ 2 ∧
              readout.waveVectorXValue * readout.velocityXValue +
                  readout.waveVectorYValue * readout.velocityYValue = 0 ∧
                readout.transverseProjectorXXValue =
                    1 - readout.waveVectorXValue ^ 2 / readout.waveVectorSquareValue ∧
                  readout.transverseProjectorXYValue =
                      -(readout.waveVectorXValue * readout.waveVectorYValue) /
                        readout.waveVectorSquareValue ∧
                    readout.transverseProjectorYYValue =
                        1 - readout.waveVectorYValue ^ 2 /
                          readout.waveVectorSquareValue ∧
                      readout.transverseProjectionRetained = true

def PhysicalFNSDistinctForcingUniversalityClassesAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 ∧
    readout.derivation = .transverseStochasticFluidAndDynamicMomentumShell ∧
      readout.branch = .fnsDistinctForcingUniversalityClasses ∧
        readout.model = dynamicHydrodynamicShellScalingControlModel ∧
          0 < readout.noiseStrengthValue ∧
            readout.thermalForceAtWaveVectorValue =
                readout.noiseStrengthValue * readout.waveVectorSquareValue ∧
              readout.constantForceAtWaveVectorValue = readout.noiseStrengthValue ∧
                readout.thermalForceAtZeroMomentumValue = 0 ∧
                  readout.constantForceAtZeroMomentumValue =
                      readout.noiseStrengthValue ∧
                    readout.forcingWhiteInTime = true ∧
                      readout.forcingGaussian = true ∧
                        readout.bandLimitedNoiseFlowsToThermalInfraredClass = true

def PhysicalFNSDynamicShellAndGalileanVertexAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 ∧
    readout.derivation = .transverseStochasticFluidAndDynamicMomentumShell ∧
      readout.branch = .fnsDynamicShellAndGalileanVertex ∧
        readout.model = dynamicHydrodynamicShellScalingControlModel ∧
          1 < readout.scaleFactorValue ∧
            0 < readout.ultravioletCutoffValue ∧
              readout.ultravioletCutoffValue / readout.scaleFactorValue <
                  readout.eliminatedShellMomentumValue ∧
                readout.eliminatedShellMomentumValue <
                    readout.ultravioletCutoffValue ∧
                  readout.retainedInfraredMomentumValue <
                      readout.ultravioletCutoffValue / readout.scaleFactorValue ∧
                    readout.frequencyRescalingValue =
                        readout.scaleFactorValue ^ readout.dynamicExponentValue ∧
                      readout.renormalizedAdvectiveVertexValue =
                          readout.bareAdvectiveVertexValue ∧
                        readout.renormalizedViscosityValue ≠
                            readout.bareViscosityValue ∧
                          readout.galileanVertexProtected = true ∧
                            readout.viscosityRenormalizationAllowed = true

def PhysicalFNSThermalEquilibriumNoiseRelationAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 ∧
    readout.derivation = .transverseStochasticFluidAndDynamicMomentumShell ∧
      readout.branch = .fnsThermalEquilibriumNoiseRelation ∧
        readout.model = dynamicHydrodynamicShellScalingControlModel ∧
          readout.forcingClass = .thermalModelA ∧
            0 < readout.fluidDensityValue ∧
              readout.noiseStrengthValue =
                  readout.bareViscosityValue * readout.boltzmannConstantValue *
                    readout.temperatureValue / readout.fluidDensityValue ∧
                readout.thermalEquilibriumAssumptionSupplied = true

def PhysicalFNSDimensionDependentCriticalClassesAt
    (readout : PhysicalScalingSourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 ∧
    readout.derivation = .transverseStochasticFluidAndDynamicMomentumShell ∧
      readout.branch = .fnsDimensionDependentCriticalClasses ∧
        readout.model = dynamicHydrodynamicShellScalingControlModel ∧
          readout.thermalCriticalDimensionValue = 2 ∧
            readout.constantNoiseCriticalDimensionValue = 4 ∧
              readout.oneDimensionalIncompressibleModeCountValue = 0 ∧
                readout.burgersScalarModeCountValue = 1 ∧
                  readout.fullyDevelopedUltravioletTurbulenceSolved = false

def physicalKadanoffSeparatedCellReadout : PhysicalScalingSourceReadout where
  source := .kadanoff1966
  derivation := .twoValuedCriticalCellAndNeighborClosure
  branch := .kadanoffSeparatedCriticalCell
  model := physicalKadanoffBlockScalingModel
  forcingClass := .thermalModelA
  latticeSpacingValue := 1
  blockSideLengthValue := 4
  coherenceLengthValue := 32
  spatialDimensionValue := 2
  blockSiteCountValue := 16
  blockSpinValue := 1
  averageCellSpinValue := 1 / 2
  microscopicCellSpinSumValue := 8
  externalFieldValue := 1 / 8
  effectiveFieldValue := 1
  regularCellFreeEnergyValue := 1 / 4
  neighborInteractionFreeEnergyValue := 1
  effectiveCellFreeEnergyValue := 6
  microscopicFreeEnergyValue := 3 / 4
  microscopicCorrelationValue := 1 / 16
  effectiveCorrelationValue := 1 / 4
  microscopicCorrelationDistanceValue := 16
  effectiveCorrelationDistanceValue := 4
  coherenceExponentValue := 1
  susceptibilityExponentValue := 1
  magnetizationExponentValue := 1 / 2
  logarithmicScaleContributionValue := 2
  regularLogarithmicCompensationValue := -2
  logarithmicResidualValue := 0
  aboveCriticalLogAmplitudeValue := 3
  belowCriticalLogAmplitudeValue := 5
  waveVectorXValue := 3
  waveVectorYValue := 4
  waveVectorSquareValue := 25
  velocityXValue := 4
  velocityYValue := -3
  transverseProjectorXXValue := 16 / 25
  transverseProjectorXYValue := -12 / 25
  transverseProjectorYYValue := 9 / 25
  noiseStrengthValue := 2
  thermalForceAtWaveVectorValue := 50
  constantForceAtWaveVectorValue := 2
  thermalForceAtZeroMomentumValue := 0
  constantForceAtZeroMomentumValue := 2
  bareViscosityValue := 2
  renormalizedViscosityValue := 3
  boltzmannConstantValue := 1
  temperatureValue := 3
  fluidDensityValue := 3
  ultravioletCutoffValue := 16
  scaleFactorValue := 2
  eliminatedShellMomentumValue := 12
  retainedInfraredMomentumValue := 4
  dynamicExponentValue := 2
  frequencyRescalingValue := 4
  bareAdvectiveVertexValue := 1
  renormalizedAdvectiveVertexValue := 1
  thermalCriticalDimensionValue := 2
  constantNoiseCriticalDimensionValue := 4
  oneDimensionalIncompressibleModeCountValue := 0
  burgersScalarModeCountValue := 1
  twoValuedCellAssumptionRetained := true
  nearestNeighborClosureAssumed := true
  additionalLongRangeCellInteractionRetained := false
  dubiousEffectiveCouplingRegularityEstablished := false
  equalLogarithmicAmplitudesEstablished := false
  exactMicroscopicDecimationClaimed := false
  forcingWhiteInTime := true
  forcingGaussian := true
  transverseProjectionRetained := true
  thermalEquilibriumAssumptionSupplied := true
  bandLimitedNoiseFlowsToThermalInfraredClass := true
  galileanVertexProtected := true
  viscosityRenormalizationAllowed := true
  fullyDevelopedUltravioletTurbulenceSolved := false

def physicalKadanoffTwoValuedCellReadout :=
  { physicalKadanoffSeparatedCellReadout with
    branch := .kadanoffTwoValuedCellAndEffectiveField }

def physicalKadanoffFreeEnergyReadout :=
  { physicalKadanoffSeparatedCellReadout with
    branch := .kadanoffNearestNeighborFreeEnergyAndCorrelation }

def physicalKadanoffExponentReadout :=
  { physicalKadanoffSeparatedCellReadout with
    branch := .kadanoffConditionalExponentIdentity }

def physicalKadanoffLogarithmicReadout :=
  { physicalKadanoffSeparatedCellReadout with
    branch := .kadanoffLogarithmicRegularCompensation }

def physicalFNSTransverseProjectorReadout :=
  { physicalKadanoffSeparatedCellReadout with
    source := .forsterNelsonStephen1977
    derivation := .transverseStochasticFluidAndDynamicMomentumShell
    branch := .fnsTransverseIncompressibleProjector
    model := dynamicHydrodynamicShellScalingControlModel }

def physicalFNSForcingClassReadout :=
  { physicalFNSTransverseProjectorReadout with
    branch := .fnsDistinctForcingUniversalityClasses }

def physicalFNSDynamicShellReadout :=
  { physicalFNSTransverseProjectorReadout with
    branch := .fnsDynamicShellAndGalileanVertex }

def physicalFNSEquilibriumNoiseReadout :=
  { physicalFNSTransverseProjectorReadout with
    branch := .fnsThermalEquilibriumNoiseRelation }

def physicalFNSCriticalDimensionReadout :=
  { physicalFNSTransverseProjectorReadout with
    branch := .fnsDimensionDependentCriticalClasses }

def physicalKadanoffCellExceedsCoherenceLengthControl :=
  { physicalKadanoffSeparatedCellReadout with blockSideLengthValue := 32 }

def physicalKadanoffThreeValuedCellControl :=
  { physicalKadanoffTwoValuedCellReadout with blockSpinValue := 0 }

def physicalKadanoffMissingNeighborClosureControl :=
  { physicalKadanoffFreeEnergyReadout with nearestNeighborClosureAssumed := false }

def physicalKadanoffWrongFreeEnergyVolumeFactorControl :=
  { physicalKadanoffFreeEnergyReadout with microscopicFreeEnergyValue := 1 / 2 }

def physicalKadanoffEqualLogAmplitudesDeclaredControl :=
  { physicalKadanoffLogarithmicReadout with
    equalLogarithmicAmplitudesEstablished := true }

def physicalFNSLongitudinalVelocityControl :=
  { physicalFNSTransverseProjectorReadout with velocityYValue := 0 }

def physicalFNSWrongTransverseProjectorControl :=
  { physicalFNSTransverseProjectorReadout with transverseProjectorXYValue := 0 }

def physicalFNSConstantNoiseDeclaredThermalControl :=
  { physicalFNSEquilibriumNoiseReadout with forcingClass := .constantModelB }

def physicalFNSMissingThermalAssumptionControl :=
  { physicalFNSEquilibriumNoiseReadout with thermalEquilibriumAssumptionSupplied := false }

def physicalFNSShellOutsideCutoffControl :=
  { physicalFNSDynamicShellReadout with eliminatedShellMomentumValue := 20 }

def physicalFNSGalileanProtectionFreezesViscosityControl :=
  { physicalFNSDynamicShellReadout with renormalizedViscosityValue := 2 }

def physicalFNSCriticalClassesCollapsedControl :=
  { physicalFNSCriticalDimensionReadout with constantNoiseCriticalDimensionValue := 2 }

def physicalScalingPossibility :
    PossibilityStatusContext PhysicalScalingScopeClaim PhysicalScalingSource where
  consideredPossibleAt
    | .dubiousRegularityProvesEqualLogarithmicAmplitudes, .kadanoff1966 => True
    | _, _ => False

def physicalScalingEstablishment :
    EstablishmentStatusContext PhysicalScalingScopeClaim PhysicalScalingSource where
  establishedAt
    | .kadanoffCellLiesBetweenLatticeAndCoherenceLengths, .kadanoff1966 => True
    | .kadanoffCellSpinIsTwoValuedWithNearestNeighborClosure, .kadanoff1966 => True
    | .kadanoffSingularScalingRequiresItsModelAssumptions, .kadanoff1966 => True
    | .logarithmicBranchNeedsSeparateRegularCancellation, .kadanoff1966 => True
    | .fnsIncompressibilityRequiresTransverseNoise,
        .forsterNelsonStephen1977 => True
    | .fnsThermalAndConstantNoiseHaveDifferentCriticalDimensions,
        .forsterNelsonStephen1977 => True
    | .fnsGalileanSymmetryProtectsTheAdvectiveVertex,
        .forsterNelsonStephen1977 => True
    | .fnsEquilibriumNoiseRelationRequiresThermalForcing,
        .forsterNelsonStephen1977 => True
    | _, _ => False

theorem physical_kadanoff_cell_has_sixteen_sites_between_lattice_and_coherence_scales :
    PhysicalKadanoffSeparatedCriticalCellAt physicalKadanoffSeparatedCellReadout ∧
      physicalKadanoffSeparatedCellReadout.blockSiteCountValue = 16 := by
  norm_num [PhysicalKadanoffSeparatedCriticalCellAt,
    physicalKadanoffSeparatedCellReadout]

theorem physical_kadanoff_two_valued_cell_generates_the_effective_magnetic_field :
    PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt physicalKadanoffTwoValuedCellReadout ∧
      physicalKadanoffTwoValuedCellReadout.effectiveFieldValue = 1 := by
  norm_num [PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt,
    physicalKadanoffTwoValuedCellReadout, physicalKadanoffSeparatedCellReadout]
  rfl

theorem physical_kadanoff_free_energy_retains_cell_volume_neighbor_term_and_correlation :
    PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt physicalKadanoffFreeEnergyReadout ∧
      physicalKadanoffFreeEnergyReadout.microscopicFreeEnergyValue = 3 / 4 := by
  norm_num [PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt,
    physicalKadanoffFreeEnergyReadout, physicalKadanoffSeparatedCellReadout]

theorem physical_kadanoff_scaling_relation_is_conditional_and_not_exact_decimation :
    PhysicalKadanoffConditionalExponentIdentityAt physicalKadanoffExponentReadout ∧
      physicalKadanoffExponentReadout.exactMicroscopicDecimationClaimed = false := by
  norm_num [PhysicalKadanoffConditionalExponentIdentityAt,
    physicalKadanoffExponentReadout, physicalKadanoffSeparatedCellReadout]
  change (2 : Real) = 1 + 1
  norm_num

theorem physical_kadanoff_logarithmic_cancellation_does_not_force_equal_amplitudes :
    PhysicalKadanoffLogarithmicRegularCompensationAt physicalKadanoffLogarithmicReadout ∧
      physicalKadanoffLogarithmicReadout.aboveCriticalLogAmplitudeValue ≠
        physicalKadanoffLogarithmicReadout.belowCriticalLogAmplitudeValue := by
  norm_num [PhysicalKadanoffLogarithmicRegularCompensationAt,
    physicalKadanoffLogarithmicReadout, physicalKadanoffSeparatedCellReadout]

theorem physical_fns_incompressible_velocity_and_noise_use_the_transverse_projector :
    PhysicalFNSTransverseIncompressibleProjectorAt
        physicalFNSTransverseProjectorReadout ∧
      physicalFNSTransverseProjectorReadout.transverseProjectorXYValue = -12 / 25 := by
  norm_num [PhysicalFNSTransverseIncompressibleProjectorAt,
    physicalFNSTransverseProjectorReadout, physicalKadanoffSeparatedCellReadout]

theorem physical_fns_thermal_and_constant_forcing_have_different_zero_momentum_limits :
    PhysicalFNSDistinctForcingUniversalityClassesAt physicalFNSForcingClassReadout ∧
      physicalFNSForcingClassReadout.thermalForceAtZeroMomentumValue = 0 ∧
        physicalFNSForcingClassReadout.constantForceAtZeroMomentumValue = 2 := by
  norm_num [PhysicalFNSDistinctForcingUniversalityClassesAt,
    physicalFNSForcingClassReadout, physicalFNSTransverseProjectorReadout,
    physicalKadanoffSeparatedCellReadout]

theorem physical_fns_galilean_vertex_protection_does_not_freeze_viscosity :
    PhysicalFNSDynamicShellAndGalileanVertexAt physicalFNSDynamicShellReadout ∧
      physicalFNSDynamicShellReadout.renormalizedAdvectiveVertexValue = 1 ∧
        physicalFNSDynamicShellReadout.renormalizedViscosityValue = 3 := by
  norm_num [PhysicalFNSDynamicShellAndGalileanVertexAt,
    physicalFNSDynamicShellReadout, physicalFNSTransverseProjectorReadout,
    physicalKadanoffSeparatedCellReadout]
  constructor
  · change (8 : Real) < 12
    norm_num
  · change (4 : Real) < 8
    norm_num

theorem physical_fns_equilibrium_noise_relation_requires_model_a_and_thermal_input :
    PhysicalFNSThermalEquilibriumNoiseRelationAt physicalFNSEquilibriumNoiseReadout ∧
      physicalFNSEquilibriumNoiseReadout.noiseStrengthValue = 2 := by
  norm_num [PhysicalFNSThermalEquilibriumNoiseRelationAt,
    physicalFNSEquilibriumNoiseReadout, physicalFNSTransverseProjectorReadout,
    physicalKadanoffSeparatedCellReadout]
  rfl

theorem physical_fns_critical_dimensions_distinguish_thermal_constant_and_burgers_cases :
    PhysicalFNSDimensionDependentCriticalClassesAt physicalFNSCriticalDimensionReadout ∧
      physicalFNSCriticalDimensionReadout.thermalCriticalDimensionValue = 2 ∧
        physicalFNSCriticalDimensionReadout.constantNoiseCriticalDimensionValue = 4 := by
  norm_num [PhysicalFNSDimensionDependentCriticalClassesAt,
    physicalFNSCriticalDimensionReadout, physicalFNSTransverseProjectorReadout,
    physicalKadanoffSeparatedCellReadout]

theorem kadanoff_scale_separation_cell_values_neighbor_closure_and_log_scope_are_independent :
    PhysicalKadanoffSeparatedCriticalCellAt physicalKadanoffSeparatedCellReadout ∧
      ¬PhysicalKadanoffSeparatedCriticalCellAt
          physicalKadanoffCellExceedsCoherenceLengthControl ∧
        PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt
            physicalKadanoffTwoValuedCellReadout ∧
          ¬PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt
              physicalKadanoffThreeValuedCellControl ∧
            PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt
                physicalKadanoffFreeEnergyReadout ∧
              ¬PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt
                  physicalKadanoffMissingNeighborClosureControl ∧
                ¬PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt
                    physicalKadanoffWrongFreeEnergyVolumeFactorControl ∧
                  PhysicalKadanoffLogarithmicRegularCompensationAt
                      physicalKadanoffLogarithmicReadout ∧
                    ¬PhysicalKadanoffLogarithmicRegularCompensationAt
                      physicalKadanoffEqualLogAmplitudesDeclaredControl := by
  refine ⟨physical_kadanoff_cell_has_sixteen_sites_between_lattice_and_coherence_scales.1,
    ?_, physical_kadanoff_two_valued_cell_generates_the_effective_magnetic_field.1,
    ?_, physical_kadanoff_free_energy_retains_cell_volume_neighbor_term_and_correlation.1,
    ?_, ?_,
    physical_kadanoff_logarithmic_cancellation_does_not_force_equal_amplitudes.1,
    ?_⟩
  · norm_num [PhysicalKadanoffSeparatedCriticalCellAt,
      physicalKadanoffCellExceedsCoherenceLengthControl,
      physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt,
      physicalKadanoffThreeValuedCellControl, physicalKadanoffTwoValuedCellReadout,
      physicalKadanoffSeparatedCellReadout]
  · simp [PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt,
      physicalKadanoffMissingNeighborClosureControl,
      physicalKadanoffFreeEnergyReadout, physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt,
      physicalKadanoffWrongFreeEnergyVolumeFactorControl,
      physicalKadanoffFreeEnergyReadout, physicalKadanoffSeparatedCellReadout]
  · simp [PhysicalKadanoffLogarithmicRegularCompensationAt,
      physicalKadanoffEqualLogAmplitudesDeclaredControl,
      physicalKadanoffLogarithmicReadout, physicalKadanoffSeparatedCellReadout]

theorem fns_transversality_noise_class_shell_vertex_and_critical_dimensions_are_independent :
    PhysicalFNSTransverseIncompressibleProjectorAt physicalFNSTransverseProjectorReadout ∧
      ¬PhysicalFNSTransverseIncompressibleProjectorAt
          physicalFNSLongitudinalVelocityControl ∧
        ¬PhysicalFNSTransverseIncompressibleProjectorAt
            physicalFNSWrongTransverseProjectorControl ∧
          PhysicalFNSThermalEquilibriumNoiseRelationAt
              physicalFNSEquilibriumNoiseReadout ∧
            ¬PhysicalFNSThermalEquilibriumNoiseRelationAt
                physicalFNSConstantNoiseDeclaredThermalControl ∧
              ¬PhysicalFNSThermalEquilibriumNoiseRelationAt
                  physicalFNSMissingThermalAssumptionControl ∧
                PhysicalFNSDynamicShellAndGalileanVertexAt
                    physicalFNSDynamicShellReadout ∧
                  ¬PhysicalFNSDynamicShellAndGalileanVertexAt
                      physicalFNSShellOutsideCutoffControl ∧
                    ¬PhysicalFNSDynamicShellAndGalileanVertexAt
                        physicalFNSGalileanProtectionFreezesViscosityControl ∧
                      PhysicalFNSDimensionDependentCriticalClassesAt
                          physicalFNSCriticalDimensionReadout ∧
                        ¬PhysicalFNSDimensionDependentCriticalClassesAt
                          physicalFNSCriticalClassesCollapsedControl := by
  refine ⟨physical_fns_incompressible_velocity_and_noise_use_the_transverse_projector.1,
    ?_, ?_,
    physical_fns_equilibrium_noise_relation_requires_model_a_and_thermal_input.1,
    ?_, ?_, physical_fns_galilean_vertex_protection_does_not_freeze_viscosity.1,
    ?_, ?_,
    physical_fns_critical_dimensions_distinguish_thermal_constant_and_burgers_cases.1,
    ?_⟩
  · norm_num [PhysicalFNSTransverseIncompressibleProjectorAt,
      physicalFNSLongitudinalVelocityControl, physicalFNSTransverseProjectorReadout,
      physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalFNSTransverseIncompressibleProjectorAt,
      physicalFNSWrongTransverseProjectorControl,
      physicalFNSTransverseProjectorReadout, physicalKadanoffSeparatedCellReadout]
  · simp [PhysicalFNSThermalEquilibriumNoiseRelationAt,
      physicalFNSConstantNoiseDeclaredThermalControl]
  · simp [PhysicalFNSThermalEquilibriumNoiseRelationAt,
      physicalFNSMissingThermalAssumptionControl,
      physicalFNSEquilibriumNoiseReadout, physicalFNSTransverseProjectorReadout,
      physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalFNSDynamicShellAndGalileanVertexAt,
      physicalFNSShellOutsideCutoffControl, physicalFNSDynamicShellReadout,
      physicalFNSTransverseProjectorReadout, physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalFNSDynamicShellAndGalileanVertexAt,
      physicalFNSGalileanProtectionFreezesViscosityControl,
      physicalFNSDynamicShellReadout, physicalFNSTransverseProjectorReadout,
      physicalKadanoffSeparatedCellReadout]
  · norm_num [PhysicalFNSDimensionDependentCriticalClassesAt,
      physicalFNSCriticalClassesCollapsedControl,
      physicalFNSCriticalDimensionReadout, physicalFNSTransverseProjectorReadout,
      physicalKadanoffSeparatedCellReadout]

theorem scaling_source_overclaims_remain_epistemically_unestablished :
    ¬physicalScalingEstablishment.establishedAt
        .blockTransformationIsAnExactMicroscopicSemigroup .kadanoff1966 ∧
      physicalScalingPossibility.consideredPossibleAt
          .dubiousRegularityProvesEqualLogarithmicAmplitudes .kadanoff1966 ∧
        ¬physicalScalingEstablishment.establishedAt
            .dubiousRegularityProvesEqualLogarithmicAmplitudes .kadanoff1966 ∧
          ¬physicalScalingEstablishment.establishedAt
              .constantRandomStirringAutomaticallySatisfiesFluctuationDissipation
                .forsterNelsonStephen1977 ∧
            ¬physicalScalingEstablishment.establishedAt
                .galileanProtectionPreventsViscosityRenormalization
                  .forsterNelsonStephen1977 ∧
              ¬physicalScalingEstablishment.establishedAt
                  .oneDimensionalIncompressibleFluidIsTheBurgersEquation
                    .forsterNelsonStephen1977 ∧
                ¬physicalScalingEstablishment.establishedAt
                  .infraredDynamicRGSolvesFullyDevelopedUltravioletTurbulence
                    .forsterNelsonStephen1977 := by
  simp [physicalScalingPossibility, physicalScalingEstablishment]

theorem scaling_sources_distinguish_critical_cells_log_branches_transverse_noise_dynamic_shells_and_scope :
    PhysicalKadanoffSeparatedCriticalCellAt physicalKadanoffSeparatedCellReadout ∧
      PhysicalKadanoffTwoValuedCellAndEffectiveFieldAt
          physicalKadanoffTwoValuedCellReadout ∧
        PhysicalKadanoffNeighborFreeEnergyAndCorrelationAt
            physicalKadanoffFreeEnergyReadout ∧
          PhysicalKadanoffConditionalExponentIdentityAt
              physicalKadanoffExponentReadout ∧
            PhysicalKadanoffLogarithmicRegularCompensationAt
                physicalKadanoffLogarithmicReadout ∧
              PhysicalFNSTransverseIncompressibleProjectorAt
                  physicalFNSTransverseProjectorReadout ∧
                PhysicalFNSDistinctForcingUniversalityClassesAt
                    physicalFNSForcingClassReadout ∧
                  PhysicalFNSDynamicShellAndGalileanVertexAt
                      physicalFNSDynamicShellReadout ∧
                    PhysicalFNSThermalEquilibriumNoiseRelationAt
                        physicalFNSEquilibriumNoiseReadout ∧
                      PhysicalFNSDimensionDependentCriticalClassesAt
                          physicalFNSCriticalDimensionReadout ∧
                        ¬physicalScalingEstablishment.establishedAt
                            .blockTransformationIsAnExactMicroscopicSemigroup
                              .kadanoff1966 ∧
                          ¬physicalScalingEstablishment.establishedAt
                            .infraredDynamicRGSolvesFullyDevelopedUltravioletTurbulence
                              .forsterNelsonStephen1977 := by
  exact ⟨physical_kadanoff_cell_has_sixteen_sites_between_lattice_and_coherence_scales.1,
    physical_kadanoff_two_valued_cell_generates_the_effective_magnetic_field.1,
    physical_kadanoff_free_energy_retains_cell_volume_neighbor_term_and_correlation.1,
    physical_kadanoff_scaling_relation_is_conditional_and_not_exact_decimation.1,
    physical_kadanoff_logarithmic_cancellation_does_not_force_equal_amplitudes.1,
    physical_fns_incompressible_velocity_and_noise_use_the_transverse_projector.1,
    physical_fns_thermal_and_constant_forcing_have_different_zero_momentum_limits.1,
    physical_fns_galilean_vertex_protection_does_not_freeze_viscosity.1,
    physical_fns_equilibrium_noise_relation_requires_model_a_and_thermal_input.1,
    physical_fns_critical_dimensions_distinguish_thermal_constant_and_burgers_cases.1,
    scaling_source_overclaims_remain_epistemically_unestablished.1,
    scaling_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2⟩

end

end Countermodels

end CoarseGrainedScalingContext

/-!
## Actual Statistical Projection

Kadanoff 1966, pp. 264-265, and Forster-Nelson-Stephen 1977, pp. 736-737,
both distinguish eliminating variables from a closed effective description.
This refinement computes probability laws from measurable state maps. It
preserves only observables pulled back through those maps. A model family
representing the entire reduced law is a separate existential proposition;
no such closure, scaling exponent, or approximation estimate is supplied by
projection alone. A subsequent invertible change of variables reexpresses
observables without a second elimination.
-/

namespace StatisticalCoarseGraining

open MeasureTheory

universe uStatMicro uStatRetained uStatFurther uStatParameter

structure Data (Micro : Type uStatMicro) (Retained : Type uStatRetained)
    [MeasurableSpace Micro] [MeasurableSpace Retained] where
  microscopicLaw : Measure Micro
  retain : Micro -> Retained

namespace Data

variable {Micro : Type uStatMicro} {Retained : Type uStatRetained}
  {Further : Type uStatFurther} {Parameter : Type uStatParameter}
  [MeasurableSpace Micro] [MeasurableSpace Retained] [MeasurableSpace Further]

noncomputable def retainedLaw (data : Data Micro Retained) : Measure Retained :=
  data.microscopicLaw.map data.retain

def RetainedObservableAt (data : Data Micro Retained) (microscopic : Micro -> Real) : Prop :=
  ∃ observable : Retained -> Real, Measurable observable ∧
    microscopic = observable ∘ data.retain

def ClosedInModelFamilyAt (data : Data Micro Retained)
    (family : Parameter -> Measure Retained) : Prop :=
  ∃ parameter, family parameter = data.retainedLaw

/-- Normalized laws exclude empty prediction relations. This does not assert
a nonzero observable mean, model-family closure, or microscopic recoverability. -/
def NonvacuousRetainedPredictionAt (data : Data Micro Retained)
    (observable : Retained -> Real) : Prop :=
  IsProbabilityMeasure data.microscopicLaw ∧ Measurable data.retain ∧
    Measurable observable ∧ IsProbabilityMeasure (data.retainedLaw.map observable) ∧
      data.retainedLaw.map observable = data.microscopicLaw.map (observable ∘ data.retain)

theorem actual_projection_preserves_the_retained_observable_law
    (data : Data Micro Retained) (observable : Retained -> Real)
    (projectionMeasurable : Measurable data.retain) (observableMeasurable : Measurable observable) :
    data.retainedLaw.map observable = data.microscopicLaw.map (observable ∘ data.retain) :=
  Measure.map_map observableMeasurable projectionMeasurable

theorem a_normalized_microscopic_law_has_a_normalized_retained_law
    (data : Data Micro Retained) (normalized : IsProbabilityMeasure data.microscopicLaw)
    (projectionMeasurable : Measurable data.retain) : IsProbabilityMeasure data.retainedLaw := by
  letI := normalized
  exact Measure.isProbabilityMeasure_map projectionMeasurable.aemeasurable

theorem actual_probability_projection_realizes_nonvacuous_retained_predictions
    (data : Data Micro Retained) (observable : Retained -> Real)
    (normalized : IsProbabilityMeasure data.microscopicLaw)
    (projectionMeasurable : Measurable data.retain) (observableMeasurable : Measurable observable) :
    data.NonvacuousRetainedPredictionAt observable := by
  letI := data.a_normalized_microscopic_law_has_a_normalized_retained_law
    normalized projectionMeasurable
  exact ⟨normalized, projectionMeasurable, observableMeasurable,
    Measure.isProbabilityMeasure_map observableMeasurable.aemeasurable,
    data.actual_projection_preserves_the_retained_observable_law
      observable projectionMeasurable observableMeasurable⟩

theorem a_nonvacuous_integrable_retained_observable_has_the_microscopic_mean
    (data : Data Micro Retained) (observable : Retained -> Real)
    (realized : data.NonvacuousRetainedPredictionAt observable)
    (integrable : Integrable observable data.retainedLaw) :
    (∫ state, observable state ∂data.retainedLaw) =
      ∫ state, observable (data.retain state) ∂data.microscopicLaw :=
  integral_map realized.2.1.aemeasurable integrable.aestronglyMeasurable

/-- Output-law normalization and the pushforward identity are consequences, not extra inputs. -/
theorem nonvacuous_retained_predictions_iff_normalized_measurable_projection
    (data : Data Micro Retained) (observable : Retained -> Real) :
    data.NonvacuousRetainedPredictionAt observable ↔
      IsProbabilityMeasure data.microscopicLaw ∧ Measurable data.retain ∧ Measurable observable := by
  constructor
  · intro realized
    exact ⟨realized.1, realized.2.1, realized.2.2.1⟩
  · rintro ⟨normalized, projectionMeasurable, observableMeasurable⟩
    exact data.actual_probability_projection_realizes_nonvacuous_retained_predictions
      observable normalized projectionMeasurable observableMeasurable

def followedBy (data : Data Micro Retained) (retainFurther : Retained -> Further) :
    Data Micro Further where
  microscopicLaw := data.microscopicLaw
  retain := retainFurther ∘ data.retain

theorem successive_eliminations_have_the_composed_retained_law
    (data : Data Micro Retained) (retainFurther : Retained -> Further)
    (projectionMeasurable : Measurable data.retain)
    (furtherMeasurable : Measurable retainFurther) :
    (data.followedBy retainFurther).retainedLaw = data.retainedLaw.map retainFurther :=
  (Measure.map_map furtherMeasurable projectionMeasurable).symm

theorem an_invertible_reexpression_preserves_the_reexpressed_observable_law
    (data : Data Micro Retained) (reexpression : Retained ≃ᵐ Further)
    (observable : Retained -> Real) (observableMeasurable : Measurable observable) :
    (data.retainedLaw.map reexpression).map (observable ∘ reexpression.symm) =
      data.retainedLaw.map observable := by
  rw [Measure.map_map (observableMeasurable.comp reexpression.symm.measurable)
    reexpression.measurable]
  congr 1
  funext state
  simp

theorem exact_model_family_closure_supplies_a_model_with_all_retained_laws
    (data : Data Micro Retained) (family : Parameter -> Measure Retained)
    (closed : data.ClosedInModelFamilyAt family) :
    ∃ parameter, ∀ observable : Retained -> Real,
      (family parameter).map observable = data.retainedLaw.map observable := by
  obtain ⟨parameter, identifiesLaw⟩ := closed
  exact ⟨parameter, fun _ => congrArg (Measure.map _) identifiesLaw⟩

theorem different_values_on_one_retained_fiber_obstruct_observable_reconstruction
    (data : Data Micro Retained) (microscopic : Micro -> Real)
    (left right : Micro) (sameRetainedState : data.retain left = data.retain right)
    (differentValues : microscopic left ≠ microscopic right) :
    ¬data.RetainedObservableAt microscopic := by
  rintro ⟨observable, _, representation⟩
  apply differentValues
  rw [representation]
  exact congrArg observable sameRetainedState

/-- Two non-null microscopic states in one retained fiber also obstruct almost-sure recovery.
No measurability restriction on the proposed decoder is needed for this obstruction. -/
theorem non_null_fiber_values_obstruct_almost_sure_observable_reconstruction
    (data : Data Micro Retained) (microscopic : Micro -> Real)
    (left right : Micro)
    (leftNonNull : data.microscopicLaw {left} ≠ 0)
    (rightNonNull : data.microscopicLaw {right} ≠ 0)
    (sameRetainedState : data.retain left = data.retain right)
    (differentValues : microscopic left ≠ microscopic right) :
    ¬∃ observable : Retained -> Real,
      microscopic =ᵐ[data.microscopicLaw] observable ∘ data.retain := by
  rintro ⟨observable, agreement⟩
  have atPoint (point : Micro) (nonNull : data.microscopicLaw {point} ≠ 0) :
      microscopic point = observable (data.retain point) := by
    by_contra different
    exact nonNull (measure_mono_null (Set.singleton_subset_iff.mpr different)
      (ae_iff.mp agreement))
  apply differentValues
  rw [atPoint left leftNonNull, atPoint right rightNonNull, sameRetainedState]

end Data

end StatisticalCoarseGraining

/-!
## Observable Reexpression Across Successive Scales

Kadanoff's separation and correlation weight and FNS's wave number,
frequency, and spectral prefactor independently require argument-map
composition. The second comparison must use the first one's output point
and intermediate readout. An inhabited transformed-domain intersection is
an explicit premise, even when each individual comparison is nonvacuous.
-/

namespace ObservableScaleTransport

universe uQuery

/-- An actual query transformation and scalar normalization on a declared
domain. Physical applicability and effective-model closure are not inferred
from these numerical data. -/
structure Data (Query : Type uQuery) where
  domain : Query -> Prop
  argument : Query -> Query
  prefactor : Real

variable {Query : Type uQuery}

def Data.followedBy (first second : Data Query) : Data Query where
  domain := fun query => first.domain query ∧ second.domain (first.argument query)
  argument := fun query => second.argument (first.argument query)
  prefactor := first.prefactor * second.prefactor

namespace Data

def NonvacuousExactAgreementAt (data : Data Query)
    (source target : Query -> Real) : Prop :=
  (∃ query, data.domain query) ∧
    ∀ query, data.domain query → source query = data.prefactor * target (data.argument query)

/-- A supplied absolute residual budget, not an author-provided estimate or
a statement about relative errors in a vanishing correlation tail. -/
def NonvacuousResidualBoundAt (data : Data Query)
    (source target : Query -> Real) (error : Real) : Prop :=
  0 ≤ error ∧ (∃ query, data.domain query) ∧
    ∀ query, data.domain query →
      |source query - data.prefactor * target (data.argument query)| ≤ error

theorem exact_agreements_compose_on_an_inhabited_transformed_domain
    (first second : Data Query) (source middle target : Query -> Real)
    (firstAgreement : first.NonvacuousExactAgreementAt source middle)
    (secondAgreement : second.NonvacuousExactAgreementAt middle target)
    (active : ∃ query, (first.followedBy second).domain query) :
    (first.followedBy second).NonvacuousExactAgreementAt source target := by
  refine ⟨active, ?_⟩
  intro query domain
  change source query = (first.prefactor * second.prefactor) *
    target (second.argument (first.argument query))
  rw [firstAgreement.2 query domain.1,
    secondAgreement.2 (first.argument query) domain.2, mul_assoc]

theorem exact_agreement_has_zero_residual
    (data : Data Query) (source target : Query -> Real)
    (agreement : data.NonvacuousExactAgreementAt source target) :
    data.NonvacuousResidualBoundAt source target 0 := by
  refine ⟨le_rfl, agreement.1, ?_⟩
  intro query domain
  rw [agreement.2 query domain, sub_self, abs_zero]

theorem residual_bounds_compose_with_the_first_readout_amplification
    (first second : Data Query) (source middle target : Query -> Real)
    (firstError secondError : Real)
    (firstBound : first.NonvacuousResidualBoundAt source middle firstError)
    (secondBound : second.NonvacuousResidualBoundAt middle target secondError)
    (active : ∃ query, (first.followedBy second).domain query) :
    (first.followedBy second).NonvacuousResidualBoundAt source target
      (firstError + |first.prefactor| * secondError) := by
  refine ⟨add_nonneg firstBound.1 (mul_nonneg (abs_nonneg _) secondBound.1), active, ?_⟩
  intro query domain
  change |source query - (first.prefactor * second.prefactor) *
      target (second.argument (first.argument query))| ≤ _
  calc
    _ = |(source query - first.prefactor * middle (first.argument query)) +
        first.prefactor * (middle (first.argument query) -
          second.prefactor * target (second.argument (first.argument query)))| := by
      congr 1
      ring
    _ ≤ |source query - first.prefactor * middle (first.argument query)| +
        |first.prefactor * (middle (first.argument query) -
          second.prefactor * target (second.argument (first.argument query)))| := abs_add_le _ _
    _ ≤ firstError + |first.prefactor| * secondError := by
      rw [abs_mul]
      exact add_le_add (firstBound.2.2 query domain.1)
        (mul_le_mul_of_nonneg_left (secondBound.2.2 (first.argument query) domain.2)
          (abs_nonneg _))

theorem composed_residual_controls_each_admissible_original_query
    (first second : Data Query) (source target : Query -> Real) (error : Real)
    (bound : (first.followedBy second).NonvacuousResidualBoundAt source target error)
    (query : Query) (firstDomain : first.domain query)
    (secondDomain : second.domain (first.argument query)) :
    |source query - first.prefactor * second.prefactor *
      target (second.argument (first.argument query))| ≤ error :=
  bound.2.2 query ⟨firstDomain, secondDomain⟩

end Data
end ObservableScaleTransport

end PhysicsLogic.Framework
