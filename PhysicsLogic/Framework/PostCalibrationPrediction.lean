import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Post-Calibration Prediction

Kaplan-Savage-Wise 1998, Bedaque-Hammer-van Kolck 1998, and
Epelbaum-Gloeckle-Meissner 1999 independently use the same narrow predictive
inference. A paper-local description is valid in a declared regime, one
calibration fixes the selected input, a distinct target is excluded from that
calibration, no additional calibration is required for the target at the
declared order, and a separate paper-local calculation produces the target
prediction.

This module does not define a scattering amplitude, phase shift, running
coupling, three-body force, effective range, potential, fit, likelihood, or
empirical agreement. Those remain paper-local. In particular, a
parameter-free target is not thereby calculated, and a calculated target is
not thereby novel or empirically correct. Theory/model/world grounding fixes
the exact selected model and its valid paper-local description, but remains
independent of calibration and prediction outputs. It is combined with the
established prediction only afterward.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uCalibration uTarget uRegime uTheory uWorld uDerivation

/--
Proof-free data selected from one post-calibration prediction argument.

The model retains all four selected indices and all five proposition-valued
relation families used by the shared route. It stores no proof that the
description is valid, that the calibration fixes an input, or that the target
is predicted.
-/
structure PostCalibrationPredictionModel
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  description : Description
  calibration : Calibration
  target : Target
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  calibrationFixesSelectedInputAt :
    Calibration → Description → Regime → Prop
  targetOutsideCalibrationAt :
    Calibration → Description → Target → Regime → Prop
  noAdditionalCalibrationRequiredAt :
    Calibration → Description → Target → Regime → Prop
  targetPredictedAt :
    Description → Calibration → Target → Regime → Prop

/--
Value-bearing boundary data for separating an established post-calibration
prediction from empirical agreement. Calibration and target-calculation
residuals remain distinct from the predicted/observed target values,
observation tolerance, and admitted truncation uncertainty.
-/
structure PostCalibrationEmpiricalBoundaryReadout
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  description : Description
  calibration : Calibration
  target : Target
  regime : Regime
  calibrationResidualValue : ℝ
  targetCalculationResidualValue : ℝ
  predictedTargetValue : ℝ
  observedTargetValue : ℝ
  observationToleranceValue : ℝ
  truncationAllowanceValue : ℝ

namespace PostCalibrationEmpiricalBoundaryReadout

variable
  {Description : Type uDescription}
  {Calibration : Type uCalibration}
  {Target : Type uTarget}
  {Regime : Type uRegime}

/-- The selected calibration and the separate target calculation both close. -/
def HasCompletedPredictionValuesAt
    (readout : PostCalibrationEmpiricalBoundaryReadout
      Description Calibration Target Regime) : Prop :=
  readout.calibrationResidualValue = 0 ∧
    readout.targetCalculationResidualValue = 0

/--
Agreement of the predicted and observed target within explicitly retained
measurement and truncation allowances.
-/
def HasEmpiricalAgreementAt
    (readout : PostCalibrationEmpiricalBoundaryReadout
      Description Calibration Target Regime) : Prop :=
  readout.HasCompletedPredictionValuesAt ∧
    0 ≤ readout.observationToleranceValue ∧
      0 ≤ readout.truncationAllowanceValue ∧
        |readout.predictedTargetValue - readout.observedTargetValue| ≤
          readout.observationToleranceValue +
            readout.truncationAllowanceValue

/-- A completed prediction whose discrepancy exceeds both admitted allowances. -/
def HasEmpiricalDisagreementAt
    (readout : PostCalibrationEmpiricalBoundaryReadout
      Description Calibration Target Regime) : Prop :=
  readout.HasCompletedPredictionValuesAt ∧
    0 ≤ readout.observationToleranceValue ∧
      0 ≤ readout.truncationAllowanceValue ∧
        readout.observationToleranceValue +
            readout.truncationAllowanceValue <
          |readout.predictedTargetValue - readout.observedTargetValue|

end PostCalibrationEmpiricalBoundaryReadout

/--
Proof-free constraint selecting one exact post-calibration prediction model.
It stores no route-applicability, target-calculation, or prediction proof.
-/
structure PostCalibrationPredictionConstraint
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  model :
    PostCalibrationPredictionModel
      Description Calibration Target Regime

/--
Source-sensitive constraint pairing the exact selected model with one typed
paper-local derivation and its proposition-valued realization relation.
It contains no proof that the derivation or shared route obtains.
-/
structure PostCalibrationPredictionDerivationConstraint
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  predictionConstraint :
    PostCalibrationPredictionConstraint
      Description Calibration Target Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated calibrated-description/uncalibrated-target phenomenon explained
by the shared route. Its four selected objects are data, not predictions.
-/
structure PostCalibrationPredictionPhenomenon
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  description : Description
  calibration : Calibration
  target : Target
  regime : Regime

/-- A description together with the calibration used to fix its selected input. -/
structure CalibratedPredictionDescription
    (Description : Type uDescription)
    (Calibration : Type uCalibration) where
  description : Description
  calibration : Calibration

structure PostCalibrationPredictionTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    PostCalibrationPredictionModel
      Description Calibration Target Regime

structure PostCalibrationPredictionWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  world : World
  model :
    PostCalibrationPredictionModel
      Description Calibration Target Regime

inductive PostCalibrationPredictionClaim where
  | selectedPostCalibrationPredictionSemantics
  | descriptionValid
  | calibrationFixesSelectedInput
  | targetOutsideCalibration
  | noAdditionalCalibrationRequired
  | predictionSetup
  | targetPredictionCalculation
  | routeApplicable
  | targetPredicted
  | establishedPostCalibrationPrediction
deriving DecidableEq, Repr

/--
Explicit interpretation of one technical prediction model in a containing
theory and represented physical system.
-/
structure PostCalibrationPredictionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  theoryUsesPredictionModel :
    Theory →
      PostCalibrationPredictionModel
        Description Calibration Target Regime →
      Prop
  predictionModelRepresentsWorld :
    PostCalibrationPredictionModel
        Description Calibration Target Regime →
      World → Prop
  theoryClaim :
    Theory →
      PostCalibrationPredictionModel
        Description Calibration Target Regime →
      PostCalibrationPredictionClaim → Prop
  physicalClaim :
    World →
      PostCalibrationPredictionModel
        Description Calibration Target Regime →
      PostCalibrationPredictionClaim → Prop

/--
Shared semantics for a target predicted only after a distinct calibration.
Each paper supplies the physical meanings of descriptions, calibrations,
targets, regimes, and all five relation families.
-/
structure PostCalibrationPredictionContext
    (Description : Type uDescription)
    (Calibration : Type uCalibration)
    (Target : Type uTarget)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedCalibration : Calibration
  selectedTarget : Target
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  calibrationFixesSelectedInputAt :
    Calibration → Description → Regime → Prop
  targetOutsideCalibrationAt :
    Calibration → Description → Target → Regime → Prop
  noAdditionalCalibrationRequiredAt :
    Calibration → Description → Target → Regime → Prop
  targetPredictedAt :
    Description → Calibration → Target → Regime → Prop

namespace PostCalibrationPredictionModel

variable
  {Description : Type uDescription}
  {Calibration : Type uCalibration}
  {Target : Type uTarget}
  {Regime : Type uRegime}

/--
The empirical readout retains the exact selected description, calibration,
target, and regime and is tied to the inhabited validity, calibration,
target-exclusion, no-extra-input, and target-prediction facts of one model.
No observational agreement is included in this bridge.
-/
def MatchesEmpiricalBoundaryAt
    (model : PostCalibrationPredictionModel
      Description Calibration Target Regime)
    (readout : PostCalibrationEmpiricalBoundaryReadout
      Description Calibration Target Regime) : Prop :=
  readout.description = model.description ∧
    readout.calibration = model.calibration ∧
      readout.target = model.target ∧
        readout.regime = model.regime ∧
          model.descriptionValidAt model.description model.regime ∧
            model.calibrationFixesSelectedInputAt model.calibration
              model.description model.regime ∧
              model.targetOutsideCalibrationAt model.calibration
                model.description model.target model.regime ∧
                model.noAdditionalCalibrationRequiredAt model.calibration
                  model.description model.target model.regime ∧
                  model.targetPredictedAt model.description model.calibration
                    model.target model.regime ∧
                    readout.HasCompletedPredictionValuesAt

/-- The exact proof-free constraint selected by this prediction model. -/
def selectedPostCalibrationPredictionConstraint
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    PostCalibrationPredictionConstraint
      Description Calibration Target Regime where
  model := model

/-- The selected source-sensitive version of the prediction constraint. -/
def selectedPostCalibrationPredictionDerivationConstraint
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    PostCalibrationPredictionDerivationConstraint
      Description Calibration Target Regime Derivation where
  predictionConstraint := model.selectedPostCalibrationPredictionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated phenomenon selected by this prediction model. -/
def selectedPostCalibrationPredictionPhenomenon
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    PostCalibrationPredictionPhenomenon
      Description Calibration Target Regime where
  description := model.description
  calibration := model.calibration
  target := model.target
  regime := model.regime

def PredictionSetup
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.calibrationFixesSelectedInputAt
        model.calibration model.description model.regime ∧
      model.targetOutsideCalibrationAt
          model.calibration model.description model.target model.regime ∧
        model.noAdditionalCalibrationRequiredAt
          model.calibration model.description model.target model.regime

/--
The target calculation is implication-valued so imported mathematics can
remain an explicit theorem parameter. It becomes usable only together with
the complete setup.
-/
def TargetPredictionCalculation
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.PredictionSetup →
    model.targetPredictedAt
      model.description model.calibration model.target model.regime

/--
Direct physical content of one post-calibration prediction. Unlike the
implication-valued target calculation, this proposition requires the valid
description, completed calibration, excluded target, no-additional-calibration
claim, and target prediction to hold together at one actual model.
-/
def NonvacuousPostCalibrationPredictionAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.descriptionValidAt model.description model.regime /\
    model.calibrationFixesSelectedInputAt
        model.calibration model.description model.regime /\
      model.targetOutsideCalibrationAt
          model.calibration model.description model.target model.regime /\
        model.noAdditionalCalibrationRequiredAt
            model.calibration model.description model.target model.regime /\
          model.targetPredictedAt
            model.description model.calibration model.target model.regime

/-- The selected description together with the input-fixing calibration. -/
def selectedCalibratedPredictionDescription
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    CalibratedPredictionDescription Description Calibration where
  description := model.description
  calibration := model.calibration

/-- The singleton observable sector containing the selected prediction target. -/
def selectedTargetSector
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    ObservableSector Target :=
  fun target => target = model.target

/--
Neutral prediction semantics for one completed post-calibration route.
The target is in the active sector only when the description is valid, the
selected calibration is completed, the target was not used in that
calibration, and no additional calibration is required. The prediction
relation separately requires the actual paper-local target calculation.
-/
def toPredictionContext
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    PredictionContext
      (CalibratedPredictionDescription Description Calibration)
      Regime Target Unit where
  observableIn target regime :=
    target = model.target ∧
      regime = model.regime ∧
        model.descriptionValidAt model.description model.regime ∧
          model.calibrationFixesSelectedInputAt
              model.calibration model.description model.regime ∧
            model.targetOutsideCalibrationAt
                model.calibration model.description model.target model.regime ∧
              model.noAdditionalCalibrationRequiredAt
                model.calibration model.description model.target model.regime
  predicts description target _value :=
    description = model.selectedCalibratedPredictionDescription ∧
      target = model.target ∧
        model.targetPredictedAt
          model.description model.calibration model.target model.regime

/-- The selected calibrated description makes an actual target prediction. -/
def DirectActivePostCalibrationPredictionAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.toPredictionContext.ActivePredictionSectorAt
    model.selectedCalibratedPredictionDescription model.regime
      model.selectedTargetSector

theorem nonvacuous_post_calibration_route_realizes_active_prediction
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    (result : model.NonvacuousPostCalibrationPredictionAt) :
    model.DirectActivePostCalibrationPredictionAt := by
  rcases result with
    ⟨valid, calibrated, outsideCalibration, noAdditionalCalibration,
      predicted⟩
  exact
    ⟨model.target, (), rfl,
      ⟨rfl, rfl, valid, calibrated, outsideCalibration,
        noAdditionalCalibration⟩,
      rfl, rfl, predicted⟩

def TechnicalRouteApplicable
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.PredictionSetup ∧
    model.TargetPredictionCalculation

end PostCalibrationPredictionModel

namespace PostCalibrationPredictionContext

variable
  {Description : Type uDescription}
  {Calibration : Type uCalibration}
  {Target : Type uTarget}
  {Regime : Type uRegime}
  (context :
    PostCalibrationPredictionContext
      Description Calibration Target Regime)

def modelAt
    (description : Description)
    (calibration : Calibration)
    (target : Target)
    (regime : Regime) :
    PostCalibrationPredictionModel
      Description Calibration Target Regime :=
  {
    description := description
    calibration := calibration
    target := target
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    calibrationFixesSelectedInputAt :=
      context.calibrationFixesSelectedInputAt
    targetOutsideCalibrationAt := context.targetOutsideCalibrationAt
    noAdditionalCalibrationRequiredAt :=
      context.noAdditionalCalibrationRequiredAt
    targetPredictedAt := context.targetPredictedAt
  }

/--
The unique model fixed by the context's four selected physical objects.
-/
def selectedModel :
    PostCalibrationPredictionModel
      Description Calibration Target Regime :=
  context.modelAt context.selectedDescription context.selectedCalibration
    context.selectedTarget context.selectedRegime

/--
The selected model retains the context-owned objects and exactly all five
proposition-valued relation families.
-/
def SelectedPostCalibrationPredictionSemanticsAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model = context.selectedModel

/--
The pre-calibration boundary for interpreting a post-calibration model in a
theory and represented world. It fixes the exact context-selected model and
requires that its paper-local description be valid in the selected regime,
without assuming a completed fit, target exclusion, parameter freedom, or the
target prediction.
-/
def SelectedValidPostCalibrationDescriptionAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  context.SelectedPostCalibrationPredictionSemanticsAt model /\
    model.descriptionValidAt model.description model.regime

def PredictionSetupAt
    (_context :
      PostCalibrationPredictionContext
        Description Calibration Target Regime)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.PredictionSetup

def TargetPredictionCalculationAt
    (_context :
      PostCalibrationPredictionContext
        Description Calibration Target Regime)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  model.TargetPredictionCalculation

def PostCalibrationPredictionRouteApplicableAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  context.SelectedPostCalibrationPredictionSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The established result is output-led: it retains exact selected semantics and
the direct inhabited calibration-and-prediction endpoint. The
implication-valued calculation and complete route can be reconstructed from
that endpoint, but are not stored as premises of the result.
-/
def EstablishedPostCalibrationPredictionAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  context.SelectedPostCalibrationPredictionSemanticsAt model ∧
    model.NonvacuousPostCalibrationPredictionAt

def toStructuralExplanationContext
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    StructuralExplanationContext
      (PostCalibrationPredictionModel
        Description Calibration Target Regime)
      (PostCalibrationPredictionConstraint
        Description Calibration Target Regime)
      (PostCalibrationPredictionPhenomenon
        Description Calibration Target Regime)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedPostCalibrationPredictionConstraint ∧
        regime = () ∧
          context.SelectedPostCalibrationPredictionSemanticsAt candidate ∧
            context.PostCalibrationPredictionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedPostCalibrationPredictionPhenomenon ∧
        regime = () ∧
          candidate.NonvacuousPostCalibrationPredictionAt

def DirectStructuralPostCalibrationPredictionExplanationAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedPostCalibrationPredictionPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (PostCalibrationPredictionModel
        Description Calibration Target Regime)
      (PostCalibrationPredictionDerivationConstraint
        Description Calibration Target Regime Derivation)
      (PostCalibrationPredictionPhenomenon
        Description Calibration Target Regime)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedPostCalibrationPredictionDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedPostCalibrationPredictionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralPostCalibrationPredictionExplanationAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedPostCalibrationPredictionPhenomenon ()

theorem established_prediction_iff_selected_and_nonvacuous
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime} :
    context.EstablishedPostCalibrationPredictionAt model ↔
      context.SelectedPostCalibrationPredictionSemanticsAt model ∧
        model.NonvacuousPostCalibrationPredictionAt :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    (claim : PostCalibrationPredictionClaim) : Prop :=
  match claim with
  | .selectedPostCalibrationPredictionSemantics =>
      context.SelectedPostCalibrationPredictionSemanticsAt model
  | .descriptionValid =>
      model.descriptionValidAt model.description model.regime
  | .calibrationFixesSelectedInput =>
      model.calibrationFixesSelectedInputAt
        model.calibration model.description model.regime
  | .targetOutsideCalibration =>
      model.targetOutsideCalibrationAt
        model.calibration model.description model.target model.regime
  | .noAdditionalCalibrationRequired =>
      model.noAdditionalCalibrationRequiredAt
        model.calibration model.description model.target model.regime
  | .predictionSetup =>
      context.PredictionSetupAt model
  | .targetPredictionCalculation =>
      context.TargetPredictionCalculationAt model
  | .routeApplicable =>
      context.PostCalibrationPredictionRouteApplicableAt model
  | .targetPredicted =>
      model.targetPredictedAt
        model.description model.calibration model.target model.regime
  | .establishedPostCalibrationPrediction =>
      context.EstablishedPostCalibrationPredictionAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime) :
    TheoryModelContext
      (PostCalibrationPredictionWorld
        World Description Calibration Target Regime)
      (PostCalibrationPredictionTheory
        Theory Description Calibration Target Regime)
      (PostCalibrationPredictionModel
        Description Calibration Target Regime)
      PostCalibrationPredictionClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedValidPostCalibrationDescriptionAt model ∧
        interpretation.theoryUsesPredictionModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedValidPostCalibrationDescriptionAt model ∧
        interpretation.predictionModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesPredictionModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.predictionModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def predictionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    PostCalibrationPredictionTheory
      Theory Description Calibration Target Regime :=
  ⟨theory, model⟩

def predictionWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) :
    PostCalibrationPredictionWorld
      World Description Calibration Target Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime)
    (theory : Theory)
    (world : World)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (predictionTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (predictionWorldAt world model) ()

def TheoryModelGroundedPostCalibrationPredictionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime)
    (theory : Theory)
    (world : World)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime) : Prop :=
  context.EstablishedPostCalibrationPredictionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_calculation_make_route_applicable
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (selected :
      context.SelectedPostCalibrationPredictionSemanticsAt model)
    (setup : context.PredictionSetupAt model)
    (calculation :
      context.TargetPredictionCalculationAt model) :
    context.PostCalibrationPredictionRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

/--
The raw selected route directly realizes the model-native phenomenon without
passing through the output-led established wrapper.
-/
theorem applicable_route_establishes_nonvacuous_post_calibration_prediction
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (applicable :
      context.PostCalibrationPredictionRouteApplicableAt model) :
    model.NonvacuousPostCalibrationPredictionAt := by
  rcases applicable with ⟨_selected, setup, calculation⟩
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2,
      calculation setup⟩

/-- The raw selected route structurally explains its selected phenomenon. -/
theorem
    applicable_route_realizes_structural_post_calibration_prediction_explanation
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (applicable :
      context.PostCalibrationPredictionRouteApplicableAt model) :
    context.DirectStructuralPostCalibrationPredictionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedPostCalibrationPredictionConstraint
      model.selectedPostCalibrationPredictionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable.1, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _candidateSemantics, candidateRoute⟩
    have nonvacuous :
        candidate.NonvacuousPostCalibrationPredictionAt :=
      context
        |>.applicable_route_establishes_nonvacuous_post_calibration_prediction
          candidateRoute
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized paper derivation and the raw shared route explain the selected
phenomenon without consuming the established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_post_calibration_prediction_explanation
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.PostCalibrationPredictionRouteApplicableAt model) :
    context.DirectSourceStructuralPostCalibrationPredictionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedPostCalibrationPredictionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedPostCalibrationPredictionPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable.1, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          _candidateSemantics, candidateRoute⟩
    have nonvacuous :
        candidate.NonvacuousPostCalibrationPredictionAt :=
      context
        |>.applicable_route_establishes_nonvacuous_post_calibration_prediction
          candidateRoute
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_post_calibration_prediction_explanation_exposes_derivation
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPostCalibrationPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_post_calibration_prediction_explanation_entails_ordinary_explanation
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPostCalibrationPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPostCalibrationPredictionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedPostCalibrationPredictionConstraint
      model.selectedPostCalibrationPredictionPhenomenon ()
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨rfl, _constraint, _regime, _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_nonvacuous_post_calibration_prediction
            candidateRoute⟩

/-- Structural explanation entails the direct realized target prediction. -/
theorem
    structural_post_calibration_prediction_explanation_entails_nonvacuous_prediction
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (explanation :
      context.DirectStructuralPostCalibrationPredictionExplanationAt model) :
    model.NonvacuousPostCalibrationPredictionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedPostCalibrationPredictionPhenomenon () explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_post_calibration_prediction
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (applicable :
      context.PostCalibrationPredictionRouteApplicableAt model) :
    context.EstablishedPostCalibrationPredictionAt model :=
  ⟨applicable.1, applicable.2.1.1, applicable.2.1.2.1,
    applicable.2.1.2.2.1, applicable.2.1.2.2.2,
    applicable.2.2 applicable.2.1⟩

/--
An established prediction exhibits the direct valid-description, calibration,
target-exclusion, no-additional-calibration, and predicted-target content at
its selected model. The imported target calculation has therefore been
applied to a real setup rather than remaining a vacuous implication.
-/
theorem established_prediction_exhibits_nonvacuous_post_calibration_route
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    model.NonvacuousPostCalibrationPredictionAt :=
  established.2

/--
An established post-calibration result realizes one active neutral prediction
sector. No empirical adequacy or correctness claim is inferred.
-/
theorem established_prediction_realizes_active_prediction_sector
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    model.DirectActivePostCalibrationPredictionAt :=
  model.nonvacuous_post_calibration_route_realizes_active_prediction
    established.2

theorem established_prediction_exposes_selected_semantics
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    context.SelectedPostCalibrationPredictionSemanticsAt model :=
  established.1

theorem established_prediction_exposes_complete_setup
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    context.PredictionSetupAt model :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_prediction_exposes_target_calculation
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    context.TargetPredictionCalculationAt model :=
  fun _setup => established.2.2.2.2.2

theorem established_prediction_exposes_complete_route
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    context.PostCalibrationPredictionRouteApplicableAt model :=
  ⟨established.1,
    context.established_prediction_exposes_complete_setup established,
    context.established_prediction_exposes_target_calculation established⟩

theorem established_prediction_exposes_distinct_uncalibrated_target
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    model.targetOutsideCalibrationAt
        model.calibration model.description model.target model.regime ∧
      model.noAdditionalCalibrationRequiredAt
          model.calibration model.description model.target model.regime ∧
        model.targetPredictedAt
          model.description model.calibration model.target model.regime :=
  ⟨established.2.2.2.1,
    established.2.2.2.2.1, established.2.2.2.2.2⟩

theorem established_prediction_realizes_every_shared_claim
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  have setup :=
    context.established_prediction_exposes_complete_setup established
  have calculation :=
    context.established_prediction_exposes_target_calculation established
  cases claim with
  | selectedPostCalibrationPredictionSemantics => exact established.1
  | descriptionValid => exact setup.1
  | calibrationFixesSelectedInput => exact setup.2.1
  | targetOutsideCalibration => exact setup.2.2.1
  | noAdditionalCalibrationRequired => exact setup.2.2.2
  | predictionSetup => exact setup
  | targetPredictionCalculation => exact calculation
  | routeApplicable => exact ⟨established.1, setup, calculation⟩
  | targetPredicted => exact established.2.2.2.2.2
  | establishedPostCalibrationPrediction => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime)
    (theory : Theory)
    (world : World)
    (model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime)
    (selectedValid :
      context.SelectedValidPostCalibrationDescriptionAt model)
    (theoryUses :
      interpretation.theoryUsesPredictionModel theory model)
    (represents :
      interpretation.predictionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedValid, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedValid, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_valid_description
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime}
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedValidPostCalibrationDescriptionAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime)
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (established :
      context.EstablishedPostCalibrationPredictionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedPostCalibrationPredictionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_prediction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime}
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (grounded :
      context.TheoryModelGroundedPostCalibrationPredictionAt
        interpretation theory world model) :
    context.PostCalibrationPredictionRouteApplicableAt model :=
  context.established_prediction_exposes_complete_route grounded.1

theorem grounded_prediction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime}
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (grounded :
      context.TheoryModelGroundedPostCalibrationPredictionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_prediction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime}
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (grounded :
      context.TheoryModelGroundedPostCalibrationPredictionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (predictionTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (predictionWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_prediction_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PostCalibrationPredictionInterpretation
        Theory World Description Calibration Target Regime}
    {theory : Theory}
    {world : World}
    {model :
      PostCalibrationPredictionModel
        Description Calibration Target Regime}
    (grounded :
      context.TheoryModelGroundedPostCalibrationPredictionAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedPostCalibrationPrediction ∧
      interpretation.physicalClaim
        world model .establishedPostCalibrationPrediction := by
  have transferred :=
    context.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded .establishedPostCalibrationPrediction
  exact ⟨transferred.1.2, transferred.2.2⟩

namespace Countermodels

def calibratedTargetWasAlsoInput :
    PostCalibrationPredictionContext Unit Unit Bool Unit where
  selectedDescription := ()
  selectedCalibration := ()
  selectedTarget := false
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ target _ => target = true
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => True

def calibratedTargetWasAlsoInputModel :
    PostCalibrationPredictionModel Unit Unit Bool Unit :=
  calibratedTargetWasAlsoInput.selectedModel

theorem completed_calibration_does_not_show_that_target_was_not_fitted :
    (calibratedTargetWasAlsoInput
        |>.SelectedPostCalibrationPredictionSemanticsAt
          calibratedTargetWasAlsoInputModel) ∧
      calibratedTargetWasAlsoInputModel.descriptionValidAt () () ∧
      calibratedTargetWasAlsoInputModel.calibrationFixesSelectedInputAt
        () () () ∧
      ¬calibratedTargetWasAlsoInputModel.targetOutsideCalibrationAt
        () () false () := by
  constructor
  · rfl
  · simp [
      calibratedTargetWasAlsoInputModel, calibratedTargetWasAlsoInput,
      selectedModel, modelAt]

theorem predicted_target_reused_in_calibration_is_not_an_active_post_calibration_prediction :
    let model := calibratedTargetWasAlsoInputModel
    model.toPredictionContext.predicts
        model.selectedCalibratedPredictionDescription model.target () ∧
      ¬model.toPredictionContext.observableIn model.target model.regime ∧
        ¬model.DirectActivePostCalibrationPredictionAt := by
  simp [calibratedTargetWasAlsoInputModel, calibratedTargetWasAlsoInput,
    selectedModel, modelAt,
    PostCalibrationPredictionModel.toPredictionContext,
    PostCalibrationPredictionModel.selectedCalibratedPredictionDescription,
    PostCalibrationPredictionModel.selectedTargetSector,
    PostCalibrationPredictionModel.DirectActivePostCalibrationPredictionAt,
    PredictionContext.ActivePredictionSectorAt]

def parameterFreeButUncalculated :
    PostCalibrationPredictionContext Unit Unit Unit Unit where
  selectedDescription := ()
  selectedCalibration := ()
  selectedTarget := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ _ _ => True
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => False

def parameterFreeButUncalculatedModel :
    PostCalibrationPredictionModel Unit Unit Unit Unit :=
  parameterFreeButUncalculated.selectedModel

theorem no_additional_parameter_does_not_perform_target_calculation :
    (parameterFreeButUncalculated
        |>.SelectedPostCalibrationPredictionSemanticsAt
          parameterFreeButUncalculatedModel) ∧
      parameterFreeButUncalculatedModel.PredictionSetup ∧
      ¬parameterFreeButUncalculatedModel.targetPredictedAt () () () () := by
  exact
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩, id⟩

theorem parameter_free_uncalculated_target_is_not_an_active_prediction :
    let model := parameterFreeButUncalculatedModel
    model.toPredictionContext.observableIn model.target model.regime ∧
      ¬model.toPredictionContext.predicts
          model.selectedCalibratedPredictionDescription model.target () ∧
        ¬model.DirectActivePostCalibrationPredictionAt := by
  simp [parameterFreeButUncalculatedModel, parameterFreeButUncalculated,
    selectedModel, modelAt,
    PostCalibrationPredictionModel.toPredictionContext,
    PostCalibrationPredictionModel.selectedCalibratedPredictionDescription,
    PostCalibrationPredictionModel.selectedTargetSector,
    PostCalibrationPredictionModel.DirectActivePostCalibrationPredictionAt,
    PredictionContext.ActivePredictionSectorAt]

def vacuousCalculationWithoutSetup :
    PostCalibrationPredictionContext Unit Unit Unit Unit where
  selectedDescription := ()
  selectedCalibration := ()
  selectedTarget := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  calibrationFixesSelectedInputAt := fun _ _ _ => False
  targetOutsideCalibrationAt := fun _ _ _ _ => False
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => False
  targetPredictedAt := fun _ _ _ _ => False

def vacuousCalculationWithoutSetupModel :
    PostCalibrationPredictionModel Unit Unit Unit Unit :=
  vacuousCalculationWithoutSetup.selectedModel

theorem implication_valued_calculation_without_setup_is_not_applicable :
    (vacuousCalculationWithoutSetup
        |>.SelectedPostCalibrationPredictionSemanticsAt
          vacuousCalculationWithoutSetupModel) ∧
      vacuousCalculationWithoutSetupModel.TargetPredictionCalculation ∧
      ¬(vacuousCalculationWithoutSetup
        |>.PostCalibrationPredictionRouteApplicableAt
          vacuousCalculationWithoutSetupModel) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1

theorem
    implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationWithoutSetupModel.TargetPredictionCalculation /\
      ¬vacuousCalculationWithoutSetupModel.NonvacuousPostCalibrationPredictionAt := by
  refine ⟨?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1

/-!
The direct witness below is deliberately finite. Every selected Bool datum and
every route-used relation is true exactly at one post-calibration prediction
model, so mutating any retained component breaks the realized prediction
itself rather than merely changing an exact-record equality.
-/

def directPredictionContext :
    PostCalibrationPredictionContext Bool Bool Bool Bool where
  selectedDescription := false
  selectedCalibration := false
  selectedTarget := false
  selectedRegime := false
  descriptionValidAt :=
    fun description regime =>
      description = false ∧ regime = false
  calibrationFixesSelectedInputAt :=
    fun calibration description regime =>
      calibration = false ∧ description = false ∧ regime = false
  targetOutsideCalibrationAt :=
    fun calibration description target regime =>
      calibration = false ∧ description = false ∧ target = false ∧
        regime = false
  noAdditionalCalibrationRequiredAt :=
    fun calibration description target regime =>
      calibration = false ∧ description = false ∧ target = false ∧
        regime = false
  targetPredictedAt :=
    fun description calibration target regime =>
      description = false ∧ calibration = false ∧ target = false ∧
        regime = false

def directPredictionModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  directPredictionContext.selectedModel

theorem direct_prediction_model_realizes_nonvacuous_post_calibration_prediction :
    directPredictionModel.NonvacuousPostCalibrationPredictionAt := by
  simp [PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
    directPredictionModel, directPredictionContext, selectedModel, modelAt]

theorem direct_prediction_route_is_applicable :
    directPredictionContext.PostCalibrationPredictionRouteApplicableAt
      directPredictionModel :=
  directPredictionContext.established_prediction_exposes_complete_route
    ⟨rfl,
      direct_prediction_model_realizes_nonvacuous_post_calibration_prediction⟩

theorem direct_prediction_model_realizes_ordinary_structural_explanation :
    directPredictionContext.DirectStructuralPostCalibrationPredictionExplanationAt
      directPredictionModel :=
  directPredictionContext
    |>.applicable_route_realizes_structural_post_calibration_prediction_explanation
      direct_prediction_route_is_applicable

def absentPostCalibrationPredictionDerivation : Unit → Prop :=
  fun _ => False

/--
A completed shared prediction and ordinary explanation do not manufacture a
paper-local post-calibration derivation witness.
-/
theorem
    completed_post_calibration_prediction_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    directPredictionContext.EstablishedPostCalibrationPredictionAt
        directPredictionModel ∧
      (directPredictionContext
        |>.DirectStructuralPostCalibrationPredictionExplanationAt
          directPredictionModel) ∧
        ¬(directPredictionContext
          |>.DirectSourceStructuralPostCalibrationPredictionExplanationAt
            directPredictionModel () absentPostCalibrationPredictionDerivation) := by
  refine
    ⟨⟨rfl,
        direct_prediction_model_realizes_nonvacuous_post_calibration_prediction⟩,
      direct_prediction_model_realizes_ordinary_structural_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    directPredictionContext
      |>.source_structural_post_calibration_prediction_explanation_exposes_derivation
        sourceExplanation

inductive DirectPostCalibrationPredictionIndex where
  | description
  | calibration
  | target
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectPostCalibrationPredictionIndex
    (index : DirectPostCalibrationPredictionIndex) :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  match index with
  | .description => { directPredictionModel with description := true }
  | .calibration => { directPredictionModel with calibration := true }
  | .target => { directPredictionModel with target := true }
  | .regime => { directPredictionModel with regime := true }

inductive DirectPostCalibrationPredictionRelation where
  | descriptionValidity
  | calibrationFixing
  | targetExclusion
  | noAdditionalCalibration
  | targetPrediction
deriving DecidableEq, Repr

def modelWithChangedDirectPostCalibrationPredictionRelation
    (relation : DirectPostCalibrationPredictionRelation) :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  match relation with
  | .descriptionValidity =>
      { directPredictionModel with
          descriptionValidAt := fun _ _ => False }
  | .calibrationFixing =>
      { directPredictionModel with
          calibrationFixesSelectedInputAt := fun _ _ _ => False }
  | .targetExclusion =>
      { directPredictionModel with
          targetOutsideCalibrationAt := fun _ _ _ _ => False }
  | .noAdditionalCalibration =>
      { directPredictionModel with
          noAdditionalCalibrationRequiredAt := fun _ _ _ _ => False }
  | .targetPrediction =>
      { directPredictionModel with
          targetPredictedAt := fun _ _ _ _ => False }

theorem all_four_post_calibration_indices_change_direct_prediction_semantics :
    directPredictionModel.NonvacuousPostCalibrationPredictionAt /\
      forall index,
        ¬(modelWithChangedDirectPostCalibrationPredictionIndex index
          |>.NonvacuousPostCalibrationPredictionAt) := by
  constructor
  · exact
      direct_prediction_model_realizes_nonvacuous_post_calibration_prediction
  · intro index
    cases index <;>
      simp [modelWithChangedDirectPostCalibrationPredictionIndex,
        PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
        directPredictionModel, directPredictionContext, selectedModel, modelAt]

theorem all_five_post_calibration_relations_change_direct_prediction_semantics :
    directPredictionModel.NonvacuousPostCalibrationPredictionAt /\
      forall relation,
        ¬(modelWithChangedDirectPostCalibrationPredictionRelation relation
          |>.NonvacuousPostCalibrationPredictionAt) := by
  constructor
  · exact
      direct_prediction_model_realizes_nonvacuous_post_calibration_prediction
  · intro relation
    cases relation <;>
      simp [modelWithChangedDirectPostCalibrationPredictionRelation,
        PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
        directPredictionModel, directPredictionContext, selectedModel, modelAt]

def completedPrediction :
    PostCalibrationPredictionContext Unit Unit Unit Unit where
  selectedDescription := ()
  selectedCalibration := ()
  selectedTarget := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ _ _ => True
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => True

def completedPredictionModel :
    PostCalibrationPredictionModel Unit Unit Unit Unit :=
  completedPrediction.selectedModel

def completedPredictionRoute :
    completedPrediction.PostCalibrationPredictionRouteApplicableAt
      completedPredictionModel := by
  have setup : completedPredictionModel.PredictionSetup :=
    ⟨trivial, trivial, trivial, trivial⟩
  exact ⟨rfl, setup, fun _ => trivial⟩

def establishedPrediction :
    completedPrediction.EstablishedPostCalibrationPredictionAt
      completedPredictionModel :=
  completedPrediction
    |>.applicable_route_establishes_post_calibration_prediction
      completedPredictionRoute

noncomputable def completedPredictionWithoutAgreementReadout :
    PostCalibrationEmpiricalBoundaryReadout Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  calibrationResidualValue := 0
  targetCalculationResidualValue := 0
  predictedTargetValue := 1
  observedTargetValue := 0
  observationToleranceValue := 1 / 10
  truncationAllowanceValue := 1 / 10

theorem established_model_prediction_does_not_supply_empirical_agreement :
    completedPrediction.EstablishedPostCalibrationPredictionAt
        completedPredictionModel ∧
      completedPredictionModel.MatchesEmpiricalBoundaryAt
          completedPredictionWithoutAgreementReadout ∧
        completedPredictionWithoutAgreementReadout.HasEmpiricalDisagreementAt ∧
          ¬completedPredictionWithoutAgreementReadout.HasEmpiricalAgreementAt := by
  refine ⟨establishedPrediction, ?_, ?_, ?_⟩
  · norm_num [PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithoutAgreementReadout, completedPredictionModel,
      completedPrediction, selectedModel, modelAt]
  · norm_num [PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithoutAgreementReadout]
  · norm_num [PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithoutAgreementReadout]

noncomputable def completedPredictionWithAgreementReadout :
    PostCalibrationEmpiricalBoundaryReadout Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  calibrationResidualValue := 0
  targetCalculationResidualValue := 0
  predictedTargetValue := 1
  observedTargetValue := 19 / 20
  observationToleranceValue := 1 / 20
  truncationAllowanceValue := 1 / 20

theorem established_model_prediction_can_support_bounded_empirical_agreement :
    completedPrediction.EstablishedPostCalibrationPredictionAt
        completedPredictionModel ∧
      completedPredictionModel.MatchesEmpiricalBoundaryAt
          completedPredictionWithAgreementReadout ∧
        completedPredictionWithAgreementReadout.HasEmpiricalAgreementAt ∧
          ¬completedPredictionWithAgreementReadout.HasEmpiricalDisagreementAt := by
  refine ⟨establishedPrediction, ?_, ?_, ?_⟩
  · norm_num [PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithAgreementReadout, completedPredictionModel,
      completedPrediction, selectedModel, modelAt]
  · norm_num [PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithAgreementReadout]
  · norm_num [PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      completedPredictionWithAgreementReadout]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedPrediction :
    PostCalibrationPredictionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPredictionModel := fun _ _ => True
  predictionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedPostCalibrationPrediction => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_prediction_does_not_supply_grounding :
    completedPrediction.EstablishedPostCalibrationPredictionAt
        completedPredictionModel ∧
      ¬completedPrediction.TheoryModelGroundingAt
        theoryRejectsEstablishedPrediction
          .selected .selected completedPredictionModel := by
  refine ⟨establishedPrediction, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      .establishedPostCalibrationPrediction establishedPrediction
  exact transferred.2

def declaredPredictionClaimsInterpretation :
    PostCalibrationPredictionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPredictionModel := fun _ _ => True
  predictionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem absent_valid_description_cannot_supply_theory_model_grounding :
    ¬vacuousCalculationWithoutSetup.TheoryModelGroundingAt
      declaredPredictionClaimsInterpretation
      TestTheory.selected TestWorld.selected
      vacuousCalculationWithoutSetupModel := by
  intro grounding
  exact
    (vacuousCalculationWithoutSetup
      |>.theory_model_grounding_exposes_selected_valid_description
        grounding).2

def declaredClaimsGroundingWithoutPredictionRoute :
    parameterFreeButUncalculated.TheoryModelGroundingAt
      declaredPredictionClaimsInterpretation
      TestTheory.selected TestWorld.selected
      parameterFreeButUncalculatedModel := by
  apply
    parameterFreeButUncalculated
      |>.theory_model_inputs_establish_grounding
  · exact ⟨rfl, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_prediction_route :
    parameterFreeButUncalculated.TheoryModelGroundingAt
        declaredPredictionClaimsInterpretation
        TestTheory.selected TestWorld.selected
        parameterFreeButUncalculatedModel ∧
      ¬parameterFreeButUncalculated.PostCalibrationPredictionRouteApplicableAt
        parameterFreeButUncalculatedModel :=
  ⟨declaredClaimsGroundingWithoutPredictionRoute,
    fun route => route.2.2 route.2.1⟩

theorem theory_and_world_prediction_claims_do_not_reconstruct_route :
    (∀ claim,
      (parameterFreeButUncalculated.toTheoryModelContext
        declaredPredictionClaimsInterpretation
        |>.theoryEntails
          (predictionTheoryAt
            TestTheory.selected parameterFreeButUncalculatedModel)
          claim ()) ∧
        (parameterFreeButUncalculated.toTheoryModelContext
          declaredPredictionClaimsInterpretation
          |>.trueIn
            (predictionWorldAt
              TestWorld.selected parameterFreeButUncalculatedModel)
            claim ())) ∧
      ¬(parameterFreeButUncalculated
        |>.PostCalibrationPredictionRouteApplicableAt
          parameterFreeButUncalculatedModel) := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.2 route.2.1

def selectedSemanticsContext :
    PostCalibrationPredictionContext Bool Bool Bool Bool where
  selectedDescription := false
  selectedCalibration := false
  selectedTarget := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => False
  calibrationFixesSelectedInputAt := fun _ _ _ => False
  targetOutsideCalibrationAt := fun _ _ _ _ => False
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => False
  targetPredictedAt := fun _ _ _ _ => False

def selectedSemanticsModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedCalibrationModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with calibration := true }

def changedTargetModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with target := true }

def changedRegimeModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedDescriptionValidityModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with descriptionValidAt := fun _ _ => True }

def changedCalibrationFixingModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    calibrationFixesSelectedInputAt := fun _ _ _ => True
  }

def changedTargetOutsideCalibrationModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    targetOutsideCalibrationAt := fun _ _ _ _ => True
  }

def changedNoAdditionalCalibrationModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  }

def changedTargetPredictionModel :
    PostCalibrationPredictionModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    targetPredictedAt := fun _ _ _ _ => True
  }

theorem all_four_selected_post_calibration_indices_are_observable :
    (selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedCalibrationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [
      changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.calibration) equal
    simp [
      changedCalibrationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.target) equal
    simp [
      changedTargetModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [
      changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_post_calibration_prediction_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedCalibrationFixingModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetOutsideCalibrationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedNoAdditionalCalibrationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetPredictionModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [
      changedDescriptionValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.calibrationFixesSelectedInputAt false false false)
        selected
    simp [
      changedCalibrationFixingModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.targetOutsideCalibrationAt false false false false)
        selected
    simp [
      changedTargetOutsideCalibrationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.noAdditionalCalibrationRequiredAt
            false false false false)
        selected
    simp [
      changedNoAdditionalCalibrationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.targetPredictedAt false false false false)
        selected
    simp [
      changedTargetPredictionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem
    selected_post_calibration_prediction_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedCalibrationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedRegimeModel)) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedCalibrationFixingModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetOutsideCalibrationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedNoAdditionalCalibrationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedPostCalibrationPredictionSemanticsAt
          changedTargetPredictionModel)) :=
  ⟨all_four_selected_post_calibration_indices_are_observable,
    selected_post_calibration_prediction_relations_are_not_semantically_inert⟩

inductive PhysicalPostCalibrationSource where
  | kaplanSavageWise1998CoupledPDS
  | bedaqueHammerVanKolck1998RunningThreeBody
  | epelbaumGloeckleMeissner1999ChiralPartialWaves
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationFitSector where
  | singletSWavePhaseShift
  | coupledSWavePhaseShift
  | atomDimerScatteringLength
  | lowSPWavesAndMixing
  | reusedTargetObservable
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationTarget where
  | coupledMixingAngle
  | coupledDWavePhaseShift
  | atomDimerEffectiveRange
  | tripletThreeDOnePhaseShift
  | extrapolatedTritonBinding
  | nonobservableDeuteronDStateProbability
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationRegulator where
  | pdsSubtractionPoint
  | runningThreeBodyCutoff
  | sharpChiralMomentumCutoff
  | exponentialChiralMomentumCutoff
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationKinematicVariable where
  | centerOfMassMomentum
  | laboratoryEnergy
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationSourceBridge where
  | kswLargeScatteringLengthRequiresPDSResummation
  | kswCoupledSWaveFitFixesThreeSelectedCombinations
  | kswQuotedSingletFitIsDistinctFromCoupledTripletCalibration
  | kswMixingAndDWaveAreNotFittedTargets
  | kswMixingAndDWaveRemainOnlyLeadingOrder
  | kswC0AndD2AppearOnlyInOneSubleadingCombination
  | kswLargeSubleadingCorrectionLimitsTruncationControl
  | bedaquePairwiseOnlyThreeBodyAmplitudeRemainsCutoffSensitive
  | bedaqueLeadingThreeBodyForceMustRunWithCutoff
  | bedaqueOneDatumFixesTheShortDistanceScale
  | bedaquePhaseLockingControlsOnlyLowMomentumCutoffs
  | bedaqueEffectiveRangeIsPredictedAsPointFiveSevenScatteringLength
  | bedaqueOnlyShallowBoundStateIsWithinEFTScope
  | bedaqueTritonApplicationIsAnEstimateNotEstablishedPrediction
  | egmNineLowWaveContactsAreFittedBelowOneHundredMeV
  | egmTripletDWaveIsExcludedFromTheFittedSector
  | egmFirstDWaveContactAppearsOnlyAtNextOrder
  | egmInelasticThresholdPrecedesDisplayedEnergyUpperBound
  | egmFiniteNNLOCutoffWindowIsNotExactCutoffIndependence
  | egmAccurateDWaveAgreementRequiresIndependentObservation
  | egmDeepBoundArtifactsNeedNotAffectLowEnergyObservables
  | egmDeuteronDStateProbabilityIsNotObservable
deriving DecidableEq, Repr

inductive PhysicalPostCalibrationInterpretiveClaim where
  | selectedUnfittedPredictionIsEstablished
  | noNewTargetParameterAutomaticallyPerformsCalculation
  | fittedAgreementAutomaticallyProvesIndependentPrediction
  | mixedOrderPredictionIsUniformlyComplete
  | separateC0AndD2ValuesAreIndividuallyIdentifiable
  | quotedSingletCouplingsAlsoCalibrateCoupledTripletTarget
  | pairwiseTwoBodyInputFixesThreeBodyObservables
  | namedRunningCountertermAutomaticallyLocksAsymptoticPhase
  | oneFittedThreeBodyDatumEstablishesTritonPrediction
  | finiteCutoffWindowEstablishesExactRegulatorIndependence
  | displayedEnergyRangeGuaranteesElasticValidity
  | anUnobservableDStateProbabilityIsMeasured
  | outOfRegimeDeepStateNecessarilySpoilsLowEnergyPhysics
deriving DecidableEq, Repr

structure PhysicalPostCalibrationReadout where
  source : PhysicalPostCalibrationSource
  fitSector : PhysicalPostCalibrationFitSector
  documentedNumericalFitSector : PhysicalPostCalibrationFitSector
  target : PhysicalPostCalibrationTarget
  regulator : PhysicalPostCalibrationRegulator
  kinematicVariable : PhysicalPostCalibrationKinematicVariable
  fitParameterCount : Nat
  additionalTargetParameterCount : Nat
  fittedKinematicUpperMeV : Nat
  predictionKinematicMeV : Nat
  fitOrder : Nat
  targetCalculatedOrder : Nat
  requiredUniformOrder : Nat
  targetIsCalibrated : Bool
  targetIsPhysicalObservable : Bool
  targetInEFTValidityWindow : Bool
  predictionCalculationCompleted : Bool
  observedAgreementEstablished : Bool
  exactRegulatorIndependenceEstablished : Bool
  allOrdersCompletionEstablished : Bool
  individualFittedCouplingsIdentified : Bool
  calibrationResidual : Real
  calculationResidual : Real
  predictedTargetValue : Real
  observedTargetValue : Real
  observationTolerance : Real
  truncationAllowance : Real
  pionMassSquared : Real
  reportedC0 : Real
  reportedD2 : Real
  alternativeC0 : Real
  alternativeD2 : Real
  leadingAmplitudeMagnitude : Real
  subleadingAmplitudeMagnitude : Real
  neglectedQuadraticMagnitude : Real
  twoBodyScatteringLength : Real
  threeBodyScatteringLength : Real
  threeBodyShortDistanceScale : Real
  firstCutoff : Real
  secondCutoff : Real
  lowMomentum : Real
  firstRunningCounterterm : Real
  secondRunningCounterterm : Real
  firstPairwiseOnlyAmplitude : Real
  secondPairwiseOnlyAmplitude : Real
  firstRenormalizedAmplitude : Real
  secondRenormalizedAmplitude : Real
  cutoffAgreementAllowance : Real
  effectiveRangePrediction : Real
  shallowBoundEnergyCoefficient : Real
  tritonPredictionEstablished : Bool
  regulatorLowerMeV : Nat
  regulatorUpperMeV : Nat
  selectedRegulatorMeV : Nat
  fittedContactCount : Nat
  firstDWaveContactOrder : Nat
  firstInelasticLabEnergyMeV : Nat
  displayedLabEnergyUpperMeV : Nat
  deuteronDStateProbabilityObservable : Bool
  deepStateBindingScale : Real
  eftBreakdownScale : Real
  deepStateInfluencesLowEnergy : Bool

noncomputable def physicalKSW1998CoupledPredictionReadout :
    PhysicalPostCalibrationReadout where
  source := .kaplanSavageWise1998CoupledPDS
  fitSector := .coupledSWavePhaseShift
  documentedNumericalFitSector := .singletSWavePhaseShift
  target := .coupledMixingAngle
  regulator := .pdsSubtractionPoint
  kinematicVariable := .centerOfMassMomentum
  fitParameterCount := 3
  additionalTargetParameterCount := 0
  fittedKinematicUpperMeV := 200
  predictionKinematicMeV := 150
  fitOrder := 1
  targetCalculatedOrder := 0
  requiredUniformOrder := 1
  targetIsCalibrated := false
  targetIsPhysicalObservable := true
  targetInEFTValidityWindow := true
  predictionCalculationCompleted := true
  observedAgreementEstablished := false
  exactRegulatorIndependenceEstablished := false
  allOrdersCompletionEstablished := false
  individualFittedCouplingsIdentified := false
  calibrationResidual := 0
  calculationResidual := 0
  predictedTargetValue := 1
  observedTargetValue := 0
  observationTolerance := 1 / 10
  truncationAllowance := 1 / 10
  pionMassSquared := 1
  reportedC0 := -334 / 100
  reportedD2 := -42 / 100
  alternativeC0 := -376 / 100
  alternativeD2 := 0
  leadingAmplitudeMagnitude := 1
  subleadingAmplitudeMagnitude := 3 / 5
  neglectedQuadraticMagnitude := 9 / 25
  twoBodyScatteringLength := 0
  threeBodyScatteringLength := 0
  threeBodyShortDistanceScale := 0
  firstCutoff := 0
  secondCutoff := 0
  lowMomentum := 0
  firstRunningCounterterm := 0
  secondRunningCounterterm := 0
  firstPairwiseOnlyAmplitude := 0
  secondPairwiseOnlyAmplitude := 0
  firstRenormalizedAmplitude := 0
  secondRenormalizedAmplitude := 0
  cutoffAgreementAllowance := 0
  effectiveRangePrediction := 0
  shallowBoundEnergyCoefficient := 0
  tritonPredictionEstablished := false
  regulatorLowerMeV := 0
  regulatorUpperMeV := 0
  selectedRegulatorMeV := 0
  fittedContactCount := 0
  firstDWaveContactOrder := 0
  firstInelasticLabEnergyMeV := 0
  displayedLabEnergyUpperMeV := 0
  deuteronDStateProbabilityObservable := false
  deepStateBindingScale := 0
  eftBreakdownScale := 0
  deepStateInfluencesLowEnergy := false

noncomputable def physicalBHvK1998ThreeBodyPredictionReadout :
    PhysicalPostCalibrationReadout where
  source := .bedaqueHammerVanKolck1998RunningThreeBody
  fitSector := .atomDimerScatteringLength
  documentedNumericalFitSector := .atomDimerScatteringLength
  target := .atomDimerEffectiveRange
  regulator := .runningThreeBodyCutoff
  kinematicVariable := .centerOfMassMomentum
  fitParameterCount := 1
  additionalTargetParameterCount := 0
  fittedKinematicUpperMeV := 0
  predictionKinematicMeV := 1
  fitOrder := 0
  targetCalculatedOrder := 0
  requiredUniformOrder := 0
  targetIsCalibrated := false
  targetIsPhysicalObservable := true
  targetInEFTValidityWindow := true
  predictionCalculationCompleted := true
  observedAgreementEstablished := false
  exactRegulatorIndependenceEstablished := false
  allOrdersCompletionEstablished := false
  individualFittedCouplingsIdentified := false
  calibrationResidual := 0
  calculationResidual := 0
  predictedTargetValue := 57
  observedTargetValue := 60
  observationTolerance := 1
  truncationAllowance := 1
  pionMassSquared := 0
  reportedC0 := 0
  reportedD2 := 0
  alternativeC0 := 0
  alternativeD2 := 0
  leadingAmplitudeMagnitude := 0
  subleadingAmplitudeMagnitude := 0
  neglectedQuadraticMagnitude := 0
  twoBodyScatteringLength := 100
  threeBodyScatteringLength := 156
  threeBodyShortDistanceScale := 5
  firstCutoff := 10
  secondCutoff := 20
  lowMomentum := 1
  firstRunningCounterterm := -1
  secondRunningCounterterm := 1
  firstPairwiseOnlyAmplitude := 0
  secondPairwiseOnlyAmplitude := 1
  firstRenormalizedAmplitude := 1
  secondRenormalizedAmplitude := 101 / 100
  cutoffAgreementAllowance := 1 / 100
  effectiveRangePrediction := 57
  shallowBoundEnergyCoefficient := 3 / 2
  tritonPredictionEstablished := false
  regulatorLowerMeV := 0
  regulatorUpperMeV := 0
  selectedRegulatorMeV := 0
  fittedContactCount := 0
  firstDWaveContactOrder := 0
  firstInelasticLabEnergyMeV := 0
  displayedLabEnergyUpperMeV := 0
  deuteronDStateProbabilityObservable := false
  deepStateBindingScale := 0
  eftBreakdownScale := 0
  deepStateInfluencesLowEnergy := false

noncomputable def physicalEGM1999DWavePredictionReadout :
    PhysicalPostCalibrationReadout where
  source := .epelbaumGloeckleMeissner1999ChiralPartialWaves
  fitSector := .lowSPWavesAndMixing
  documentedNumericalFitSector := .lowSPWavesAndMixing
  target := .tripletThreeDOnePhaseShift
  regulator := .sharpChiralMomentumCutoff
  kinematicVariable := .laboratoryEnergy
  fitParameterCount := 9
  additionalTargetParameterCount := 0
  fittedKinematicUpperMeV := 100
  predictionKinematicMeV := 200
  fitOrder := 2
  targetCalculatedOrder := 2
  requiredUniformOrder := 2
  targetIsCalibrated := false
  targetIsPhysicalObservable := true
  targetInEFTValidityWindow := true
  predictionCalculationCompleted := true
  observedAgreementEstablished := true
  exactRegulatorIndependenceEstablished := false
  allOrdersCompletionEstablished := false
  individualFittedCouplingsIdentified := true
  calibrationResidual := 0
  calculationResidual := 0
  predictedTargetValue := 1
  observedTargetValue := 99 / 100
  observationTolerance := 1 / 100
  truncationAllowance := 1 / 100
  pionMassSquared := 0
  reportedC0 := 0
  reportedD2 := 0
  alternativeC0 := 0
  alternativeD2 := 0
  leadingAmplitudeMagnitude := 0
  subleadingAmplitudeMagnitude := 0
  neglectedQuadraticMagnitude := 0
  twoBodyScatteringLength := 0
  threeBodyScatteringLength := 0
  threeBodyShortDistanceScale := 0
  firstCutoff := 0
  secondCutoff := 0
  lowMomentum := 0
  firstRunningCounterterm := 0
  secondRunningCounterterm := 0
  firstPairwiseOnlyAmplitude := 0
  secondPairwiseOnlyAmplitude := 0
  firstRenormalizedAmplitude := 1
  secondRenormalizedAmplitude := 101 / 100
  cutoffAgreementAllowance := 1 / 100
  effectiveRangePrediction := 0
  shallowBoundEnergyCoefficient := 0
  tritonPredictionEstablished := false
  regulatorLowerMeV := 600
  regulatorUpperMeV := 1000
  selectedRegulatorMeV := 875
  fittedContactCount := 9
  firstDWaveContactOrder := 3
  firstInelasticLabEnergyMeV := 280
  displayedLabEnergyUpperMeV := 300
  deuteronDStateProbabilityObservable := false
  deepStateBindingScale := 10
  eftBreakdownScale := 1
  deepStateInfluencesLowEnergy := false

noncomputable def physicalPostCalibrationEmpiricalBoundary
    (readout : PhysicalPostCalibrationReadout) :
    PostCalibrationEmpiricalBoundaryReadout Bool Bool Bool Bool where
  description := false
  calibration := false
  target := false
  regime := false
  calibrationResidualValue := readout.calibrationResidual
  targetCalculationResidualValue := readout.calculationResidual
  predictedTargetValue := readout.predictedTargetValue
  observedTargetValue := readout.observedTargetValue
  observationToleranceValue := readout.observationTolerance
  truncationAllowanceValue := readout.truncationAllowance

def PhysicalPostCalibrationPredictionAt
    (readout : PhysicalPostCalibrationReadout) : Prop :=
  0 < readout.fitParameterCount ∧
    readout.additionalTargetParameterCount = 0 ∧
      readout.targetIsCalibrated = false ∧
        readout.targetIsPhysicalObservable = true ∧
          readout.targetInEFTValidityWindow = true ∧
            readout.predictionCalculationCompleted = true ∧
              readout.calibrationResidual = 0 ∧
                readout.calculationResidual = 0 ∧
                  0 ≤ readout.observationTolerance ∧
                    0 ≤ readout.truncationAllowance ∧
                      readout.exactRegulatorIndependenceEstablished = false ∧
                        readout.allOrdersCompletionEstablished = false ∧
                          directPredictionModel.NonvacuousPostCalibrationPredictionAt ∧
                            directPredictionModel.MatchesEmpiricalBoundaryAt
                              (physicalPostCalibrationEmpiricalBoundary readout)

def PhysicalKSWCoupledPDSPostCalibrationAt
    (readout : PhysicalPostCalibrationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998CoupledPDS ∧
    readout.fitSector = .coupledSWavePhaseShift ∧
      readout.target = .coupledMixingAngle ∧
        readout.regulator = .pdsSubtractionPoint ∧
          PhysicalPostCalibrationPredictionAt readout ∧
            readout.kinematicVariable = .centerOfMassMomentum ∧
              readout.documentedNumericalFitSector = .singletSWavePhaseShift ∧
                readout.documentedNumericalFitSector ≠ readout.fitSector ∧
                  readout.fitParameterCount = 3 ∧
                    readout.fittedKinematicUpperMeV = 200 ∧
                      readout.predictionKinematicMeV ≤ readout.fittedKinematicUpperMeV ∧
                        readout.targetCalculatedOrder < readout.fitOrder ∧
                          readout.targetCalculatedOrder < readout.requiredUniformOrder ∧
                            0 < readout.pionMassSquared ∧
                              readout.reportedC0 +
                                  readout.reportedD2 * readout.pionMassSquared =
                                readout.alternativeC0 +
                                  readout.alternativeD2 * readout.pionMassSquared ∧
                                readout.reportedC0 ≠ readout.alternativeC0 ∧
                                  readout.individualFittedCouplingsIdentified = false ∧
                                    readout.leadingAmplitudeMagnitude <
                                      2 * readout.subleadingAmplitudeMagnitude ∧
                                      readout.neglectedQuadraticMagnitude =
                                        readout.subleadingAmplitudeMagnitude ^ 2 ∧
                                        readout.observedAgreementEstablished = false ∧
                                          (physicalPostCalibrationEmpiricalBoundary
                                            readout).HasEmpiricalDisagreementAt

def PhysicalBHvKRunningThreeBodyPostCalibrationAt
    (readout : PhysicalPostCalibrationReadout) : Prop :=
  readout.source = .bedaqueHammerVanKolck1998RunningThreeBody ∧
    readout.fitSector = .atomDimerScatteringLength ∧
      readout.target = .atomDimerEffectiveRange ∧
        readout.regulator = .runningThreeBodyCutoff ∧
          PhysicalPostCalibrationPredictionAt readout ∧
            readout.kinematicVariable = .centerOfMassMomentum ∧
              readout.documentedNumericalFitSector = .atomDimerScatteringLength ∧
              readout.fitParameterCount = 1 ∧
                readout.fittedKinematicUpperMeV < readout.predictionKinematicMeV ∧
                  readout.targetCalculatedOrder = readout.fitOrder ∧
                    0 < readout.twoBodyScatteringLength ∧
                      readout.threeBodyScatteringLength =
                        156 / 100 * readout.twoBodyScatteringLength ∧
                        readout.effectiveRangePrediction =
                          57 / 100 * readout.twoBodyScatteringLength ∧
                          readout.predictedTargetValue = readout.effectiveRangePrediction ∧
                            0 < readout.threeBodyShortDistanceScale ∧
                              0 < readout.lowMomentum ∧
                                readout.lowMomentum = readout.predictionKinematicMeV ∧
                                  readout.lowMomentum < readout.firstCutoff ∧
                                    readout.firstCutoff < readout.secondCutoff ∧
                                      readout.firstRunningCounterterm ≠
                                        readout.secondRunningCounterterm ∧
                                        readout.firstPairwiseOnlyAmplitude ≠
                                          readout.secondPairwiseOnlyAmplitude ∧
                                          0 < readout.cutoffAgreementAllowance ∧
                                            |readout.firstRenormalizedAmplitude -
                                                readout.secondRenormalizedAmplitude| ≤
                                              readout.cutoffAgreementAllowance ∧
                                              readout.shallowBoundEnergyCoefficient = 3 / 2 ∧
                                                readout.tritonPredictionEstablished = false ∧
                                                  readout.observedAgreementEstablished =
                                                    false ∧
                                                    (physicalPostCalibrationEmpiricalBoundary
                                                      readout).HasEmpiricalDisagreementAt

def PhysicalEGMChiralDWavePostCalibrationAt
    (readout : PhysicalPostCalibrationReadout) : Prop :=
  readout.source = .epelbaumGloeckleMeissner1999ChiralPartialWaves ∧
    readout.fitSector = .lowSPWavesAndMixing ∧
      readout.target = .tripletThreeDOnePhaseShift ∧
        readout.regulator = .sharpChiralMomentumCutoff ∧
          PhysicalPostCalibrationPredictionAt readout ∧
            readout.kinematicVariable = .laboratoryEnergy ∧
              readout.documentedNumericalFitSector = .lowSPWavesAndMixing ∧
              readout.fitParameterCount = 9 ∧
                readout.fittedContactCount = 9 ∧
                  readout.fittedKinematicUpperMeV = 100 ∧
                    readout.fittedKinematicUpperMeV < readout.predictionKinematicMeV ∧
                      readout.firstInelasticLabEnergyMeV = 280 ∧
                      readout.displayedLabEnergyUpperMeV = 300 ∧
                      readout.predictionKinematicMeV < readout.firstInelasticLabEnergyMeV ∧
                      readout.firstInelasticLabEnergyMeV < readout.displayedLabEnergyUpperMeV ∧
                      readout.predictionKinematicMeV ≤ readout.displayedLabEnergyUpperMeV ∧
                        readout.fitOrder = 2 ∧
                          readout.targetCalculatedOrder = readout.fitOrder ∧
                            readout.firstDWaveContactOrder = 3 ∧
                              readout.targetCalculatedOrder < readout.firstDWaveContactOrder ∧
                                readout.individualFittedCouplingsIdentified = true ∧
                                  readout.regulatorLowerMeV = 600 ∧
                                    readout.regulatorUpperMeV = 1000 ∧
                                      readout.regulatorLowerMeV ≤ readout.selectedRegulatorMeV ∧
                                        readout.selectedRegulatorMeV ≤
                                          readout.regulatorUpperMeV ∧
                                          readout.firstRenormalizedAmplitude ≠
                                            readout.secondRenormalizedAmplitude ∧
                                            |readout.firstRenormalizedAmplitude -
                                                readout.secondRenormalizedAmplitude| ≤
                                              readout.cutoffAgreementAllowance ∧
                                              readout.deuteronDStateProbabilityObservable = false ∧
                                                0 < readout.eftBreakdownScale ∧
                                                  readout.eftBreakdownScale <
                                                    readout.deepStateBindingScale ∧
                                                    readout.deepStateInfluencesLowEnergy = false ∧
                                                      readout.observedAgreementEstablished = true ∧
                                                        (physicalPostCalibrationEmpiricalBoundary
                                                          readout).HasEmpiricalAgreementAt

def PhysicalSourcePostCalibrationAt
    (source : PhysicalPostCalibrationSource)
    (readout : PhysicalPostCalibrationReadout) : Prop :=
  readout.source = source ∧ PhysicalPostCalibrationPredictionAt readout ∧
    ((source = .kaplanSavageWise1998CoupledPDS ∧
        PhysicalKSWCoupledPDSPostCalibrationAt readout) ∨
      (source = .bedaqueHammerVanKolck1998RunningThreeBody ∧
        PhysicalBHvKRunningThreeBodyPostCalibrationAt readout) ∨
      (source = .epelbaumGloeckleMeissner1999ChiralPartialWaves ∧
        PhysicalEGMChiralDWavePostCalibrationAt readout))

def physicalPostCalibrationSourceBridges :
    PhysicalPostCalibrationSource → List PhysicalPostCalibrationSourceBridge
  | .kaplanSavageWise1998CoupledPDS =>
      [.kswLargeScatteringLengthRequiresPDSResummation,
        .kswCoupledSWaveFitFixesThreeSelectedCombinations,
        .kswQuotedSingletFitIsDistinctFromCoupledTripletCalibration,
        .kswMixingAndDWaveAreNotFittedTargets,
        .kswMixingAndDWaveRemainOnlyLeadingOrder,
        .kswC0AndD2AppearOnlyInOneSubleadingCombination,
        .kswLargeSubleadingCorrectionLimitsTruncationControl]
  | .bedaqueHammerVanKolck1998RunningThreeBody =>
      [.bedaquePairwiseOnlyThreeBodyAmplitudeRemainsCutoffSensitive,
        .bedaqueLeadingThreeBodyForceMustRunWithCutoff,
        .bedaqueOneDatumFixesTheShortDistanceScale,
        .bedaquePhaseLockingControlsOnlyLowMomentumCutoffs,
        .bedaqueEffectiveRangeIsPredictedAsPointFiveSevenScatteringLength,
        .bedaqueOnlyShallowBoundStateIsWithinEFTScope,
        .bedaqueTritonApplicationIsAnEstimateNotEstablishedPrediction]
  | .epelbaumGloeckleMeissner1999ChiralPartialWaves =>
      [.egmNineLowWaveContactsAreFittedBelowOneHundredMeV,
        .egmTripletDWaveIsExcludedFromTheFittedSector,
        .egmFirstDWaveContactAppearsOnlyAtNextOrder,
        .egmInelasticThresholdPrecedesDisplayedEnergyUpperBound,
        .egmFiniteNNLOCutoffWindowIsNotExactCutoffIndependence,
        .egmAccurateDWaveAgreementRequiresIndependentObservation,
        .egmDeepBoundArtifactsNeedNotAffectLowEnergyObservables,
        .egmDeuteronDStateProbabilityIsNotObservable]

def physicalPostCalibrationInterpretationPossibility :
    PossibilityStatusContext
      PhysicalPostCalibrationInterpretiveClaim PhysicalPostCalibrationSource where
  consideredPossibleAt
    | .mixedOrderPredictionIsUniformlyComplete,
        .kaplanSavageWise1998CoupledPDS => True
    | .separateC0AndD2ValuesAreIndividuallyIdentifiable,
        .kaplanSavageWise1998CoupledPDS => True
    | .quotedSingletCouplingsAlsoCalibrateCoupledTripletTarget,
        .kaplanSavageWise1998CoupledPDS => True
    | .pairwiseTwoBodyInputFixesThreeBodyObservables,
        .bedaqueHammerVanKolck1998RunningThreeBody => True
    | .namedRunningCountertermAutomaticallyLocksAsymptoticPhase,
        .bedaqueHammerVanKolck1998RunningThreeBody => True
    | .oneFittedThreeBodyDatumEstablishesTritonPrediction,
        .bedaqueHammerVanKolck1998RunningThreeBody => True
    | .finiteCutoffWindowEstablishesExactRegulatorIndependence,
        .epelbaumGloeckleMeissner1999ChiralPartialWaves => True
    | .displayedEnergyRangeGuaranteesElasticValidity,
        .epelbaumGloeckleMeissner1999ChiralPartialWaves => True
    | .anUnobservableDStateProbabilityIsMeasured,
        .epelbaumGloeckleMeissner1999ChiralPartialWaves => True
    | .outOfRegimeDeepStateNecessarilySpoilsLowEnergyPhysics,
        .epelbaumGloeckleMeissner1999ChiralPartialWaves => True
    | _, _ => False

def physicalPostCalibrationInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalPostCalibrationInterpretiveClaim PhysicalPostCalibrationSource where
  establishedAt claim _ := claim = .selectedUnfittedPredictionIsEstablished

noncomputable def physicalKSWTargetReusedInFitControl :=
  { physicalKSW1998CoupledPredictionReadout with targetIsCalibrated := true }

noncomputable def physicalKSWAdditionalTargetParameterControl :=
  { physicalKSW1998CoupledPredictionReadout with
    additionalTargetParameterCount := 1 }

noncomputable def physicalKSWOutsideFittedMomentumControl :=
  { physicalKSW1998CoupledPredictionReadout with predictionKinematicMeV := 250 }

noncomputable def physicalKSWLaboratoryEnergySubstitutionControl :=
  { physicalKSW1998CoupledPredictionReadout with
    kinematicVariable := .laboratoryEnergy }

noncomputable def physicalKSWConflatedSingletCoupledFitControl :=
  { physicalKSW1998CoupledPredictionReadout with
    documentedNumericalFitSector := .coupledSWavePhaseShift }

noncomputable def physicalKSWClaimedUniformOrderControl :=
  { physicalKSW1998CoupledPredictionReadout with targetCalculatedOrder := 1 }

noncomputable def physicalKSWSeparateCouplingIdentificationControl :=
  { physicalKSW1998CoupledPredictionReadout with
    individualFittedCouplingsIdentified := true }

noncomputable def physicalBHvKMissingThreeBodyDatumControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with fitParameterCount := 0 }

noncomputable def physicalBHvKNonrunningCountertermControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with
    secondRunningCounterterm := -1 }

noncomputable def physicalBHvKReusedZeroEnergyDatumControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with predictionKinematicMeV := 0 }

noncomputable def physicalBHvKLaboratoryEnergySubstitutionControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with
    kinematicVariable := .laboratoryEnergy }

noncomputable def physicalBHvKUncontrolledPhaseLockControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with
    secondRenormalizedAmplitude := 2 }

noncomputable def physicalBHvKClaimedTritonPredictionControl :=
  { physicalBHvK1998ThreeBodyPredictionReadout with
    tritonPredictionEstablished := true }

noncomputable def physicalEGMFittedDWaveTargetControl :=
  { physicalEGM1999DWavePredictionReadout with targetIsCalibrated := true }

noncomputable def physicalEGMPrematureDWaveContactControl :=
  { physicalEGM1999DWavePredictionReadout with firstDWaveContactOrder := 2 }

noncomputable def physicalEGMOutsideCutoffWindowControl :=
  { physicalEGM1999DWavePredictionReadout with selectedRegulatorMeV := 1200 }

noncomputable def physicalEGMNoHigherEnergyExtrapolationControl :=
  { physicalEGM1999DWavePredictionReadout with predictionKinematicMeV := 100 }

noncomputable def physicalEGMCenterOfMassMomentumSubstitutionControl :=
  { physicalEGM1999DWavePredictionReadout with
    kinematicVariable := .centerOfMassMomentum }

noncomputable def physicalEGMAboveInelasticThresholdControl :=
  { physicalEGM1999DWavePredictionReadout with predictionKinematicMeV := 290 }

noncomputable def physicalEGMThresholdConflatedWithDisplayBoundControl :=
  { physicalEGM1999DWavePredictionReadout with
    firstInelasticLabEnergyMeV := 300 }

noncomputable def physicalEGMExactRegulatorIndependenceControl :=
  { physicalEGM1999DWavePredictionReadout with
    exactRegulatorIndependenceEstablished := true }

noncomputable def physicalEGMObservableDStateProbabilityControl :=
  { physicalEGM1999DWavePredictionReadout with
    deuteronDStateProbabilityObservable := true }

noncomputable def physicalEGMDeepStateContaminationControl :=
  { physicalEGM1999DWavePredictionReadout with
    deepStateInfluencesLowEnergy := true }

noncomputable def physicalEGMWrongIndependentObservationControl :=
  { physicalEGM1999DWavePredictionReadout with observedTargetValue := 2 }

theorem physical_ksw_coupled_mixed_order_prediction_is_nonvacuous :
    PhysicalSourcePostCalibrationAt .kaplanSavageWise1998CoupledPDS
        physicalKSW1998CoupledPredictionReadout ∧
      PhysicalKSWCoupledPDSPostCalibrationAt
        physicalKSW1998CoupledPredictionReadout := by
  have common : PhysicalPostCalibrationPredictionAt
      physicalKSW1998CoupledPredictionReadout := by
    norm_num [PhysicalPostCalibrationPredictionAt,
      physicalKSW1998CoupledPredictionReadout,
      PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
      PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      physicalPostCalibrationEmpiricalBoundary,
      directPredictionModel, directPredictionContext, selectedModel, modelAt]
  have source : PhysicalKSWCoupledPDSPostCalibrationAt
      physicalKSW1998CoupledPredictionReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalKSW1998CoupledPredictionReadout,
      physicalPostCalibrationEmpiricalBoundary,
      PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt]
    simp
  exact ⟨⟨rfl, common, Or.inl ⟨rfl, source⟩⟩, source⟩

theorem physical_bhv_k_one_datum_running_three_body_prediction_is_nonvacuous :
    PhysicalSourcePostCalibrationAt .bedaqueHammerVanKolck1998RunningThreeBody
        physicalBHvK1998ThreeBodyPredictionReadout ∧
      PhysicalBHvKRunningThreeBodyPostCalibrationAt
        physicalBHvK1998ThreeBodyPredictionReadout := by
  have common : PhysicalPostCalibrationPredictionAt
      physicalBHvK1998ThreeBodyPredictionReadout := by
    norm_num [PhysicalPostCalibrationPredictionAt,
      physicalBHvK1998ThreeBodyPredictionReadout,
      PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
      PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      physicalPostCalibrationEmpiricalBoundary,
      directPredictionModel, directPredictionContext, selectedModel, modelAt]
  have source : PhysicalBHvKRunningThreeBodyPostCalibrationAt
      physicalBHvK1998ThreeBodyPredictionReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalBHvK1998ThreeBodyPredictionReadout,
      physicalPostCalibrationEmpiricalBoundary,
      PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt]
    rfl
  exact ⟨⟨rfl, common, Or.inr (Or.inl ⟨rfl, source⟩)⟩, source⟩

theorem physical_egm_nine_contact_unfitted_d_wave_prediction_is_nonvacuous :
    PhysicalSourcePostCalibrationAt
        .epelbaumGloeckleMeissner1999ChiralPartialWaves
          physicalEGM1999DWavePredictionReadout ∧
      PhysicalEGMChiralDWavePostCalibrationAt
        physicalEGM1999DWavePredictionReadout := by
  have common : PhysicalPostCalibrationPredictionAt
      physicalEGM1999DWavePredictionReadout := by
    norm_num [PhysicalPostCalibrationPredictionAt,
      physicalEGM1999DWavePredictionReadout,
      PostCalibrationPredictionModel.NonvacuousPostCalibrationPredictionAt,
      PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      physicalPostCalibrationEmpiricalBoundary,
      directPredictionModel, directPredictionContext, selectedModel, modelAt]
  have source : PhysicalEGMChiralDWavePostCalibrationAt
      physicalEGM1999DWavePredictionReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalEGM1999DWavePredictionReadout,
      physicalPostCalibrationEmpiricalBoundary,
      PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt]
  exact ⟨⟨rfl, common, Or.inr (Or.inr ⟨rfl, source⟩)⟩, source⟩

theorem coupled_s_wave_fit_does_not_supply_uniform_mixing_order_or_identifiable_couplings :
    PhysicalKSWCoupledPDSPostCalibrationAt
        physicalKSW1998CoupledPredictionReadout ∧
      physicalKSW1998CoupledPredictionReadout.targetCalculatedOrder <
          physicalKSW1998CoupledPredictionReadout.fitOrder ∧
        physicalKSW1998CoupledPredictionReadout.predictionKinematicMeV ≤
            physicalKSW1998CoupledPredictionReadout.fittedKinematicUpperMeV ∧
          physicalKSW1998CoupledPredictionReadout.documentedNumericalFitSector ≠
              physicalKSW1998CoupledPredictionReadout.fitSector ∧
            physicalKSW1998CoupledPredictionReadout.reportedC0 ≠
                physicalKSW1998CoupledPredictionReadout.alternativeC0 ∧
              ¬PhysicalPostCalibrationPredictionAt physicalKSWTargetReusedInFitControl ∧
                ¬PhysicalPostCalibrationPredictionAt
                    physicalKSWAdditionalTargetParameterControl ∧
                  ¬PhysicalKSWCoupledPDSPostCalibrationAt
                      physicalKSWOutsideFittedMomentumControl ∧
                    ¬PhysicalKSWCoupledPDSPostCalibrationAt
                        physicalKSWLaboratoryEnergySubstitutionControl ∧
                      ¬PhysicalKSWCoupledPDSPostCalibrationAt
                          physicalKSWConflatedSingletCoupledFitControl ∧
                        ¬PhysicalKSWCoupledPDSPostCalibrationAt
                            physicalKSWClaimedUniformOrderControl ∧
                          ¬PhysicalKSWCoupledPDSPostCalibrationAt
                            physicalKSWSeparateCouplingIdentificationControl := by
  obtain ⟨_, source⟩ :=
    physical_ksw_coupled_mixed_order_prediction_is_nonvacuous
  refine ⟨source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalKSW1998CoupledPredictionReadout]
  · norm_num [physicalKSW1998CoupledPredictionReadout]
  · simp [physicalKSW1998CoupledPredictionReadout]
  · norm_num [physicalKSW1998CoupledPredictionReadout]
  · norm_num [PhysicalPostCalibrationPredictionAt,
      physicalKSWTargetReusedInFitControl,
      physicalKSW1998CoupledPredictionReadout]
  · norm_num [PhysicalPostCalibrationPredictionAt,
      physicalKSWAdditionalTargetParameterControl,
      physicalKSW1998CoupledPredictionReadout]
  · norm_num [PhysicalKSWCoupledPDSPostCalibrationAt,
      physicalKSWOutsideFittedMomentumControl,
      physicalKSW1998CoupledPredictionReadout]
  · simp [PhysicalKSWCoupledPDSPostCalibrationAt,
      physicalKSWLaboratoryEnergySubstitutionControl,
      physicalKSW1998CoupledPredictionReadout]
  · simp [PhysicalKSWCoupledPDSPostCalibrationAt,
      physicalKSWConflatedSingletCoupledFitControl,
      physicalKSW1998CoupledPredictionReadout]
  · norm_num [PhysicalKSWCoupledPDSPostCalibrationAt,
      physicalKSWClaimedUniformOrderControl,
      physicalKSW1998CoupledPredictionReadout]
  · norm_num [PhysicalKSWCoupledPDSPostCalibrationAt,
      physicalKSWSeparateCouplingIdentificationControl,
      physicalKSW1998CoupledPredictionReadout]

theorem one_three_body_datum_requires_running_phase_lock_and_does_not_establish_triton_binding :
    PhysicalBHvKRunningThreeBodyPostCalibrationAt
        physicalBHvK1998ThreeBodyPredictionReadout ∧
      physicalBHvK1998ThreeBodyPredictionReadout.effectiveRangePrediction =
          57 / 100 *
            physicalBHvK1998ThreeBodyPredictionReadout.twoBodyScatteringLength ∧
        physicalBHvK1998ThreeBodyPredictionReadout.fittedKinematicUpperMeV <
            physicalBHvK1998ThreeBodyPredictionReadout.predictionKinematicMeV ∧
          physicalBHvK1998ThreeBodyPredictionReadout.firstPairwiseOnlyAmplitude ≠
              physicalBHvK1998ThreeBodyPredictionReadout.secondPairwiseOnlyAmplitude ∧
            ¬PhysicalPostCalibrationPredictionAt
                physicalBHvKMissingThreeBodyDatumControl ∧
              ¬PhysicalBHvKRunningThreeBodyPostCalibrationAt
                  physicalBHvKReusedZeroEnergyDatumControl ∧
                ¬PhysicalBHvKRunningThreeBodyPostCalibrationAt
                    physicalBHvKLaboratoryEnergySubstitutionControl ∧
                  ¬PhysicalBHvKRunningThreeBodyPostCalibrationAt
                      physicalBHvKNonrunningCountertermControl ∧
                    ¬PhysicalBHvKRunningThreeBodyPostCalibrationAt
                        physicalBHvKUncontrolledPhaseLockControl ∧
                      ¬PhysicalBHvKRunningThreeBodyPostCalibrationAt
                        physicalBHvKClaimedTritonPredictionControl := by
  obtain ⟨_, source⟩ :=
    physical_bhv_k_one_datum_running_three_body_prediction_is_nonvacuous
  refine ⟨source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [PhysicalPostCalibrationPredictionAt,
      physicalBHvKMissingThreeBodyDatumControl,
      physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [PhysicalBHvKRunningThreeBodyPostCalibrationAt,
      physicalBHvKReusedZeroEnergyDatumControl,
      physicalBHvK1998ThreeBodyPredictionReadout]
  · simp [PhysicalBHvKRunningThreeBodyPostCalibrationAt,
      physicalBHvKLaboratoryEnergySubstitutionControl,
      physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [PhysicalBHvKRunningThreeBodyPostCalibrationAt,
      physicalBHvKNonrunningCountertermControl,
      physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [PhysicalBHvKRunningThreeBodyPostCalibrationAt,
      physicalBHvKUncontrolledPhaseLockControl,
      physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [PhysicalBHvKRunningThreeBodyPostCalibrationAt,
      physicalBHvKClaimedTritonPredictionControl,
      physicalBHvK1998ThreeBodyPredictionReadout]

theorem unfitted_chiral_d_wave_requires_order_and_finite_regulator_scope :
    PhysicalEGMChiralDWavePostCalibrationAt
        physicalEGM1999DWavePredictionReadout ∧
      physicalEGM1999DWavePredictionReadout.fittedContactCount = 9 ∧
        physicalEGM1999DWavePredictionReadout.targetCalculatedOrder <
            physicalEGM1999DWavePredictionReadout.firstDWaveContactOrder ∧
          physicalEGM1999DWavePredictionReadout.fittedKinematicUpperMeV <
              physicalEGM1999DWavePredictionReadout.predictionKinematicMeV ∧
            physicalEGM1999DWavePredictionReadout.predictionKinematicMeV <
                physicalEGM1999DWavePredictionReadout.firstInelasticLabEnergyMeV ∧
              physicalEGM1999DWavePredictionReadout.firstInelasticLabEnergyMeV <
                  physicalEGM1999DWavePredictionReadout.displayedLabEnergyUpperMeV ∧
                physicalEGM1999DWavePredictionReadout.regulatorLowerMeV ≤
                    physicalEGM1999DWavePredictionReadout.selectedRegulatorMeV ∧
                  physicalEGM1999DWavePredictionReadout.selectedRegulatorMeV ≤
                      physicalEGM1999DWavePredictionReadout.regulatorUpperMeV ∧
                    ¬PhysicalPostCalibrationPredictionAt
                        physicalEGMFittedDWaveTargetControl ∧
                      ¬PhysicalEGMChiralDWavePostCalibrationAt
                          physicalEGMPrematureDWaveContactControl ∧
                        ¬PhysicalEGMChiralDWavePostCalibrationAt
                            physicalEGMOutsideCutoffWindowControl ∧
                          ¬PhysicalEGMChiralDWavePostCalibrationAt
                              physicalEGMNoHigherEnergyExtrapolationControl ∧
                            ¬PhysicalEGMChiralDWavePostCalibrationAt
                                physicalEGMCenterOfMassMomentumSubstitutionControl ∧
                              ¬PhysicalEGMChiralDWavePostCalibrationAt
                                  physicalEGMAboveInelasticThresholdControl ∧
                                ¬PhysicalEGMChiralDWavePostCalibrationAt
                                    physicalEGMThresholdConflatedWithDisplayBoundControl ∧
                                  ¬PhysicalPostCalibrationPredictionAt
                                    physicalEGMExactRegulatorIndependenceControl := by
  obtain ⟨_, source⟩ :=
    physical_egm_nine_contact_unfitted_d_wave_prediction_is_nonvacuous
  refine ⟨source, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalPostCalibrationPredictionAt,
      physicalEGMFittedDWaveTargetControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMPrematureDWaveContactControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMOutsideCutoffWindowControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMNoHigherEnergyExtrapolationControl,
      physicalEGM1999DWavePredictionReadout]
  · simp [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMCenterOfMassMomentumSubstitutionControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMAboveInelasticThresholdControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMThresholdConflatedWithDisplayBoundControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalPostCalibrationPredictionAt,
      physicalEGMExactRegulatorIndependenceControl,
      physicalEGM1999DWavePredictionReadout]

theorem chiral_empirical_agreement_does_not_make_d_state_observable_or_deep_state_physical :
    (physicalPostCalibrationEmpiricalBoundary
        physicalEGM1999DWavePredictionReadout).HasEmpiricalAgreementAt ∧
      physicalEGM1999DWavePredictionReadout.eftBreakdownScale <
          physicalEGM1999DWavePredictionReadout.deepStateBindingScale ∧
        physicalEGM1999DWavePredictionReadout.deepStateInfluencesLowEnergy =
            false ∧
          ¬PhysicalEGMChiralDWavePostCalibrationAt
              physicalEGMObservableDStateProbabilityControl ∧
            ¬PhysicalEGMChiralDWavePostCalibrationAt
                physicalEGMDeepStateContaminationControl ∧
              ¬PhysicalEGMChiralDWavePostCalibrationAt
                physicalEGMWrongIndependentObservationControl := by
  obtain ⟨_, source⟩ :=
    physical_egm_nine_contact_unfitted_d_wave_prediction_is_nonvacuous
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · norm_num [physicalPostCalibrationEmpiricalBoundary,
      physicalEGM1999DWavePredictionReadout,
      PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt]
  · norm_num [physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMObservableDStateProbabilityControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMDeepStateContaminationControl,
      physicalEGM1999DWavePredictionReadout]
  · norm_num [PhysicalEGMChiralDWavePostCalibrationAt,
      physicalEGMWrongIndependentObservationControl,
      physicalEGM1999DWavePredictionReadout,
      physicalPostCalibrationEmpiricalBoundary,
      PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt]

theorem nuclear_post_calibration_source_overclaims_remain_epistemically_open :
    physicalPostCalibrationInterpretationPossibility.TentativeAt
        physicalPostCalibrationInterpretationEstablishment
          .mixedOrderPredictionIsUniformlyComplete
            .kaplanSavageWise1998CoupledPDS ∧
      physicalPostCalibrationInterpretationPossibility.TentativeAt
          physicalPostCalibrationInterpretationEstablishment
            .separateC0AndD2ValuesAreIndividuallyIdentifiable
              .kaplanSavageWise1998CoupledPDS ∧
        physicalPostCalibrationInterpretationPossibility.TentativeAt
            physicalPostCalibrationInterpretationEstablishment
              .quotedSingletCouplingsAlsoCalibrateCoupledTripletTarget
                .kaplanSavageWise1998CoupledPDS ∧
          physicalPostCalibrationInterpretationPossibility.TentativeAt
              physicalPostCalibrationInterpretationEstablishment
                .pairwiseTwoBodyInputFixesThreeBodyObservables
                  .bedaqueHammerVanKolck1998RunningThreeBody ∧
            physicalPostCalibrationInterpretationPossibility.TentativeAt
                physicalPostCalibrationInterpretationEstablishment
                  .oneFittedThreeBodyDatumEstablishesTritonPrediction
                    .bedaqueHammerVanKolck1998RunningThreeBody ∧
              physicalPostCalibrationInterpretationPossibility.TentativeAt
                  physicalPostCalibrationInterpretationEstablishment
                    .finiteCutoffWindowEstablishesExactRegulatorIndependence
                      .epelbaumGloeckleMeissner1999ChiralPartialWaves ∧
                physicalPostCalibrationInterpretationPossibility.TentativeAt
                    physicalPostCalibrationInterpretationEstablishment
                      .displayedEnergyRangeGuaranteesElasticValidity
                        .epelbaumGloeckleMeissner1999ChiralPartialWaves := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalPostCalibrationInterpretationPossibility,
    physicalPostCalibrationInterpretationEstablishment]

theorem
    nuclear_post_calibration_distinguishes_coupled_mixed_order_running_three_body_and_unfitted_chiral_d_wave :
    PhysicalSourcePostCalibrationAt .kaplanSavageWise1998CoupledPDS
        physicalKSW1998CoupledPredictionReadout ∧
      PhysicalSourcePostCalibrationAt .bedaqueHammerVanKolck1998RunningThreeBody
          physicalBHvK1998ThreeBodyPredictionReadout ∧
        PhysicalSourcePostCalibrationAt
            .epelbaumGloeckleMeissner1999ChiralPartialWaves
              physicalEGM1999DWavePredictionReadout ∧
          physicalKSW1998CoupledPredictionReadout.targetCalculatedOrder <
              physicalKSW1998CoupledPredictionReadout.fitOrder ∧
            physicalBHvK1998ThreeBodyPredictionReadout.effectiveRangePrediction =
                57 / 100 *
                  physicalBHvK1998ThreeBodyPredictionReadout.twoBodyScatteringLength ∧
              physicalEGM1999DWavePredictionReadout.fittedContactCount = 9 ∧
                physicalEGM1999DWavePredictionReadout.targetCalculatedOrder <
                    physicalEGM1999DWavePredictionReadout.firstDWaveContactOrder ∧
                  physicalEGM1999DWavePredictionReadout.exactRegulatorIndependenceEstablished =
                    false := by
  obtain ⟨ksw, _⟩ :=
    physical_ksw_coupled_mixed_order_prediction_is_nonvacuous
  obtain ⟨bhvk, _⟩ :=
    physical_bhv_k_one_datum_running_three_body_prediction_is_nonvacuous
  obtain ⟨egm, _⟩ :=
    physical_egm_nine_contact_unfitted_d_wave_prediction_is_nonvacuous
  refine ⟨ksw, bhvk, egm, ?_, ?_, rfl, ?_, rfl⟩
  · norm_num [physicalKSW1998CoupledPredictionReadout]
  · norm_num [physicalBHvK1998ThreeBodyPredictionReadout]
  · norm_num [physicalEGM1999DWavePredictionReadout]

end Countermodels

end PostCalibrationPredictionContext

end PhysicsLogic.Framework
