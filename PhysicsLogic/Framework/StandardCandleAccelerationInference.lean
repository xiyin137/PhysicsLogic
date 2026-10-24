import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.UncertaintyAssessment
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Standard-Candle Acceleration Inference

Riess et al. 1998 and Perlmutter et al. 1999 independently realize the same
narrow inference. Calibrated standard-candle observations are assembled in a
declared regime, fitted within a selected cosmological model family, compared
with a selected nonaccelerating reference model, interpreted through a
paper-local acceleration criterion, and tested against identified systematic
effects while unquantified alternatives remain visible.

The shared inference does not identify the samples, light-curve methods,
nuisance parameters, likelihoods, confidence procedures, acceleration
criteria, systematic-error calculations, cosmological ontology, or statistical
independence of the two papers. Separate source-valued audit readouts retain
the original historical samples, fit cuts, method-dependent estimates, quoted
uncertainties, and open alternatives without promoting them to common outputs.
Statistical support for a selected model family is not represented as theory
truth.

Typed source-sensitive structural explanations retain the distinction between
Riess's two-method distance/likelihood/deceleration route and Perlmutter's
stretch/Fit-A-B-C/systematic-refit route. A converse model completes the
shared inference and ordinary explanation without realizing any selected
paper-local derivation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.UncertaintyAssessment
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSample uCalibration uObservation uCosmology uFit
  uSystematicAssessment uInterpretation uRegime uTheory uWorld uDerivation

/--
Proof-free selected data constrained by the repeated standard-candle route.
The constraint stores neither a fit result nor an acceleration conclusion.
-/
structure StandardCandleAccelerationInferenceConstraint
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  description : Description
  sample : Sample
  calibration : Calibration
  observation : Observation
  modelFamily : Cosmology
  referenceModel : Cosmology
  fit : Fit
  systematicAssessment : SystematicAssessment
  accelerationInterpretation : Interpretation
  regime : Regime

/--
The source-sensitive constraint adds one typed paper-local derivation and its
proposition-valued realization relation to the same selected physical data.
-/
structure StandardCandleAccelerationDerivationSourceConstraint
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  accelerationConstraint :
    StandardCandleAccelerationInferenceConstraint
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected empirical phenomenon: calibrated magnitude-redshift evidence is
fitted, interpreted as current acceleration, and remains robust only to the
identified assessment. Fields identify the physical objects but prove none of
those relations.
-/
structure StandardCandleAccelerationPhenomenon
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  description : Description
  sample : Sample
  calibration : Calibration
  observation : Observation
  modelFamily : Cosmology
  referenceModel : Cosmology
  fit : Fit
  systematicAssessment : SystematicAssessment
  accelerationInterpretation : Interpretation
  regime : Regime

/-- The selected analysis description and observational regime. -/
structure StandardCandleAccelerationExplanationScope
    (Description : Type uDescription) (Regime : Type uRegime) where
  description : Description
  regime : Regime

/--
The exact selected data and all eighteen relation families used by the shared
inference. No field stores a proof of setup, a completed fit, an
interpretation, robustness, or the final result.
-/
structure StandardCandleAccelerationInferenceModel
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  description : Description
  sample : Sample
  calibration : Calibration
  observation : Observation
  modelFamily : Cosmology
  referenceModel : Cosmology
  fit : Fit
  systematicAssessment : SystematicAssessment
  accelerationInterpretation : Interpretation
  regime : Regime
  descriptionValidAt : Description -> Regime -> Prop
  sampleSelectedAt : Sample -> Regime -> Prop
  standardCandleCalibrationAppliedAt :
    Calibration -> Sample -> Regime -> Prop
  magnitudeRedshiftDataConstructedAt :
    Observation -> Calibration -> Sample -> Regime -> Prop
  evidenceAccessibleAt : Observation -> Regime -> Prop
  evidenceObtainsAt : Observation -> Regime -> Prop
  modelFamilyValidAt : Cosmology -> Regime -> Prop
  referenceModelSelectedAt : Cosmology -> Cosmology -> Regime -> Prop
  referenceModelNonacceleratingAt :
    Cosmology -> Interpretation -> Regime -> Prop
  modelFamilyFitCalculatedAt :
    Fit -> Observation -> Cosmology -> Regime -> Prop
  evidenceSupportsModelFamilyAt :
    Observation -> Cosmology -> Regime -> Prop
  referenceModelDisfavoredAt : Fit -> Cosmology -> Regime -> Prop
  preferredFitRegionCalculatedAt : Fit -> Cosmology -> Regime -> Prop
  fitRegionSupportsAccelerationAt :
    Fit -> Cosmology -> Interpretation -> Regime -> Prop
  evidenceIndicatesAccelerationAt :
    Observation -> Interpretation -> Regime -> Prop
  identifiedSystematicsAssessedAt :
    SystematicAssessment -> Observation -> Fit -> Regime -> Prop
  resultRobustToAssessedSystematicsAt :
    SystematicAssessment -> Interpretation -> Regime -> Prop
  unquantifiedAlternativesRemainAt :
    SystematicAssessment -> Regime -> Prop

namespace StandardCandleAccelerationInferenceModel

variable
  {Description : Type uDescription}
  {Sample : Type uSample}
  {Calibration : Type uCalibration}
  {Observation : Type uObservation}
  {Cosmology : Type uCosmology}
  {Fit : Type uFit}
  {SystematicAssessment : Type uSystematicAssessment}
  {Interpretation : Type uInterpretation}
  {Regime : Type uRegime}

/-- The observed standard-candle data are physically present in the selected regime. -/
def DirectObservationalEvidenceSetupAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.sampleSelectedAt model.sample model.regime ∧
      model.standardCandleCalibrationAppliedAt
          model.calibration model.sample model.regime ∧
        model.magnitudeRedshiftDataConstructedAt
            model.observation model.calibration model.sample model.regime ∧
          model.evidenceAccessibleAt model.observation model.regime ∧
            model.evidenceObtainsAt model.observation model.regime

/-- The fitted family and the selected nonaccelerating comparison are both active. -/
def DirectCosmologicalModelSetupAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.modelFamilyValidAt model.modelFamily model.regime ∧
    model.referenceModelSelectedAt
        model.referenceModel model.modelFamily model.regime ∧
      model.referenceModelNonacceleratingAt
        model.referenceModel model.accelerationInterpretation model.regime

/-- The exact four outputs of the paper-local fit and comparison calculation. -/
def DirectCosmologicalFitOutputsAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.modelFamilyFitCalculatedAt
      model.fit model.observation model.modelFamily model.regime ∧
    model.evidenceSupportsModelFamilyAt
        model.observation model.modelFamily model.regime ∧
      model.referenceModelDisfavoredAt
          model.fit model.referenceModel model.regime ∧
        model.preferredFitRegionCalculatedAt
          model.fit model.modelFamily model.regime

/-- The fit-to-acceleration bridge and its observation-level interpretation. -/
def DirectAccelerationInterpretationOutputsAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.fitRegionSupportsAccelerationAt
      model.fit model.modelFamily model.accelerationInterpretation
        model.regime ∧
    model.evidenceIndicatesAccelerationAt
      model.observation model.accelerationInterpretation model.regime

/-- Assessed robustness remains explicitly weaker than exhaustive closure. -/
def DirectQualifiedRobustnessOutputsAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.identifiedSystematicsAssessedAt
      model.systematicAssessment model.observation model.fit model.regime ∧
    model.resultRobustToAssessedSystematicsAt
        model.systematicAssessment model.accelerationInterpretation
          model.regime ∧
      model.unquantifiedAlternativesRemainAt
        model.systematicAssessment model.regime

/--
The complete standard-candle acceleration inference as a direct proposition
on one model. Every selected datum and all eighteen physical relation families
occur in an actually realized premise or output; no exact-record certificate
is part of this proposition.
-/
def NonvacuousStandardCandleAccelerationInferenceAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.DirectObservationalEvidenceSetupAt ∧
    model.DirectCosmologicalModelSetupAt ∧
      model.DirectCosmologicalFitOutputsAt ∧
        model.DirectAccelerationInterpretationOutputsAt ∧
          model.DirectQualifiedRobustnessOutputsAt

/-- The proof-free constraint selected by this exact model. -/
def selectedStandardCandleAccelerationConstraint
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StandardCandleAccelerationInferenceConstraint
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime where
  description := model.description
  sample := model.sample
  calibration := model.calibration
  observation := model.observation
  modelFamily := model.modelFamily
  referenceModel := model.referenceModel
  fit := model.fit
  systematicAssessment := model.systematicAssessment
  accelerationInterpretation := model.accelerationInterpretation
  regime := model.regime

/-- The exact paper-local derivation selected for this inference. -/
def selectedStandardCandleAccelerationDerivationSourceConstraint
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StandardCandleAccelerationDerivationSourceConstraint
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime Derivation where
  accelerationConstraint := model.selectedStandardCandleAccelerationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free acceleration phenomenon selected by this model. -/
def selectedStandardCandleAccelerationPhenomenon
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StandardCandleAccelerationPhenomenon
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime where
  description := model.description
  sample := model.sample
  calibration := model.calibration
  observation := model.observation
  modelFamily := model.modelFamily
  referenceModel := model.referenceModel
  fit := model.fit
  systematicAssessment := model.systematicAssessment
  accelerationInterpretation := model.accelerationInterpretation
  regime := model.regime

/-- The exact description and regime in which the inference is made. -/
def selectedStandardCandleAccelerationExplanationScope
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StandardCandleAccelerationExplanationScope Description Regime where
  description := model.description
  regime := model.regime

end StandardCandleAccelerationInferenceModel

namespace StandardCandleCalibration
noncomputable section

/-- Numerical logarithm in the fixed source units: d in Mpc and H0 in
km/s/Mpc. This is not a logarithm of an unqualified dimensional quantity. -/
def decimalLog (value : Real) : Real := Real.log value / Real.log 10

def distanceModulus (distanceMpc : Real) : Real := 5 * decimalLog distanceMpc + 25

/-- No fitted conclusion is stored. The two source conventions are computed
from the same positive Hubble scale, absolute magnitude, and Mpc distance. -/
structure Calibration where
  hubbleScale : Real
  absoluteMagnitude : Real
  distanceMpc : Real

namespace Calibration

def Domain (calibration : Calibration) : Prop :=
  0 < calibration.hubbleScale /\ 0 < calibration.distanceMpc

def hubbleFreeDistance (calibration : Calibration) : Real :=
  calibration.hubbleScale * calibration.distanceMpc

def hubbleFreeIntercept (calibration : Calibration) : Real :=
  calibration.absoluteMagnitude - 5 * decimalLog calibration.hubbleScale + 25

def apparentMagnitude (calibration : Calibration) : Real :=
  calibration.absoluteMagnitude + distanceModulus calibration.distanceMpc

def hubbleFreePrediction (calibration : Calibration) : Real :=
  calibration.hubbleFreeIntercept + 5 * decimalLog calibration.hubbleFreeDistance

def rescale (calibration : Calibration) (scale : Real) : Calibration where
  hubbleScale := scale * calibration.hubbleScale
  absoluteMagnitude := calibration.absoluteMagnitude + 5 * decimalLog scale
  distanceMpc := calibration.distanceMpc / scale

theorem decimal_log_of_positive_product (first second : Real)
    (firstPositive : 0 < first) (secondPositive : 0 < second) :
    decimalLog (first * second) = decimalLog first + decimalLog second := by
  rw [decimalLog, Real.log_mul (ne_of_gt firstPositive) (ne_of_gt secondPositive)]
  exact add_div _ _ _

theorem decimal_log_of_positive_quotient (first second : Real)
    (firstPositive : 0 < first) (secondPositive : 0 < second) :
    decimalLog (first / second) = decimalLog first - decimalLog second := by
  rw [decimalLog, Real.log_div (ne_of_gt firstPositive) (ne_of_gt secondPositive)]
  exact sub_div _ _ _

theorem hubble_free_prediction_is_the_same_apparent_magnitude
    (calibration : Calibration) (domain : calibration.Domain) :
    calibration.hubbleFreePrediction = calibration.apparentMagnitude := by
  unfold hubbleFreePrediction hubbleFreeDistance hubbleFreeIntercept apparentMagnitude distanceModulus
  rw [decimal_log_of_positive_product _ _ domain.1 domain.2]
  ring

theorem positive_rescaling_preserves_the_physical_domain
    (calibration : Calibration) (domain : calibration.Domain)
    (scale : Real) (positive : 0 < scale) : (calibration.rescale scale).Domain :=
  ⟨mul_pos positive domain.1, div_pos domain.2 positive⟩

theorem positive_rescaling_preserves_hubble_free_distance
    (calibration : Calibration) (scale : Real) (positive : 0 < scale) :
    (calibration.rescale scale).hubbleFreeDistance = calibration.hubbleFreeDistance := by
  unfold hubbleFreeDistance rescale
  field_simp

theorem positive_rescaling_preserves_the_fitted_intercept
    (calibration : Calibration) (domain : calibration.Domain)
    (scale : Real) (positive : 0 < scale) :
    (calibration.rescale scale).hubbleFreeIntercept = calibration.hubbleFreeIntercept := by
  unfold hubbleFreeIntercept rescale
  rw [decimal_log_of_positive_product _ _ positive domain.1]
  ring

theorem positive_rescaling_preserves_every_apparent_magnitude
    (calibration : Calibration) (domain : calibration.Domain)
    (scale : Real) (positive : 0 < scale) :
    (calibration.rescale scale).apparentMagnitude = calibration.apparentMagnitude := by
  unfold apparentMagnitude distanceModulus rescale
  rw [decimal_log_of_positive_quotient _ _ domain.2 positive]
  ring

theorem distance_modulus_retains_the_calibration_shift
    (calibration : Calibration) (domain : calibration.Domain)
    (scale : Real) (positive : 0 < scale) :
    distanceModulus (calibration.rescale scale).distanceMpc =
      distanceModulus calibration.distanceMpc - 5 * decimalLog scale := by
  unfold distanceModulus rescale
  rw [decimal_log_of_positive_quotient _ _ domain.2 positive]
  ring

/-- Relative standard-candle predictions do not determine H0 unless the
absolute calibration is supplied independently. No posterior prior is identified. -/
def NonvacuousHubbleCalibrationDegeneracy (calibration : Calibration) : Prop :=
  calibration.Domain /\ exists alternative : Calibration,
    alternative.Domain /\
      alternative.hubbleFreeDistance = calibration.hubbleFreeDistance /\
      alternative.hubbleFreeIntercept = calibration.hubbleFreeIntercept /\
      alternative.apparentMagnitude = calibration.apparentMagnitude /\
      alternative.hubbleScale ≠ calibration.hubbleScale

theorem positive_calibration_has_an_indistinguishable_different_hubble_scale
    (calibration : Calibration) (domain : calibration.Domain) :
    calibration.NonvacuousHubbleCalibrationDegeneracy := by
  refine ⟨domain, calibration.rescale 2,
    calibration.positive_rescaling_preserves_the_physical_domain domain 2 (by norm_num),
    calibration.positive_rescaling_preserves_hubble_free_distance 2 (by norm_num),
    calibration.positive_rescaling_preserves_the_fitted_intercept domain 2 (by norm_num),
    calibration.positive_rescaling_preserves_every_apparent_magnitude domain 2 (by norm_num), ?_⟩
  change 2 * calibration.hubbleScale ≠ calibration.hubbleScale
  linarith [domain.1]

theorem fixed_absolute_calibration_and_same_predictions_identify_the_hubble_scale
    (first second : Calibration) (firstDomain : first.Domain) (secondDomain : second.Domain)
    (sameAbsolute : first.absoluteMagnitude = second.absoluteMagnitude)
    (sameHubbleFreeDistance : first.hubbleFreeDistance = second.hubbleFreeDistance)
    (sameApparent : first.apparentMagnitude = second.apparentMagnitude) :
    first.hubbleScale = second.hubbleScale := by
  have sameLog : Real.log first.distanceMpc = Real.log second.distanceMpc := by
    unfold apparentMagnitude distanceModulus decimalLog at sameApparent
    rw [sameAbsolute] at sameApparent
    have nonzero : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp at sameApparent
    nlinarith
  have sameDistance : first.distanceMpc = second.distanceMpc :=
    Real.log_injOn_pos firstDomain.2 secondDomain.2 sameLog
  unfold hubbleFreeDistance at sameHubbleFreeDistance
  rw [sameDistance] at sameHubbleFreeDistance
  exact mul_right_cancel₀ (ne_of_gt secondDomain.2) sameHubbleFreeDistance

/-- Reconstruct a physical normalization for any positive H0 without
turning an unmeasured absolute magnitude into a new required paper input. -/
def fromHubbleFree (hubbleScale intercept distance : Real) : Calibration where
  hubbleScale := hubbleScale
  absoluteMagnitude := intercept + 5 * decimalLog hubbleScale - 25
  distanceMpc := distance / hubbleScale

theorem positive_hubble_scale_realizes_the_same_hubble_free_data
    (hubbleScale intercept distance : Real)
    (positiveHubble : 0 < hubbleScale) (positiveDistance : 0 < distance) :
    (fromHubbleFree hubbleScale intercept distance).Domain /\
      (fromHubbleFree hubbleScale intercept distance).hubbleFreeDistance = distance /\
      (fromHubbleFree hubbleScale intercept distance).hubbleFreeIntercept = intercept := by
  refine ⟨⟨positiveHubble, div_pos positiveDistance positiveHubble⟩, ?_, ?_⟩
  · unfold fromHubbleFree hubbleFreeDistance
    field_simp
  · unfold fromHubbleFree hubbleFreeIntercept
    ring

theorem reconstruction_retains_the_fitted_apparent_magnitude
    (hubbleScale intercept distance : Real)
    (positiveHubble : 0 < hubbleScale) (positiveDistance : 0 < distance) :
    (fromHubbleFree hubbleScale intercept distance).apparentMagnitude =
      intercept + 5 * decimalLog distance := by
  have realized := positive_hubble_scale_realizes_the_same_hubble_free_data
    hubbleScale intercept distance positiveHubble positiveDistance
  rw [← hubble_free_prediction_is_the_same_apparent_magnitude _ realized.1]
  unfold hubbleFreePrediction
  rw [realized.2.1, realized.2.2]

theorem decimal_log_of_one_hundred : decimalLog 100 = 2 := by
  unfold decimalLog
  rw [show (100 : Real) = 10 ^ 2 by norm_num, Real.log_pow]
  have nonzero : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  norm_num

end Calibration
end
end StandardCandleCalibration

structure StandardCandleAccelerationInferenceTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    StandardCandleAccelerationInferenceModel
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime

structure StandardCandleAccelerationInferenceWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  world : World
  model :
    StandardCandleAccelerationInferenceModel
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime

inductive StandardCandleAccelerationInferenceClaim where
  | selectedStandardCandleSemantics
  | selectedStandardCandleSetup
  | validDescription
  | selectedSample
  | standardCandleCalibrationApplied
  | magnitudeRedshiftDataConstructed
  | evidenceAccessible
  | evidenceObtains
  | observationalEvidenceSetup
  | modelFamilyValid
  | referenceModelSelected
  | referenceModelNonaccelerating
  | cosmologicalModelSetup
  | fitSetup
  | cosmologicalFitCalculation
  | cosmologicalFitRouteApplicable
  | modelFamilyFitCalculated
  | evidenceSupportsModelFamily
  | referenceModelDisfavored
  | preferredFitRegionCalculated
  | establishedCosmologicalFit
  | accelerationInterpretationCalculation
  | accelerationInterpretationRouteApplicable
  | fitRegionSupportsAcceleration
  | evidenceIndicatesAcceleration
  | establishedAccelerationInterpretation
  | robustnessAssessmentCalculation
  | identifiedSystematicsAssessed
  | resultRobustToAssessedSystematics
  | unquantifiedAlternativesRemain
  | evidenceSupportsSelectedModel
  | routeApplicable
  | establishedStandardCandleAccelerationInference
deriving DecidableEq, Repr

structure StandardCandleAccelerationInferenceInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  theoryUsesStandardCandleModel :
    Theory ->
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime -> Prop
  standardCandleModelRepresentsWorld :
    StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      StandardCandleAccelerationInferenceModel
          Description Sample Calibration Observation Cosmology Fit
            SystematicAssessment Interpretation Regime ->
        StandardCandleAccelerationInferenceClaim -> Prop
  physicalClaim :
    World ->
      StandardCandleAccelerationInferenceModel
          Description Sample Calibration Observation Cosmology Fit
            SystematicAssessment Interpretation Regime ->
        StandardCandleAccelerationInferenceClaim -> Prop

/-- Shared proposition-valued vocabulary with one selected datum per role. -/
structure StandardCandleAccelerationInferenceContext
    (Description : Type uDescription)
    (Sample : Type uSample)
    (Calibration : Type uCalibration)
    (Observation : Type uObservation)
    (Cosmology : Type uCosmology)
    (Fit : Type uFit)
    (SystematicAssessment : Type uSystematicAssessment)
    (Interpretation : Type uInterpretation)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSample : Sample
  selectedCalibration : Calibration
  selectedObservation : Observation
  selectedModelFamily : Cosmology
  selectedReferenceModel : Cosmology
  selectedFit : Fit
  selectedSystematicAssessment : SystematicAssessment
  selectedAccelerationInterpretation : Interpretation
  selectedRegime : Regime
  descriptionValidAt : Description -> Regime -> Prop
  sampleSelectedAt : Sample -> Regime -> Prop
  standardCandleCalibrationAppliedAt :
    Calibration -> Sample -> Regime -> Prop
  magnitudeRedshiftDataConstructedAt :
    Observation -> Calibration -> Sample -> Regime -> Prop
  evidenceAccessibleAt : Observation -> Regime -> Prop
  evidenceObtainsAt : Observation -> Regime -> Prop
  modelFamilyValidAt : Cosmology -> Regime -> Prop
  referenceModelSelectedAt : Cosmology -> Cosmology -> Regime -> Prop
  referenceModelNonacceleratingAt :
    Cosmology -> Interpretation -> Regime -> Prop
  modelFamilyFitCalculatedAt :
    Fit -> Observation -> Cosmology -> Regime -> Prop
  evidenceSupportsModelFamilyAt :
    Observation -> Cosmology -> Regime -> Prop
  referenceModelDisfavoredAt : Fit -> Cosmology -> Regime -> Prop
  preferredFitRegionCalculatedAt : Fit -> Cosmology -> Regime -> Prop
  fitRegionSupportsAccelerationAt :
    Fit -> Cosmology -> Interpretation -> Regime -> Prop
  evidenceIndicatesAccelerationAt :
    Observation -> Interpretation -> Regime -> Prop
  identifiedSystematicsAssessedAt :
    SystematicAssessment -> Observation -> Fit -> Regime -> Prop
  resultRobustToAssessedSystematicsAt :
    SystematicAssessment -> Interpretation -> Regime -> Prop
  unquantifiedAlternativesRemainAt :
    SystematicAssessment -> Regime -> Prop

namespace StandardCandleAccelerationInferenceContext

variable
  {Description : Type uDescription}
  {Sample : Type uSample}
  {Calibration : Type uCalibration}
  {Observation : Type uObservation}
  {Cosmology : Type uCosmology}
  {Fit : Type uFit}
  {SystematicAssessment : Type uSystematicAssessment}
  {Interpretation : Type uInterpretation}
  {Regime : Type uRegime}
  (context :
    StandardCandleAccelerationInferenceContext
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime)

def modelAt :
    StandardCandleAccelerationInferenceModel
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime where
  description := context.selectedDescription
  sample := context.selectedSample
  calibration := context.selectedCalibration
  observation := context.selectedObservation
  modelFamily := context.selectedModelFamily
  referenceModel := context.selectedReferenceModel
  fit := context.selectedFit
  systematicAssessment := context.selectedSystematicAssessment
  accelerationInterpretation := context.selectedAccelerationInterpretation
  regime := context.selectedRegime
  descriptionValidAt := context.descriptionValidAt
  sampleSelectedAt := context.sampleSelectedAt
  standardCandleCalibrationAppliedAt :=
    context.standardCandleCalibrationAppliedAt
  magnitudeRedshiftDataConstructedAt :=
    context.magnitudeRedshiftDataConstructedAt
  evidenceAccessibleAt := context.evidenceAccessibleAt
  evidenceObtainsAt := context.evidenceObtainsAt
  modelFamilyValidAt := context.modelFamilyValidAt
  referenceModelSelectedAt := context.referenceModelSelectedAt
  referenceModelNonacceleratingAt :=
    context.referenceModelNonacceleratingAt
  modelFamilyFitCalculatedAt := context.modelFamilyFitCalculatedAt
  evidenceSupportsModelFamilyAt := context.evidenceSupportsModelFamilyAt
  referenceModelDisfavoredAt := context.referenceModelDisfavoredAt
  preferredFitRegionCalculatedAt := context.preferredFitRegionCalculatedAt
  fitRegionSupportsAccelerationAt := context.fitRegionSupportsAccelerationAt
  evidenceIndicatesAccelerationAt := context.evidenceIndicatesAccelerationAt
  identifiedSystematicsAssessedAt := context.identifiedSystematicsAssessedAt
  resultRobustToAssessedSystematicsAt :=
    context.resultRobustToAssessedSystematicsAt
  unquantifiedAlternativesRemainAt :=
    context.unquantifiedAlternativesRemainAt

def SelectedStandardCandleSemanticsAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model = context.modelAt

def toValidityContext : ValidityContext Description Regime where
  validAt := context.descriptionValidAt

/--
The selected observation is evidence for a model family only through the
explicit accessibility, occurrence, and support relations. Unused stronger
evidence notions are false rather than silently assumed.
-/
def toModelEvidenceContext :
    ModelEvidenceContext Cosmology Observation Regime where
  accessible := context.evidenceAccessibleAt
  obtains := context.evidenceObtainsAt
  supportsModel := context.evidenceSupportsModelFamilyAt

def ObservationalEvidenceSetupAt
    (_context :
      StandardCandleAccelerationInferenceContext
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.sampleSelectedAt model.sample model.regime ∧
      model.standardCandleCalibrationAppliedAt
          model.calibration model.sample model.regime ∧
        model.magnitudeRedshiftDataConstructedAt
            model.observation model.calibration model.sample model.regime ∧
          model.evidenceAccessibleAt model.observation model.regime ∧
            model.evidenceObtainsAt model.observation model.regime

def CosmologicalModelSetupAt
    (_context :
      StandardCandleAccelerationInferenceContext
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  model.modelFamilyValidAt model.modelFamily model.regime ∧
    model.referenceModelSelectedAt
        model.referenceModel model.modelFamily model.regime ∧
      model.referenceModelNonacceleratingAt
        model.referenceModel model.accelerationInterpretation model.regime

def FitSetupAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.ObservationalEvidenceSetupAt model ∧
    context.CosmologicalModelSetupAt model

/--
The exact pre-fit physical setup required for theory/model/world grounding.
It retains exact model selection, calibrated observational evidence, and the
selected cosmological comparison, but no fit, acceleration, or robustness
output.
-/
def SelectedStandardCandleSetupAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.SelectedStandardCandleSemanticsAt model ∧
    context.FitSetupAt model

/-- The fit and model comparison remain a paper-local calculation. -/
def CosmologicalFitCalculationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.FitSetupAt model ->
    model.modelFamilyFitCalculatedAt
        model.fit model.observation model.modelFamily model.regime ∧
      model.evidenceSupportsModelFamilyAt
          model.observation model.modelFamily model.regime ∧
        model.referenceModelDisfavoredAt
            model.fit model.referenceModel model.regime ∧
          model.preferredFitRegionCalculatedAt
            model.fit model.modelFamily model.regime

def CosmologicalFitRouteApplicableAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.FitSetupAt model ∧
    context.CosmologicalFitCalculationAt model

def EstablishedCosmologicalFitAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.FitSetupAt model ∧
    model.modelFamilyFitCalculatedAt
          model.fit model.observation model.modelFamily model.regime ∧
      model.evidenceSupportsModelFamilyAt
            model.observation model.modelFamily model.regime ∧
        model.referenceModelDisfavoredAt
              model.fit model.referenceModel model.regime ∧
          model.preferredFitRegionCalculatedAt
              model.fit model.modelFamily model.regime

/-- A selected fit requires a separate paper-local acceleration bridge. -/
def AccelerationInterpretationCalculationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.EstablishedCosmologicalFitAt model ->
    model.fitRegionSupportsAccelerationAt
        model.fit model.modelFamily model.accelerationInterpretation
          model.regime ∧
      model.evidenceIndicatesAccelerationAt
        model.observation model.accelerationInterpretation model.regime

def AccelerationInterpretationRouteApplicableAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.EstablishedCosmologicalFitAt model ∧
    context.AccelerationInterpretationCalculationAt model

def EstablishedAccelerationInterpretationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.EstablishedCosmologicalFitAt model ∧
    model.fitRegionSupportsAccelerationAt
        model.fit model.modelFamily model.accelerationInterpretation
          model.regime ∧
      model.evidenceIndicatesAccelerationAt
        model.observation model.accelerationInterpretation model.regime

/-- Robustness to assessed effects retains unquantified alternatives. -/
def RobustnessAssessmentCalculationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.EstablishedAccelerationInterpretationAt model ->
    model.identifiedSystematicsAssessedAt
        model.systematicAssessment model.observation model.fit model.regime ∧
      model.resultRobustToAssessedSystematicsAt
          model.systematicAssessment model.accelerationInterpretation
            model.regime ∧
        model.unquantifiedAlternativesRemainAt
          model.systematicAssessment model.regime

def TechnicalRouteApplicableAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.ObservationalEvidenceSetupAt model ∧
    context.CosmologicalModelSetupAt model ∧
      context.CosmologicalFitCalculationAt model ∧
        context.AccelerationInterpretationCalculationAt model ∧
          context.RobustnessAssessmentCalculationAt model

def StandardCandleAccelerationRouteApplicableAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.SelectedStandardCandleSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

def EstablishedStandardCandleAccelerationInferenceAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.SelectedStandardCandleSemanticsAt model ∧
    context.EstablishedAccelerationInterpretationAt model ∧
      model.identifiedSystematicsAssessedAt
                model.systematicAssessment model.observation model.fit
                  model.regime ∧
        model.resultRobustToAssessedSystematicsAt
                  model.systematicAssessment model.accelerationInterpretation
                    model.regime ∧
          model.unquantifiedAlternativesRemainAt
                  model.systematicAssessment model.regime

/-- The selected direct acceleration phenomenon at the exact shared model. -/
def StandardCandleAccelerationPhenomenonAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.SelectedStandardCandleSemanticsAt model ∧
    model.NonvacuousStandardCandleAccelerationInferenceAt

/--
The complete selected technical route structurally explains the qualified
acceleration inference. Constraint and phenomenon are distinct proof-free
types; neither stores the route or its output.
-/
def toStructuralExplanationContext
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StructuralExplanationContext
      (StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationInferenceConstraint
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationPhenomenon
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationExplanationScope Description Regime) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedStandardCandleAccelerationConstraint ∧
        scope = model.selectedStandardCandleAccelerationExplanationScope ∧
          context.StandardCandleAccelerationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedStandardCandleAccelerationPhenomenon ∧
        scope = model.selectedStandardCandleAccelerationExplanationScope ∧
          context.StandardCandleAccelerationPhenomenonAt candidate

/-- The complete route explains the selected qualified acceleration result. -/
def RouteStructuralStandardCandleAccelerationExplanationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedStandardCandleAccelerationPhenomenon
      model.selectedStandardCandleAccelerationExplanationScope

/-!
The source-sensitive projection retains one independently realized
paper-local calibration, fit, interpretation, and robustness derivation.
Equal fitted acceleration outputs therefore do not identify the route that
produced them.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationDerivationSourceConstraint
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime Derivation)
      (StandardCandleAccelerationPhenomenon
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationExplanationScope Description Regime) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedStandardCandleAccelerationDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = model.selectedStandardCandleAccelerationExplanationScope ∧
          derivationObtains sourceDerivation ∧
            context.StandardCandleAccelerationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedStandardCandleAccelerationPhenomenon ∧
        scope = model.selectedStandardCandleAccelerationExplanationScope ∧
          context.StandardCandleAccelerationPhenomenonAt candidate

/-- A source-sensitive explanation of the qualified acceleration inference. -/
def RouteSourceStructuralStandardCandleAccelerationExplanationAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedStandardCandleAccelerationPhenomenon
      model.selectedStandardCandleAccelerationExplanationScope

def ClaimHoldsAt
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    (claim : StandardCandleAccelerationInferenceClaim) : Prop :=
  match claim with
  | .selectedStandardCandleSemantics =>
      context.SelectedStandardCandleSemanticsAt model
  | .selectedStandardCandleSetup =>
      context.SelectedStandardCandleSetupAt model
  | .validDescription =>
      model.descriptionValidAt model.description model.regime
  | .selectedSample => model.sampleSelectedAt model.sample model.regime
  | .standardCandleCalibrationApplied =>
      model.standardCandleCalibrationAppliedAt
        model.calibration model.sample model.regime
  | .magnitudeRedshiftDataConstructed =>
      model.magnitudeRedshiftDataConstructedAt
        model.observation model.calibration model.sample model.regime
  | .evidenceAccessible =>
      model.evidenceAccessibleAt model.observation model.regime
  | .evidenceObtains =>
      model.evidenceObtainsAt model.observation model.regime
  | .observationalEvidenceSetup =>
      context.ObservationalEvidenceSetupAt model
  | .modelFamilyValid =>
      model.modelFamilyValidAt model.modelFamily model.regime
  | .referenceModelSelected =>
      model.referenceModelSelectedAt
        model.referenceModel model.modelFamily model.regime
  | .referenceModelNonaccelerating =>
      model.referenceModelNonacceleratingAt
        model.referenceModel model.accelerationInterpretation model.regime
  | .cosmologicalModelSetup => context.CosmologicalModelSetupAt model
  | .fitSetup => context.FitSetupAt model
  | .cosmologicalFitCalculation =>
      context.CosmologicalFitCalculationAt model
  | .cosmologicalFitRouteApplicable =>
      context.CosmologicalFitRouteApplicableAt model
  | .modelFamilyFitCalculated =>
      model.modelFamilyFitCalculatedAt
        model.fit model.observation model.modelFamily model.regime
  | .evidenceSupportsModelFamily =>
      model.evidenceSupportsModelFamilyAt
        model.observation model.modelFamily model.regime
  | .referenceModelDisfavored =>
      model.referenceModelDisfavoredAt
        model.fit model.referenceModel model.regime
  | .preferredFitRegionCalculated =>
      model.preferredFitRegionCalculatedAt
        model.fit model.modelFamily model.regime
  | .establishedCosmologicalFit =>
      context.EstablishedCosmologicalFitAt model
  | .accelerationInterpretationCalculation =>
      context.AccelerationInterpretationCalculationAt model
  | .accelerationInterpretationRouteApplicable =>
      context.AccelerationInterpretationRouteApplicableAt model
  | .fitRegionSupportsAcceleration =>
      model.fitRegionSupportsAccelerationAt
        model.fit model.modelFamily model.accelerationInterpretation
          model.regime
  | .evidenceIndicatesAcceleration =>
      model.evidenceIndicatesAccelerationAt
        model.observation model.accelerationInterpretation model.regime
  | .establishedAccelerationInterpretation =>
      context.EstablishedAccelerationInterpretationAt model
  | .robustnessAssessmentCalculation =>
      context.RobustnessAssessmentCalculationAt model
  | .identifiedSystematicsAssessed =>
      model.identifiedSystematicsAssessedAt
        model.systematicAssessment model.observation model.fit model.regime
  | .resultRobustToAssessedSystematics =>
      model.resultRobustToAssessedSystematicsAt
        model.systematicAssessment model.accelerationInterpretation
          model.regime
  | .unquantifiedAlternativesRemain =>
      model.unquantifiedAlternativesRemainAt
        model.systematicAssessment model.regime
  | .evidenceSupportsSelectedModel =>
      context.toModelEvidenceContext.SupportsModel
        model.observation model.modelFamily model.regime
  | .routeApplicable =>
      context.StandardCandleAccelerationRouteApplicableAt model
  | .establishedStandardCandleAccelerationInference =>
      context.EstablishedStandardCandleAccelerationInferenceAt model

def standardCandleTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StandardCandleAccelerationInferenceTheory
      Theory Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime :=
  ⟨theory, model⟩

def standardCandleWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    StandardCandleAccelerationInferenceWorld
      World Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) :
    TheoryModelContext
      (StandardCandleAccelerationInferenceWorld
        World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationInferenceTheory
        Theory Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      (StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
      StandardCandleAccelerationInferenceClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedStandardCandleSetupAt model ∧
        interpretation.theoryUsesStandardCandleModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedStandardCandleSetupAt model ∧
        interpretation.standardCandleModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedStandardCandleSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesStandardCandleModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.standardCandleModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    (theory : Theory) (world : World)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (standardCandleTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (standardCandleWorldAt world model) ()

def TheoryModelGroundedStandardCandleAccelerationInferenceAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    (theory : Theory) (world : World)
    (model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime) : Prop :=
  context.EstablishedStandardCandleAccelerationInferenceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (selectedSetup : context.SelectedStandardCandleSetupAt model)
    (theoryUse :
      interpretation.theoryUsesStandardCandleModel theory model)
    (worldRepresentation :
      interpretation.standardCandleModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (standardCandleTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (standardCandleWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_standard_candle_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime)
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedStandardCandleSetupAt model :=
  grounding.1.1.2.1

theorem inputs_make_standard_candle_acceleration_route_applicable
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (selected : context.SelectedStandardCandleSemanticsAt model)
    (observations : context.ObservationalEvidenceSetupAt model)
    (modelSetup : context.CosmologicalModelSetupAt model)
    (fitCalculation : context.CosmologicalFitCalculationAt model)
    (acceleration :
      context.AccelerationInterpretationCalculationAt model)
    (robustness : context.RobustnessAssessmentCalculationAt model) :
    context.StandardCandleAccelerationRouteApplicableAt model :=
  ⟨selected, observations, modelSetup, fitCalculation, acceleration,
    robustness⟩

/-- Execute the complete route directly into the nonvacuous physical output. -/
theorem applicable_route_exhibits_nonvacuous_standard_candle_acceleration_inference
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (route : context.StandardCandleAccelerationRouteApplicableAt model) :
    model.NonvacuousStandardCandleAccelerationInferenceAt := by
  obtain ⟨_selected, observations, modelSetup, fitCalculation,
    accelerationCalculation, robustnessCalculation⟩ := route
  have fitSetup : context.FitSetupAt model := ⟨observations, modelSetup⟩
  have fitOutputs := fitCalculation fitSetup
  have establishedFit : context.EstablishedCosmologicalFitAt model :=
    ⟨fitSetup, fitOutputs⟩
  have acceleration := accelerationCalculation establishedFit
  have establishedAcceleration :
      context.EstablishedAccelerationInterpretationAt model :=
    ⟨establishedFit, acceleration⟩
  have robustness := robustnessCalculation establishedAcceleration
  exact
    ⟨observations, modelSetup,
      ⟨fitOutputs.1, fitOutputs.2.1, fitOutputs.2.2.1,
        fitOutputs.2.2.2⟩,
      ⟨acceleration.1, acceleration.2⟩,
      ⟨robustness.1, robustness.2.1, robustness.2.2⟩⟩

theorem applicable_route_establishes_standard_candle_acceleration_inference
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (route : context.StandardCandleAccelerationRouteApplicableAt model) :
    context.EstablishedStandardCandleAccelerationInferenceAt model := by
  obtain ⟨selected, observations, modelSetup, fitCalculation,
    accelerationCalculation, robustnessCalculation⟩ := route
  have fitSetup : context.FitSetupAt model := ⟨observations, modelSetup⟩
  have fitOutputs := fitCalculation fitSetup
  have establishedFit : context.EstablishedCosmologicalFitAt model :=
    ⟨fitSetup, fitOutputs⟩
  have acceleration := accelerationCalculation establishedFit
  have establishedAcceleration :
      context.EstablishedAccelerationInterpretationAt model :=
    ⟨establishedFit, acceleration⟩
  have robustness := robustnessCalculation establishedAcceleration
  exact ⟨selected, establishedAcceleration, robustness⟩

/-- The complete route directly realizes the ordinary structural explanation. -/
theorem applicable_route_realizes_structural_standard_candle_acceleration_explanation
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (applicable :
      context.StandardCandleAccelerationRouteApplicableAt model) :
    context.RouteStructuralStandardCandleAccelerationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedStandardCandleAccelerationConstraint
      model.selectedStandardCandleAccelerationPhenomenon
        model.selectedStandardCandleAccelerationExplanationScope
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _constraint, _scope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.1,
        context
          |>.applicable_route_exhibits_nonvacuous_standard_candle_acceleration_inference
            candidateRoute⟩

/--
A realized paper-local derivation and complete route establish the
source-sensitive explanation without consuming an established terminal
inference or an ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_standard_candle_acceleration_explanation
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.StandardCandleAccelerationRouteApplicableAt model) :
    context.RouteSourceStructuralStandardCandleAccelerationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedStandardCandleAccelerationDerivationSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedStandardCandleAccelerationPhenomenon
        model.selectedStandardCandleAccelerationExplanationScope
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _constraint, _scope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.1,
        context
          |>.applicable_route_exhibits_nonvacuous_standard_candle_acceleration_inference
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_standard_candle_acceleration_explanation_exposes_derivation
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralStandardCandleAccelerationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary standard-
candle acceleration explanation.
-/
theorem
    source_structural_standard_candle_acceleration_explanation_entails_ordinary_explanation
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralStandardCandleAccelerationExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralStandardCandleAccelerationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_standard_candle_acceleration_explanation
        satisfied.2.2.2.2

/-- Strip only the exact-selection certificate from an established result. -/
theorem established_inference_exhibits_nonvacuous_standard_candle_acceleration_inference
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    model.NonvacuousStandardCandleAccelerationInferenceAt := by
  have establishedFit := established.2.1.1
  exact
    ⟨establishedFit.1.1,
      establishedFit.1.2,
      ⟨establishedFit.2.1, establishedFit.2.2.1,
        establishedFit.2.2.2.1, establishedFit.2.2.2.2⟩,
      ⟨established.2.1.2.1, established.2.1.2.2⟩,
      ⟨established.2.2.1, established.2.2.2.1,
        established.2.2.2.2⟩⟩

theorem established_inference_exposes_selected_semantics
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    context.SelectedStandardCandleSemanticsAt model :=
  established.1

theorem established_inference_exposes_complete_route
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    context.StandardCandleAccelerationRouteApplicableAt model := by
  have acceleration := established.2.1
  have fit := acceleration.1
  have observations := fit.1.1
  have modelSetup := fit.1.2
  have fitCalculation : context.CosmologicalFitCalculationAt model := by
    intro _
    exact fit.2
  have accelerationCalculation :
      context.AccelerationInterpretationCalculationAt model := by
    intro _
    exact acceleration.2
  have robustnessCalculation :
      context.RobustnessAssessmentCalculationAt model := by
    intro _
    exact established.2.2
  exact
    ⟨established.1, observations, modelSetup, fitCalculation,
      accelerationCalculation, robustnessCalculation⟩

theorem established_inference_exposes_fit_and_acceleration_interpretation
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    context.EstablishedCosmologicalFitAt model ∧
      model.fitRegionSupportsAccelerationAt
          model.fit model.modelFamily model.accelerationInterpretation
            model.regime ∧
        model.evidenceIndicatesAccelerationAt
          model.observation model.accelerationInterpretation model.regime :=
  ⟨established.2.1.1, established.2.1.2.1,
    established.2.1.2.2⟩

theorem established_inference_exposes_qualified_robustness
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    model.identifiedSystematicsAssessedAt
        model.systematicAssessment model.observation model.fit model.regime ∧
      model.resultRobustToAssessedSystematicsAt
          model.systematicAssessment model.accelerationInterpretation
            model.regime ∧
        model.unquantifiedAlternativesRemainAt
          model.systematicAssessment model.regime :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2⟩

theorem established_inference_realizes_evidence_support
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    context.toModelEvidenceContext.SupportsModel
      model.observation model.modelFamily model.regime := by
  have accessible := established.2.1.1.1.1.2.2.2.2.1
  have obtains := established.2.1.1.1.1.2.2.2.2.2
  have support := established.2.1.1.2.2.1
  have selected := established.1
  rw [selected] at accessible obtains support ⊢
  exact
    ⟨by simpa [toModelEvidenceContext, modelAt] using accessible,
      by simpa [toModelEvidenceContext, modelAt] using obtains,
      by simpa [toModelEvidenceContext, modelAt] using support⟩

theorem established_inference_realizes_regime_validity
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    context.toValidityContext.validAt model.description model.regime := by
  have valid := established.2.1.1.1.1.1
  have selected := established.1
  rw [selected] at valid ⊢
  simpa [toValidityContext, modelAt] using valid

theorem established_inference_realizes_every_shared_claim
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  have route := context.established_inference_exposes_complete_route established
  have observations := route.2.1
  have modelSetup := route.2.2.1
  have acceleration := established.2.1
  have fit := acceleration.1
  have fitRoute : context.CosmologicalFitRouteApplicableAt model :=
    ⟨fit.1, route.2.2.2.1⟩
  have accelerationRoute :
      context.AccelerationInterpretationRouteApplicableAt model :=
    ⟨fit, route.2.2.2.2.1⟩
  intro claim
  cases claim with
  | selectedStandardCandleSemantics => exact established.1
  | selectedStandardCandleSetup =>
      exact ⟨established.1, observations, modelSetup⟩
  | validDescription => exact observations.1
  | selectedSample => exact observations.2.1
  | standardCandleCalibrationApplied => exact observations.2.2.1
  | magnitudeRedshiftDataConstructed => exact observations.2.2.2.1
  | evidenceAccessible => exact observations.2.2.2.2.1
  | evidenceObtains => exact observations.2.2.2.2.2
  | observationalEvidenceSetup => exact observations
  | modelFamilyValid => exact modelSetup.1
  | referenceModelSelected => exact modelSetup.2.1
  | referenceModelNonaccelerating => exact modelSetup.2.2
  | cosmologicalModelSetup => exact modelSetup
  | fitSetup => exact fit.1
  | cosmologicalFitCalculation => exact route.2.2.2.1
  | cosmologicalFitRouteApplicable => exact fitRoute
  | modelFamilyFitCalculated => exact fit.2.1
  | evidenceSupportsModelFamily => exact fit.2.2.1
  | referenceModelDisfavored => exact fit.2.2.2.1
  | preferredFitRegionCalculated => exact fit.2.2.2.2
  | establishedCosmologicalFit => exact fit
  | accelerationInterpretationCalculation => exact route.2.2.2.2.1
  | accelerationInterpretationRouteApplicable => exact accelerationRoute
  | fitRegionSupportsAcceleration => exact acceleration.2.1
  | evidenceIndicatesAcceleration => exact acceleration.2.2
  | establishedAccelerationInterpretation => exact acceleration
  | robustnessAssessmentCalculation => exact route.2.2.2.2.2
  | identifiedSystematicsAssessed => exact established.2.2.1
  | resultRobustToAssessedSystematics =>
      exact established.2.2.2.1
  | unquantifiedAlternativesRemain => exact established.2.2.2.2
  | evidenceSupportsSelectedModel =>
      exact context.established_inference_realizes_evidence_support established
  | routeApplicable => exact route
  | establishedStandardCandleAccelerationInference => exact established

theorem established_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedStandardCandleAccelerationInferenceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_inference_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (grounded :
      context.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        interpretation theory world model) :
    context.StandardCandleAccelerationRouteApplicableAt model :=
  context.established_inference_exposes_complete_route grounded.1

theorem grounded_inference_exposes_selected_standard_candle_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (grounded :
      context.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        interpretation theory world model) :
    context.SelectedStandardCandleSetupAt model :=
  context.theory_model_grounding_exposes_selected_standard_candle_setup
    interpretation grounded.2

theorem grounded_inference_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (grounded :
      context.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_inference_transfers_every_shared_claim
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      StandardCandleAccelerationInferenceInterpretation
        Theory World Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    {theory : Theory} {world : World}
    {model :
      StandardCandleAccelerationInferenceModel
        Description Sample Calibration Observation Cosmology Fit
          SystematicAssessment Interpretation Regime}
    (grounded :
      context.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (standardCandleTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (standardCandleWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_inference_exposes_selected_semantics grounded.1,
      context.established_inference_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (standardCandleTheoryAt theory model) claim () modelConclusion
          grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (standardCandleWorldAt world model) claim () modelConclusion
          grounded.2.2⟩

end StandardCandleAccelerationInferenceContext

inductive StandardCandleUncertaintySource where
  | identifiedSystematics
  | unquantifiedAlternatives
deriving DecidableEq, Repr

namespace StandardCandleAccelerationInferenceModel

variable
  {Description : Type uDescription}
  {Sample : Type uSample}
  {Calibration : Type uCalibration}
  {Observation : Type uObservation}
  {Cosmology : Type uCosmology}
  {Fit : Type uFit}
  {SystematicAssessment : Type uSystematicAssessment}
  {Interpretation : Type uInterpretation}
  {Regime : Type uRegime}

/--
The shared standard-candle route distinguishes its assessed systematic bundle
from the explicitly retained unquantified-alternatives category. It carries
no shared confidence or coverage semantics.
-/
def toUncertaintyAssessmentContext
    (model : StandardCandleAccelerationInferenceModel
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime) :
    UncertaintyAssessmentContext
      Interpretation SystematicAssessment SystematicAssessment
        StandardCandleUncertaintySource Regime where
  resultEstablishedAt := fun interpretation regime =>
    interpretation = model.accelerationInterpretation /\
      regime = model.regime /\
        model.evidenceIndicatesAccelerationAt
          model.observation interpretation regime
  uncertaintyAssignedAt := fun uncertainty interpretation regime =>
    uncertainty = model.systematicAssessment /\
      interpretation = model.accelerationInterpretation /\
        regime = model.regime /\
          model.identifiedSystematicsAssessedAt
            uncertainty model.observation model.fit regime
  sourceRelevantAt := fun _source assessment interpretation regime =>
    assessment = model.systematicAssessment /\
      interpretation = model.accelerationInterpretation /\
        regime = model.regime
  sourceAssessedAt :=
    fun source assessment uncertainty interpretation regime =>
      match source with
      | .identifiedSystematics =>
          assessment = model.systematicAssessment /\
            uncertainty = model.systematicAssessment /\
              interpretation = model.accelerationInterpretation /\
                regime = model.regime /\
                  model.identifiedSystematicsAssessedAt
                    assessment model.observation model.fit regime
      | .unquantifiedAlternatives => False
  resultStableUnderAssessmentAt :=
    fun assessment uncertainty interpretation regime =>
      assessment = model.systematicAssessment /\
        uncertainty = model.systematicAssessment /\
          interpretation = model.accelerationInterpretation /\
            regime = model.regime /\
              model.resultRobustToAssessedSystematicsAt
                assessment interpretation regime
  sourceUnquantifiedAt := fun source assessment interpretation regime =>
    match source with
    | .identifiedSystematics => False
    | .unquantifiedAlternatives =>
        assessment = model.systematicAssessment /\
          interpretation = model.accelerationInterpretation /\
            regime = model.regime /\
              model.unquantifiedAlternativesRemainAt assessment regime
  statisticalCoverageLicensedAt := fun _ _ _ => False

def selectedStandardCandleUncertaintySource
    (source : StandardCandleUncertaintySource) : Prop :=
  source = .identifiedSystematics

theorem established_inference_realizes_open_scoped_uncertainty_assessment
    (model : StandardCandleAccelerationInferenceModel
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime)
    (context : StandardCandleAccelerationInferenceContext
      Description Sample Calibration Observation Cosmology Fit
        SystematicAssessment Interpretation Regime)
    (established :
      context.EstablishedStandardCandleAccelerationInferenceAt model) :
    model.toUncertaintyAssessmentContext.OpenScopedUncertaintyAssessmentAt
      selectedStandardCandleUncertaintySource model.systematicAssessment
        model.systematicAssessment model.accelerationInterpretation
          model.regime := by
  have interpreted :=
    context.established_inference_exposes_fit_and_acceleration_interpretation
      established
  have qualified :=
    context.established_inference_exposes_qualified_robustness established
  have selectedSources :
      model.toUncertaintyAssessmentContext.SelectedSourcesAssessedAt
        selectedStandardCandleUncertaintySource model.systematicAssessment
          model.systematicAssessment model.accelerationInterpretation
            model.regime := by
    constructor
    · constructor
      · exact ⟨.identifiedSystematics, rfl⟩
      · intro source selected
        subst source
        exact ⟨rfl, rfl, rfl⟩
    · intro source selected
      subst source
      exact ⟨rfl, rfl, rfl, rfl, qualified.1⟩
  have scopedAssessment :
      model.toUncertaintyAssessmentContext.ScopedUncertaintyAssessmentAt
        selectedStandardCandleUncertaintySource model.systematicAssessment
          model.systematicAssessment model.accelerationInterpretation
            model.regime :=
    ⟨⟨rfl, rfl, interpreted.2.2⟩,
      ⟨rfl, rfl, rfl, qualified.1⟩,
      selectedSources,
      ⟨rfl, rfl, rfl, rfl, qualified.2.1⟩⟩
  exact
    ⟨scopedAssessment,
      ⟨.unquantifiedAlternatives,
        ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, qualified.2.2⟩⟩⟩

end StandardCandleAccelerationInferenceModel

/-!
Actual two-component cosmological posteriors shared by the Riess and
Perlmutter analyses. Normalization, physical parameter support, nuisance
integration, and the strict acceleration region remain explicit. A Gaussian
relative likelihood is available for the independent-error calculation; it
does not identify the two papers likelihood or calibration models. The
constructed controls are not historical fitted distributions.
-/

namespace StandardCandlePosterior

open MeasureTheory Set

noncomputable section

abbrev Parameters := Real × Real

def deceleration (parameters : Parameters) : Real := parameters.1 / 2 - parameters.2

def accelerating : Set Parameters := {parameters | deceleration parameters < 0}
def nondecelerating : Set Parameters := {parameters | deceleration parameters ≤ 0}
def coasting : Set Parameters := {parameters | deceleration parameters = 0}
def positiveLambda : Set Parameters := {parameters | 0 < parameters.2}

def NonnegativeMatterPriorAt (posterior : Measure Parameters) : Prop :=
  ∀ᵐ parameters ∂posterior, 0 ≤ parameters.1

def NormalizedPosteriorAt (posterior : Measure Parameters) : Prop :=
  posterior Set.univ = 1 ∧ NonnegativeMatterPriorAt posterior

def NonvacuousAccelerationPosteriorAt
    (posterior : Measure Parameters) (confidence : ENNReal) : Prop :=
  NormalizedPosteriorAt posterior ∧ (1 / 2 : ENNReal) < confidence ∧
    confidence ≤ posterior accelerating

theorem actual_acceleration_evidence_requires_a_probability_above_one_half
    (posterior : Measure Parameters) (confidence : ENNReal)
    (evidence : NonvacuousAccelerationPosteriorAt posterior confidence) :
    (1 / 2 : ENNReal) < posterior accelerating ∧ confidence ≤ 1 := by
  refine ⟨evidence.2.1.trans_le evidence.2.2, ?_⟩
  exact (evidence.2.2.trans (measure_mono (subset_univ _))).trans_eq evidence.1.1

theorem the_two_component_deceleration_is_continuous : Continuous deceleration := by
  exact (continuous_fst.div_const 2).sub continuous_snd

theorem the_acceleration_region_is_measurable : MeasurableSet accelerating := by
  exact measurableSet_lt the_two_component_deceleration_is_continuous.measurable measurable_const

theorem the_positive_lambda_region_is_measurable : MeasurableSet positiveLambda := by
  exact measurableSet_lt measurable_const measurable_snd

theorem the_coasting_region_is_measurable : MeasurableSet coasting := by
  exact measurableSet_eq_fun the_two_component_deceleration_is_continuous.measurable measurable_const

theorem actual_acceleration_requires_lambda_above_half_the_matter_density (parameters : Parameters) :
    parameters ∈ accelerating ↔ parameters.1 / 2 < parameters.2 := by
  change parameters.1 / 2 - parameters.2 < 0 ↔ parameters.1 / 2 < parameters.2
  exact sub_neg

theorem nonnegative_matter_acceleration_requires_positive_lambda
    (parameters : Parameters) (matter : 0 ≤ parameters.1) (acceleration : parameters ∈ accelerating) :
    parameters ∈ positiveLambda := by
  change 0 < parameters.2
  have bound := (actual_acceleration_requires_lambda_above_half_the_matter_density parameters).mp acceleration
  linarith

theorem a_flat_two_component_model_accelerates_only_above_one_third_lambda
    (parameters : Parameters) (flat : parameters.1 + parameters.2 = 1) :
    parameters ∈ accelerating ↔ (1 / 3 : Real) < parameters.2 := by
  rw [actual_acceleration_requires_lambda_above_half_the_matter_density]
  constructor <;> intro bound <;> linarith

theorem the_same_physical_posterior_gives_no_more_acceleration_mass_than_positive_lambda_mass
    (posterior : Measure Parameters) (prior : NonnegativeMatterPriorAt posterior) :
    posterior accelerating ≤ posterior positiveLambda := by
  apply measure_mono_ae
  filter_upwards [prior] with parameters matter
  exact nonnegative_matter_acceleration_requires_positive_lambda parameters matter

theorem the_deceleration_pushforward_retains_the_actual_acceleration_event
    (posterior : Measure Parameters) :
    posterior.map deceleration (Iio 0) = posterior accelerating := by
  exact Measure.map_apply the_two_component_deceleration_is_continuous.measurable measurableSet_Iio

theorem the_weak_acceleration_region_is_the_disjoint_union_with_coasting :
    nondecelerating = accelerating ∪ coasting ∧ Disjoint accelerating coasting := by
  constructor
  · ext parameters
    change deceleration parameters ≤ 0 ↔ deceleration parameters < 0 ∨ deceleration parameters = 0
    exact le_iff_lt_or_eq
  · intro region insideAcceleration insideCoasting parameters member
    have acceleration := insideAcceleration member
    have coast := insideCoasting member
    change deceleration parameters < 0 at acceleration
    change deceleration parameters = 0 at coast
    linarith

theorem weak_acceleration_probability_retains_the_coasting_mass
    (posterior : Measure Parameters) :
    posterior nondecelerating = posterior accelerating + posterior coasting := by
  rw [the_weak_acceleration_region_is_the_disjoint_union_with_coasting.1]
  exact measure_union the_weak_acceleration_region_is_the_disjoint_union_with_coasting.2
    the_coasting_region_is_measurable

theorem the_coasting_line_has_zero_two_dimensional_volume :
    (volume : Measure Parameters) coasting = 0 := by
  change (volume.prod volume) coasting = 0
  rw [Measure.prod_apply the_coasting_region_is_measurable]
  have slice (matter : Real) : Prod.mk matter ⁻¹' coasting = {matter / 2} := by
    ext vacuum
    change matter / 2 - vacuum = 0 ↔ vacuum = matter / 2
    constructor <;> intro equal <;> linarith
  simp only [slice, measure_singleton, lintegral_const, zero_mul]

theorem a_density_posterior_does_not_distinguish_the_strict_and_weak_boundary
    (posterior : Measure Parameters) (density : posterior ≪ volume) :
    posterior nondecelerating = posterior accelerating := by
  rw [weak_acceleration_probability_retains_the_coasting_mass,
    density the_coasting_line_has_zero_two_dimensional_volume, add_zero]

def flatEmbedding (vacuum : Real) : Parameters := (1 - vacuum, vacuum)

theorem the_flat_parameter_embedding_is_continuous : Continuous flatEmbedding := by
  exact (continuous_const.sub continuous_id).prodMk continuous_id

theorem the_flat_prior_uses_the_actual_one_third_acceleration_threshold
    (vacuumPosterior : Measure Real) :
    vacuumPosterior.map flatEmbedding accelerating = vacuumPosterior (Ioi (1 / 3)) := by
  rw [Measure.map_apply the_flat_parameter_embedding_is_continuous.measurable
    the_acceleration_region_is_measurable]
  congr 1
  ext vacuum
  change (flatEmbedding vacuum ∈ accelerating) ↔ 1 / 3 < vacuum
  exact a_flat_two_component_model_accelerates_only_above_one_third_lambda
    (flatEmbedding vacuum) (by simp [flatEmbedding])

theorem a_flat_prior_places_coasting_mass_exactly_at_one_third
    (vacuumPosterior : Measure Real) :
    vacuumPosterior.map flatEmbedding coasting = vacuumPosterior {1 / 3} := by
  rw [Measure.map_apply the_flat_parameter_embedding_is_continuous.measurable
    the_coasting_region_is_measurable]
  congr 1
  ext vacuum
  change (1 - vacuum) / 2 - vacuum = 0 ↔ vacuum = 1 / 3
  constructor <;> intro equal <;> linarith

theorem an_atomless_flat_prior_also_identifies_the_strict_and_weak_probabilities
    (vacuumPosterior : Measure Real) [NoAtoms vacuumPosterior] :
    vacuumPosterior.map flatEmbedding nondecelerating =
      vacuumPosterior.map flatEmbedding accelerating := by
  rw [weak_acceleration_probability_retains_the_coasting_mass,
    a_flat_prior_places_coasting_mass_exactly_at_one_third, measure_singleton, add_zero]

/-!
Riess v1 equations (5)-(10) normalize the relative exp(-chi^2/2) likelihood
over the selected parameter domain. Perlmutter v1's Bayesian fit also
retains its chosen prior and marginalizes nuisance coordinates. The
normalizer is an actual integral here. Its finiteness is not inferred from
Gaussian pointwise errors, and this diagnostic does not claim that either
historical fitted posterior has a divergent normalization.
-/

structure LikelihoodModel (Parameter : Type*) [MeasurableSpace Parameter] where
  prior : Measure Parameter
  chiSquare : Parameter → Real

namespace LikelihoodModel

variable {Parameter : Type*} [MeasurableSpace Parameter]

def relativeLikelihood (model : LikelihoodModel Parameter) (parameters : Parameter) : ENNReal :=
  ENNReal.ofReal (Real.exp (-model.chiSquare parameters / 2))

def evidence (model : LikelihoodModel Parameter) : ENNReal :=
  ∫⁻ parameters, model.relativeLikelihood parameters ∂model.prior

def posterior (model : LikelihoodModel Parameter) : Measure Parameter :=
  model.evidence⁻¹ • model.prior.withDensity model.relativeLikelihood

def ProperNormalizationAt (model : LikelihoodModel Parameter) : Prop :=
  model.evidence ≠ 0 ∧ model.evidence ≠ ⊤

theorem every_gaussian_relative_likelihood_is_positive_and_finite
    (model : LikelihoodModel Parameter) (parameters : Parameter) :
    0 < model.relativeLikelihood parameters ∧ model.relativeLikelihood parameters < ⊤ := by
  constructor
  · exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · exact ENNReal.ofReal_lt_top

theorem the_selected_posterior_event_is_the_normalized_likelihood_integral
    (model : LikelihoodModel Parameter) (event : Set Parameter) (measurable : MeasurableSet event) :
    model.posterior event =
      (∫⁻ parameters in event, model.relativeLikelihood parameters ∂model.prior) / model.evidence := by
  rw [posterior, Measure.smul_apply, withDensity_apply _ measurable]
  change model.evidence⁻¹ *
    (∫⁻ parameters in event, model.relativeLikelihood parameters ∂model.prior) =
      (∫⁻ parameters in event, model.relativeLikelihood parameters ∂model.prior) / model.evidence
  rw [ENNReal.div_eq_inv_mul]

theorem the_posterior_has_total_mass_one_only_after_resolving_normalization
    (model : LikelihoodModel Parameter) (proper : model.ProperNormalizationAt) :
    model.posterior Set.univ = 1 := by
  rw [model.the_selected_posterior_event_is_the_normalized_likelihood_integral _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.div_self proper.1 proper.2

theorem the_posterior_normalizes_exactly_when_the_evidence_is_nonzero_and_finite
    (model : LikelihoodModel Parameter) :
    model.posterior Set.univ = 1 ↔ model.ProperNormalizationAt := by
  constructor
  · intro normalized
    rw [model.the_selected_posterior_event_is_the_normalized_likelihood_integral _ MeasurableSet.univ,
      Measure.restrict_univ] at normalized
    change model.evidence / model.evidence = 1 at normalized
    constructor
    · intro zero
      simp [zero] at normalized
    · intro infinite
      simp [infinite] at normalized
  · exact model.the_posterior_has_total_mass_one_only_after_resolving_normalization

theorem posterior_reweighting_preserves_prior_null_sets (model : LikelihoodModel Parameter) :
    model.posterior ≪ model.prior :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem the_nonnegative_matter_prior_is_retained_after_likelihood_reweighting
    (model : LikelihoodModel Parameters) (prior : NonnegativeMatterPriorAt model.prior) :
    NonnegativeMatterPriorAt model.posterior := by
  unfold NonnegativeMatterPriorAt at prior ⊢
  exact ae_iff.mpr (model.posterior_reweighting_preserves_prior_null_sets (ae_iff.mp prior))

theorem proper_likelihood_and_prior_produce_the_actual_physical_posterior
    (model : LikelihoodModel Parameters) (proper : model.ProperNormalizationAt)
    (prior : NonnegativeMatterPriorAt model.prior) : NormalizedPosteriorAt model.posterior :=
  ⟨model.the_posterior_has_total_mass_one_only_after_resolving_normalization proper,
    model.the_nonnegative_matter_prior_is_retained_after_likelihood_reweighting prior⟩

theorem the_likelihood_derived_posterior_retains_the_distinct_acceleration_event
    (model : LikelihoodModel Parameters) (proper : model.ProperNormalizationAt)
    (prior : NonnegativeMatterPriorAt model.prior) :
    NormalizedPosteriorAt model.posterior ∧
      model.posterior accelerating ≤ model.posterior positiveLambda ∧
      model.posterior.map deceleration (Iio 0) = model.posterior accelerating := by
  have physical := model.proper_likelihood_and_prior_produce_the_actual_physical_posterior proper prior
  exact ⟨physical,
    the_same_physical_posterior_gives_no_more_acceleration_mass_than_positive_lambda_mass _ physical.2,
    the_deceleration_pushforward_retains_the_actual_acceleration_event _⟩

end LikelihoodModel

/-!
Riess integrates over H0; Perlmutter integrates over the two coordinates
(cal M_B, alpha). Their common operation is a marginal measure. The density
theorem below retains the actual nuisance integral. The four-atom diagnostic
contrasts maximizing joint posterior masses with summing them; it is not
either historical fitted PDF or a reconstruction of a profile-likelihood fit.
-/

namespace NuisanceMarginalization

variable {Nuisance : Type} [MeasurableSpace Nuisance]

def marginal (joint : Measure (Parameters × Nuisance)) : Measure Parameters :=
  joint.map Prod.fst

/-- The probability law must actually be pushed forward. Replacing the
prior in new coordinates is not this operation. Invertibility is unnecessary
for preservation of the retained cosmological coordinates alone. -/
theorem nuisance_only_pushforward_preserves_cosmological_marginal
    {OtherNuisance : Type} [MeasurableSpace OtherNuisance]
    (joint : Measure (Parameters × Nuisance))
    (coordinateMap : Parameters × Nuisance -> Parameters × OtherNuisance)
    (measurable : Measurable coordinateMap)
    (preservesParameters : forall point, (coordinateMap point).1 = point.1) :
    marginal (joint.map coordinateMap) = marginal joint := by
  unfold marginal
  rw [Measure.map_map measurable_fst measurable]
  congr 1
  funext point
  exact preservesParameters point

theorem marginalization_retains_the_same_parameter_event
    (joint : Measure (Parameters × Nuisance)) (event : Set Parameters)
    (measurable : MeasurableSet event) :
    marginal joint event = joint (event ×ˢ Set.univ) := by
  rw [marginal, Measure.map_apply measurable_fst measurable]
  congr 1
  ext pair
  simp

theorem marginalization_retains_total_mass (joint : Measure (Parameters × Nuisance)) :
    marginal joint Set.univ = joint Set.univ := by
  rw [marginalization_retains_the_same_parameter_event joint _ MeasurableSet.univ]
  simp

theorem marginalization_retains_nonnegative_matter
    (joint : Measure (Parameters × Nuisance))
    (matter : ∀ᵐ pair ∂joint, 0 ≤ pair.1.1) :
    NonnegativeMatterPriorAt (marginal joint) := by
  unfold NonnegativeMatterPriorAt marginal
  exact (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_le measurable_const measurable_fst)).mpr matter

theorem a_normalized_joint_posterior_gives_the_actual_physical_marginal
    (joint : Measure (Parameters × Nuisance))
    (normalized : joint Set.univ = 1)
    (matter : ∀ᵐ pair ∂joint, 0 ≤ pair.1.1) :
    NormalizedPosteriorAt (marginal joint) :=
  ⟨(marginalization_retains_total_mass joint).trans normalized,
    marginalization_retains_nonnegative_matter joint matter⟩

theorem the_deceleration_distribution_is_the_same_direct_joint_pushforward
    (joint : Measure (Parameters × Nuisance)) :
    (marginal joint).map deceleration = joint.map (fun pair => deceleration pair.1) := by
  exact Measure.map_map the_two_component_deceleration_is_continuous.measurable measurable_fst

theorem acceleration_confidence_requires_the_joint_acceleration_region
    (joint : Measure (Parameters × Nuisance)) (threshold : ENNReal) :
    threshold ≤ marginal joint accelerating ↔ threshold ≤ joint (accelerating ×ˢ Set.univ) := by
  rw [marginalization_retains_the_same_parameter_event joint _ the_acceleration_region_is_measurable]

theorem a_normalized_joint_acceleration_calculation_establishes_nonvacuous_evidence
    (joint : Measure (Parameters × Nuisance))
    (normalized : joint Set.univ = 1)
    (matter : ∀ᵐ pair ∂joint, 0 ≤ pair.1.1)
    (confidence : ENNReal) (preferred : (1 / 2 : ENNReal) < confidence)
    (region : confidence ≤ joint (accelerating ×ˢ Set.univ)) :
    NonvacuousAccelerationPosteriorAt (marginal joint) confidence :=
  ⟨a_normalized_joint_posterior_gives_the_actual_physical_marginal joint normalized matter,
    preferred, (acceleration_confidence_requires_the_joint_acceleration_region joint confidence).mpr region⟩

theorem an_actual_joint_density_gives_the_iterated_nuisance_integral
    (parameterReference : Measure Parameters) [SFinite parameterReference]
    (nuisanceReference : Measure Nuisance) [SFinite nuisanceReference]
    (density : Parameters × Nuisance → ENNReal) (measurable : Measurable density)
    (event : Set Parameters) (eventMeasurable : MeasurableSet event) :
    marginal ((parameterReference.prod nuisanceReference).withDensity density) event =
      ∫⁻ parameters in event, ∫⁻ nuisance, density (parameters, nuisance)
        ∂nuisanceReference ∂parameterReference := by
  rw [marginalization_retains_the_same_parameter_event _ _ eventMeasurable,
    withDensity_apply _ (eventMeasurable.prod MeasurableSet.univ),
    setLIntegral_prod _ measurable.aemeasurable, Measure.restrict_univ]

theorem a_joint_density_has_no_coasting_mass_after_marginalization
    (joint : Measure (Parameters × Nuisance))
    (nuisanceReference : Measure Nuisance) [SFinite nuisanceReference]
    (density : joint ≪ volume.prod nuisanceReference) : marginal joint coasting = 0 := by
  rw [marginalization_retains_the_same_parameter_event joint _ the_coasting_region_is_measurable]
  apply density
  rw [Measure.prod_prod, the_coasting_line_has_zero_two_dimensional_volume, zero_mul]

theorem a_joint_density_justifies_the_printed_strict_weak_boundary_identification
    (joint : Measure (Parameters × Nuisance))
    (nuisanceReference : Measure Nuisance) [SFinite nuisanceReference]
    (density : joint ≪ volume.prod nuisanceReference) :
    marginal joint nondecelerating = marginal joint accelerating := by
  rw [weak_acceleration_probability_retains_the_coasting_mass,
    a_joint_density_has_no_coasting_mass_after_marginalization joint nuisanceReference density,
    add_zero]

end NuisanceMarginalization

namespace Countermodels

def deceleratingPositiveLambda : Parameters := (1, 1 / 4)
def acceleratingPositiveLambda : Parameters := (1, 1)
def coastingPositiveLambda : Parameters := (1, 1 / 2)

theorem positive_lambda_does_not_by_itself_supply_acceleration :
    0 < deceleratingPositiveLambda.1 ∧ deceleratingPositiveLambda ∈ positiveLambda ∧
      deceleration deceleratingPositiveLambda = 1 / 4 ∧
      deceleratingPositiveLambda ∉ accelerating := by
  norm_num [deceleratingPositiveLambda, deceleration, positiveLambda, accelerating]

def skewedPosterior : Measure Parameters :=
  (19 / 20 : ENNReal) • Measure.dirac deceleratingPositiveLambda +
    (1 / 20 : ENNReal) • Measure.dirac acceleratingPositiveLambda

theorem the_constructed_posterior_weights_sum_to_one :
    (19 / 20 : ENNReal) + 1 / 20 = 1 := by
  rw [ENNReal.div_add_div_same]
  rw [show (19 : ENNReal) + 1 = 20 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem the_constructed_posterior_is_normalized_and_has_nonnegative_matter :
    NormalizedPosteriorAt skewedPosterior := by
  constructor
  · simpa only [skewedPosterior, Measure.add_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one] using the_constructed_posterior_weights_sum_to_one
  · unfold NonnegativeMatterPriorAt
    rw [skewedPosterior, ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (by simp [MeasureTheory.ae_dirac_eq, deceleratingPositiveLambda])
        (19 / 20 : ENNReal)
    · exact Measure.ae_smul_measure (by simp [MeasureTheory.ae_dirac_eq, acceleratingPositiveLambda])
        (1 / 20 : ENNReal)

theorem the_two_posterior_regions_have_computed_different_masses :
    skewedPosterior positiveLambda = 1 ∧ skewedPosterior accelerating = 1 / 20 := by
  norm_num [skewedPosterior, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    ENNReal.smul_def, positiveLambda, accelerating, deceleration,
    deceleratingPositiveLambda, acceleratingPositiveLambda, Set.indicator_apply]
  simpa only [one_div] using the_constructed_posterior_weights_sum_to_one

theorem certainty_of_positive_lambda_does_not_supply_even_half_mass_for_acceleration :
    NormalizedPosteriorAt skewedPosterior ∧ skewedPosterior positiveLambda = 1 ∧
      skewedPosterior accelerating < 1 / 2 := by
  refine ⟨the_constructed_posterior_is_normalized_and_has_nonnegative_matter,
    the_two_posterior_regions_have_computed_different_masses.1, ?_⟩
  rw [the_two_posterior_regions_have_computed_different_masses.2]
  norm_num

theorem a_coasting_atom_separates_the_printed_weak_and_strict_regions :
    NormalizedPosteriorAt (Measure.dirac coastingPositiveLambda) ∧
      Measure.dirac coastingPositiveLambda nondecelerating = 1 ∧
      Measure.dirac coastingPositiveLambda accelerating = 0 := by
  norm_num [NormalizedPosteriorAt, NonnegativeMatterPriorAt, MeasureTheory.ae_dirac_eq,
    Measure.dirac_apply, Set.indicator_apply, coastingPositiveLambda,
    nondecelerating, accelerating, deceleration]

theorem negative_matter_removes_the_positive_lambda_necessity :
    ((-2, -1 / 2) : Parameters) ∈ accelerating ∧
      ((-2, -1 / 2) : Parameters) ∉ positiveLambda := by
  norm_num [accelerating, deceleration, positiveLambda]

namespace LikelihoodModel

open StandardCandlePosterior.LikelihoodModel

def uninformedVacuumDirection : LikelihoodModel Parameters where
  prior := (volume.restrict (Icc (1 : Real) 2)).prod volume
  chiSquare parameters := parameters.1 ^ 2

theorem the_uninformed_direction_has_an_actual_gaussian_likelihood :
    ∀ matter vacuum, uninformedVacuumDirection.relativeLikelihood (matter, vacuum) =
      ENNReal.ofReal (Real.exp (-matter ^ 2 / 2)) := by
  intros
  rfl

theorem the_uninformed_direction_prior_really_has_nonnegative_matter :
    NonnegativeMatterPriorAt uninformedVacuumDirection.prior := by
  unfold NonnegativeMatterPriorAt
  apply ae_iff.mpr
  have forbidden : {parameters : Parameters | ¬0 ≤ parameters.1} =
      {matter : Real | matter < 0} ×ˢ (Set.univ : Set Real) := by
    ext parameters
    simp only [mem_setOf_eq, mem_prod, mem_univ, and_true, not_le]
  rw [forbidden, uninformedVacuumDirection, Measure.prod_prod]
  have measurable : MeasurableSet {matter : Real | matter < 0} :=
    measurableSet_lt measurable_id measurable_const
  have excluded : (volume.restrict (Icc (1 : Real) 2)) {matter : Real | matter < 0} = 0 := by
    have empty : {matter : Real | matter < 0} ∩ Icc (1 : Real) 2 = ∅ := by
      ext matter
      simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨negative, lower, _upper⟩
      linarith
    calc
      _ = volume ({matter : Real | matter < 0} ∩ Icc (1 : Real) 2) :=
        Measure.restrict_apply measurable
      _ = 0 := by rw [empty, measure_empty]
  rw [excluded, zero_mul]

theorem the_unconstrained_vacuum_coordinate_makes_the_normalizer_infinite :
    uninformedVacuumDirection.evidence = ⊤ := by
  have measurable : Measurable uninformedVacuumDirection.relativeLikelihood := by
    unfold relativeLikelihood uninformedVacuumDirection
    fun_prop
  unfold evidence
  rw [show uninformedVacuumDirection.prior =
    (volume.restrict (Icc (1 : Real) 2)).prod volume from rfl,
    lintegral_prod _ measurable.aemeasurable]
  have infiniteSlice (matter : Real) :
      (∫⁻ vacuum : Real, uninformedVacuumDirection.relativeLikelihood (matter, vacuum)) = ⊤ := by
    simp only [the_uninformed_direction_has_an_actual_gaussian_likelihood, lintegral_const,
      Real.volume_univ]
    exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  calc
    _ = ∫⁻ _matter : Real, (⊤ : ENNReal) ∂volume.restrict (Icc (1 : Real) 2) :=
      lintegral_congr infiniteSlice
    _ = ⊤ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
      rw [show (2 : Real) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one]

theorem positive_finite_gaussian_values_do_not_establish_a_normalized_posterior :
    NonnegativeMatterPriorAt uninformedVacuumDirection.prior ∧
      (∀ parameters, 0 < uninformedVacuumDirection.relativeLikelihood parameters ∧
        uninformedVacuumDirection.relativeLikelihood parameters < ⊤) ∧
      uninformedVacuumDirection.evidence = ⊤ ∧
      uninformedVacuumDirection.posterior = 0 ∧
      ¬NormalizedPosteriorAt uninformedVacuumDirection.posterior := by
  have zero : uninformedVacuumDirection.posterior = 0 := by
    simp [posterior, the_unconstrained_vacuum_coordinate_makes_the_normalizer_infinite]
  refine ⟨the_uninformed_direction_prior_really_has_nonnegative_matter,
    uninformedVacuumDirection.every_gaussian_relative_likelihood_is_positive_and_finite,
    the_unconstrained_vacuum_coordinate_makes_the_normalizer_infinite, zero, ?_⟩
  rw [zero]
  simp [NormalizedPosteriorAt]

end LikelihoodModel

namespace NuisanceMarginalization

open StandardCandlePosterior.NuisanceMarginalization

def twoNuisancePointJoint : Measure (Parameters × Real) :=
  (9 / 22 : ENNReal) • Measure.dirac (acceleratingPositiveLambda, 0) +
    (1 / 22 : ENNReal) • Measure.dirac (acceleratingPositiveLambda, 1) +
    (6 / 22 : ENNReal) • Measure.dirac (deceleratingPositiveLambda, 0) +
    (6 / 22 : ENNReal) • Measure.dirac (deceleratingPositiveLambda, 1)

def profiledAtomMass (parameters : Parameters) : ENNReal :=
  max (twoNuisancePointJoint {(parameters, 0)}) (twoNuisancePointJoint {(parameters, 1)})

theorem the_constructed_marginal_sums_both_nuisance_masses :
    marginal twoNuisancePointJoint =
      (10 / 22 : ENNReal) • Measure.dirac acceleratingPositiveLambda +
        (12 / 22 : ENNReal) • Measure.dirac deceleratingPositiveLambda := by
  simp only [marginal, twoNuisancePointJoint, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_dirac measurable_fst]
  rw [← add_smul, add_assoc, ← add_smul, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  norm_num

theorem the_constructed_joint_has_total_mass_one :
    twoNuisancePointJoint Set.univ = 1 := by
  rw [← marginalization_retains_total_mass, the_constructed_marginal_sums_both_nuisance_masses]
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same, show (10 : ENNReal) + 12 = 22 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem the_constructed_joint_has_nonnegative_matter :
    ∀ᵐ pair ∂twoNuisancePointJoint, 0 ≤ pair.1.1 := by
  simp only [twoNuisancePointJoint, ae_add_measure_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
    apply Measure.ae_smul_measure <;>
      norm_num [MeasureTheory.ae_dirac_eq, acceleratingPositiveLambda, deceleratingPositiveLambda]

theorem the_constructed_marginal_is_a_normalized_physical_posterior :
    NormalizedPosteriorAt (marginal twoNuisancePointJoint) :=
  a_normalized_joint_posterior_gives_the_actual_physical_marginal _
    the_constructed_joint_has_total_mass_one the_constructed_joint_has_nonnegative_matter

theorem the_profiled_point_masses_prefer_the_accelerating_parameters :
    profiledAtomMass acceleratingPositiveLambda = 9 / 22 ∧
      profiledAtomMass deceleratingPositiveLambda = 6 / 22 ∧
      profiledAtomMass deceleratingPositiveLambda < profiledAtomMass acceleratingPositiveLambda := by
  have values : profiledAtomMass acceleratingPositiveLambda = 9 / 22 ∧
      profiledAtomMass deceleratingPositiveLambda = 6 / 22 := by
    norm_num [profiledAtomMass, twoNuisancePointJoint, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply, Set.indicator_apply, acceleratingPositiveLambda, deceleratingPositiveLambda]
    simpa only [one_div] using
      (ENNReal.div_le_div_right (show (1 : ENNReal) ≤ 9 by norm_num) 22)
  refine ⟨values.1, values.2, ?_⟩
  rw [values.1, values.2]
  exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

theorem the_marginalized_acceleration_mass_is_computed_and_below_one_half :
    marginal twoNuisancePointJoint accelerating = 10 / 22 ∧
      marginal twoNuisancePointJoint accelerating < 1 / 2 := by
  have mass : marginal twoNuisancePointJoint accelerating = 10 / 22 := by
    rw [the_constructed_marginal_sums_both_nuisance_masses]
    norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply,
      acceleratingPositiveLambda, deceleratingPositiveLambda, accelerating, deceleration]
  refine ⟨mass, ?_⟩
  rw [mass]
  calc
    (10 : ENNReal) / 22 < 11 / 22 :=
      ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 2 := by
      apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      norm_num

theorem profiling_and_marginal_acceleration_preference_can_disagree :
    NormalizedPosteriorAt (marginal twoNuisancePointJoint) ∧
      profiledAtomMass deceleratingPositiveLambda < profiledAtomMass acceleratingPositiveLambda ∧
      marginal twoNuisancePointJoint accelerating < 1 / 2 :=
  ⟨the_constructed_marginal_is_a_normalized_physical_posterior,
    the_profiled_point_masses_prefer_the_accelerating_parameters.2.2,
    the_marginalized_acceleration_mass_is_computed_and_below_one_half.2⟩

end NuisanceMarginalization

end Countermodels

end

end StandardCandlePosterior

namespace StandardCandleAccelerationInferenceCountermodels

def observationsWithoutFitContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedCalibration := ()
  selectedObservation := ()
  selectedModelFamily := ()
  selectedReferenceModel := ()
  selectedFit := ()
  selectedSystematicAssessment := ()
  selectedAccelerationInterpretation := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  standardCandleCalibrationAppliedAt := fun _ _ _ => True
  magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => True
  evidenceAccessibleAt := fun _ _ => True
  evidenceObtainsAt := fun _ _ => True
  modelFamilyValidAt := fun _ _ => True
  referenceModelSelectedAt := fun _ _ _ => True
  referenceModelNonacceleratingAt := fun _ _ _ => True
  modelFamilyFitCalculatedAt := fun _ _ _ _ => False
  evidenceSupportsModelFamilyAt := fun _ _ _ => False
  referenceModelDisfavoredAt := fun _ _ _ => False
  preferredFitRegionCalculatedAt := fun _ _ _ => False
  fitRegionSupportsAccelerationAt := fun _ _ _ _ => False
  evidenceIndicatesAccelerationAt := fun _ _ _ => False
  identifiedSystematicsAssessedAt := fun _ _ _ _ => False
  resultRobustToAssessedSystematicsAt := fun _ _ _ => False
  unquantifiedAlternativesRemainAt := fun _ _ => True

def observationsWithoutFitModel := observationsWithoutFitContext.modelAt

def observationsWithoutFitSetup :
    observationsWithoutFitContext.ObservationalEvidenceSetupAt
      observationsWithoutFitModel :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

def observationsWithoutFitModelSetup :
    observationsWithoutFitContext.CosmologicalModelSetupAt
      observationsWithoutFitModel :=
  ⟨trivial, trivial, trivial⟩

theorem calibrated_evidence_does_not_perform_a_cosmological_fit :
    observationsWithoutFitContext.ObservationalEvidenceSetupAt
        observationsWithoutFitModel ∧
      observationsWithoutFitContext.CosmologicalModelSetupAt
          observationsWithoutFitModel ∧
        ¬observationsWithoutFitContext.CosmologicalFitCalculationAt
          observationsWithoutFitModel := by
  refine
    ⟨observationsWithoutFitSetup, observationsWithoutFitModelSetup, ?_⟩
  intro calculation
  have outputs :=
    calculation
      ⟨observationsWithoutFitSetup, observationsWithoutFitModelSetup⟩
  exact outputs.1

theorem calibrated_evidence_does_not_supply_the_complete_route :
    ¬observationsWithoutFitContext.StandardCandleAccelerationRouteApplicableAt
      observationsWithoutFitModel := by
  intro route
  exact calibrated_evidence_does_not_perform_a_cosmological_fit.2.2
    route.2.2.2.1

def fitWithoutAccelerationContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedCalibration := ()
  selectedObservation := ()
  selectedModelFamily := ()
  selectedReferenceModel := ()
  selectedFit := ()
  selectedSystematicAssessment := ()
  selectedAccelerationInterpretation := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  standardCandleCalibrationAppliedAt := fun _ _ _ => True
  magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => True
  evidenceAccessibleAt := fun _ _ => True
  evidenceObtainsAt := fun _ _ => True
  modelFamilyValidAt := fun _ _ => True
  referenceModelSelectedAt := fun _ _ _ => True
  referenceModelNonacceleratingAt := fun _ _ _ => True
  modelFamilyFitCalculatedAt := fun _ _ _ _ => True
  evidenceSupportsModelFamilyAt := fun _ _ _ => True
  referenceModelDisfavoredAt := fun _ _ _ => True
  preferredFitRegionCalculatedAt := fun _ _ _ => True
  fitRegionSupportsAccelerationAt := fun _ _ _ _ => False
  evidenceIndicatesAccelerationAt := fun _ _ _ => False
  identifiedSystematicsAssessedAt := fun _ _ _ _ => True
  resultRobustToAssessedSystematicsAt := fun _ _ _ => True
  unquantifiedAlternativesRemainAt := fun _ _ => True

def fitWithoutAccelerationModel := fitWithoutAccelerationContext.modelAt

def fitWithoutAccelerationEstablishedFit :
    fitWithoutAccelerationContext.EstablishedCosmologicalFitAt
      fitWithoutAccelerationModel := by
  exact
    ⟨⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
        ⟨trivial, trivial, trivial⟩⟩,
      trivial, trivial, trivial, trivial⟩

theorem a_preferred_fit_region_does_not_supply_acceleration_interpretation :
    fitWithoutAccelerationContext.EstablishedCosmologicalFitAt
        fitWithoutAccelerationModel ∧
      ¬fitWithoutAccelerationContext.AccelerationInterpretationCalculationAt
        fitWithoutAccelerationModel := by
  refine ⟨fitWithoutAccelerationEstablishedFit, ?_⟩
  intro calculation
  exact (calculation fitWithoutAccelerationEstablishedFit).1

theorem a_completed_fit_without_an_acceleration_bridge_is_not_applicable :
    ¬fitWithoutAccelerationContext.StandardCandleAccelerationRouteApplicableAt
      fitWithoutAccelerationModel := by
  intro route
  exact
    a_preferred_fit_region_does_not_supply_acceleration_interpretation.2
      route.2.2.2.2.1

def completeContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedCalibration := ()
  selectedObservation := ()
  selectedModelFamily := ()
  selectedReferenceModel := ()
  selectedFit := ()
  selectedSystematicAssessment := ()
  selectedAccelerationInterpretation := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  standardCandleCalibrationAppliedAt := fun _ _ _ => True
  magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => True
  evidenceAccessibleAt := fun _ _ => True
  evidenceObtainsAt := fun _ _ => True
  modelFamilyValidAt := fun _ _ => True
  referenceModelSelectedAt := fun _ _ _ => True
  referenceModelNonacceleratingAt := fun _ _ _ => True
  modelFamilyFitCalculatedAt := fun _ _ _ _ => True
  evidenceSupportsModelFamilyAt := fun _ _ _ => True
  referenceModelDisfavoredAt := fun _ _ _ => True
  preferredFitRegionCalculatedAt := fun _ _ _ => True
  fitRegionSupportsAccelerationAt := fun _ _ _ _ => True
  evidenceIndicatesAccelerationAt := fun _ _ _ => True
  identifiedSystematicsAssessedAt := fun _ _ _ _ => True
  resultRobustToAssessedSystematicsAt := fun _ _ _ => True
  unquantifiedAlternativesRemainAt := fun _ _ => True

def completeModel := completeContext.modelAt

def completeRoute :
    completeContext.StandardCandleAccelerationRouteApplicableAt
      completeModel := by
  apply completeContext.inputs_make_standard_candle_acceleration_route_applicable
  · rfl
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial, trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial, trivial⟩

def completeEstablished :
    completeContext.EstablishedStandardCandleAccelerationInferenceAt
      completeModel :=
  completeContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      completeRoute

/-!
A complete selected route and ordinary structural explanation do not identify
whether Riess's two-distance-method likelihood route, Perlmutter's
stretch/Fit-C route, or some other paper-local derivation produced the
qualified acceleration result.
-/
theorem
    completed_acceleration_inference_and_route_without_source_derivation_have_no_source_structural_explanation :
    completeContext.EstablishedStandardCandleAccelerationInferenceAt
        completeModel ∧
      completeContext.StandardCandleAccelerationRouteApplicableAt
          completeModel ∧
        completeContext.RouteStructuralStandardCandleAccelerationExplanationAt
            completeModel ∧
          ¬completeContext.RouteSourceStructuralStandardCandleAccelerationExplanationAt
            completeModel () (fun _ : Unit => False) := by
  have ordinary :=
    completeContext
      |>.applicable_route_realizes_structural_standard_candle_acceleration_explanation
        completeRoute
  refine ⟨completeEstablished, completeRoute, ordinary, ?_⟩
  intro sourced
  exact
    completeContext
      |>.source_structural_standard_candle_acceleration_explanation_exposes_derivation
        sourced

def AllAlternativesClosedAt
    (model :
      StandardCandleAccelerationInferenceModel
        Unit Unit Unit Unit Unit Unit Unit Unit Unit) : Prop :=
  ¬model.unquantifiedAlternativesRemainAt
    model.systematicAssessment model.regime

theorem robustness_to_identified_systematics_does_not_close_all_alternatives :
      completeModel.resultRobustToAssessedSystematicsAt
        completeModel.systematicAssessment
          completeModel.accelerationInterpretation completeModel.regime ∧
      ¬AllAlternativesClosedAt completeModel := by
  have qualified :=
    completeContext.established_inference_exposes_qualified_robustness
      completeEstablished
  exact ⟨qualified.2.1, fun closed => closed qualified.2.2⟩

def countermodelTheoryTrue : Unit -> Prop := fun _ => False

theorem statistical_model_support_does_not_establish_theory_truth :
    completeContext.toModelEvidenceContext.SupportsModel
        completeModel.observation completeModel.modelFamily
          completeModel.regime ∧
      Not (countermodelTheoryTrue ()) := by
  exact
    ⟨completeContext.established_inference_realizes_evidence_support
        completeEstablished,
      id⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    StandardCandleAccelerationInferenceInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesStandardCandleModel := fun _ _ => False
  standardCandleModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completeContext.EstablishedStandardCandleAccelerationInferenceAt
        completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completeModel := by
  refine ⟨completeEstablished, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def declaredInterpretation :
    StandardCandleAccelerationInferenceInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesStandardCandleModel := fun _ _ => True
  standardCandleModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def observationsWithoutFitSelectedSetup :
    observationsWithoutFitContext.SelectedStandardCandleSetupAt
      observationsWithoutFitModel :=
  ⟨rfl, observationsWithoutFitSetup, observationsWithoutFitModelSetup⟩

def groundingWithoutTechnicalRoute :
    observationsWithoutFitContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected observationsWithoutFitModel := by
  apply observationsWithoutFitContext.theory_model_inputs_establish_grounding
    declaredInterpretation
  · exact observationsWithoutFitSelectedSetup
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_the_technical_route :
    observationsWithoutFitContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected observationsWithoutFitModel ∧
      ¬observationsWithoutFitContext.StandardCandleAccelerationRouteApplicableAt
        observationsWithoutFitModel :=
  ⟨groundingWithoutTechnicalRoute,
    calibrated_evidence_does_not_supply_the_complete_route⟩

theorem selected_standard_candle_setup_can_ground_without_fit_output :
    observationsWithoutFitContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected observationsWithoutFitModel ∧
      observationsWithoutFitContext.SelectedStandardCandleSetupAt
          observationsWithoutFitModel ∧
        ¬observationsWithoutFitModel.NonvacuousStandardCandleAccelerationInferenceAt ∧
          ¬observationsWithoutFitContext.EstablishedStandardCandleAccelerationInferenceAt
            observationsWithoutFitModel := by
  have noOutput :
      ¬observationsWithoutFitModel.NonvacuousStandardCandleAccelerationInferenceAt := by
    intro output
    exact output.2.2.1.1
  refine
    ⟨groundingWithoutTechnicalRoute, observationsWithoutFitSelectedSetup,
      noOutput, ?_⟩
  intro established
  exact noOutput
    (observationsWithoutFitContext
      |>.established_inference_exhibits_nonvacuous_standard_candle_acceleration_inference
        established)

def outputsWithoutSelectedSetupContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with descriptionValidAt := fun _ _ => False }

def outputsWithoutSelectedSetupModel :=
  outputsWithoutSelectedSetupContext.modelAt

/--
All three implication-valued calculation contracts may hold vacuously when
the selected observational setup fails. Even with exact selected semantics,
they do not supply the technical route, established inference, or direct
nonvacuous endpoint.
-/
theorem a_vacuous_calculation_contract_does_not_establish_a_terminal_inference :
    outputsWithoutSelectedSetupContext.SelectedStandardCandleSemanticsAt
        outputsWithoutSelectedSetupModel ∧
      outputsWithoutSelectedSetupContext.CosmologicalFitCalculationAt
          outputsWithoutSelectedSetupModel ∧
        outputsWithoutSelectedSetupContext.AccelerationInterpretationCalculationAt
            outputsWithoutSelectedSetupModel ∧
          outputsWithoutSelectedSetupContext.RobustnessAssessmentCalculationAt
              outputsWithoutSelectedSetupModel ∧
            ¬outputsWithoutSelectedSetupContext.SelectedStandardCandleSetupAt
                outputsWithoutSelectedSetupModel ∧
              ¬outputsWithoutSelectedSetupContext.StandardCandleAccelerationRouteApplicableAt
                  outputsWithoutSelectedSetupModel ∧
                ¬outputsWithoutSelectedSetupContext.EstablishedStandardCandleAccelerationInferenceAt
                    outputsWithoutSelectedSetupModel ∧
                  ¬outputsWithoutSelectedSetupModel.NonvacuousStandardCandleAccelerationInferenceAt := by
  have noFitSetup :
      ¬outputsWithoutSelectedSetupContext.FitSetupAt
        outputsWithoutSelectedSetupModel := by
    intro setup
    exact setup.1.1
  have fitCalculation :
      outputsWithoutSelectedSetupContext.CosmologicalFitCalculationAt
        outputsWithoutSelectedSetupModel := by
    intro setup
    exact False.elim (noFitSetup setup)
  have interpretationCalculation :
      outputsWithoutSelectedSetupContext.AccelerationInterpretationCalculationAt
        outputsWithoutSelectedSetupModel := by
    intro fit
    exact False.elim (noFitSetup fit.1)
  have robustnessCalculation :
      outputsWithoutSelectedSetupContext.RobustnessAssessmentCalculationAt
        outputsWithoutSelectedSetupModel := by
    intro interpreted
    exact False.elim (noFitSetup interpreted.1.1)
  have noSelectedSetup :
      ¬outputsWithoutSelectedSetupContext.SelectedStandardCandleSetupAt
        outputsWithoutSelectedSetupModel :=
    fun setup => noFitSetup setup.2
  have noRoute :
      ¬outputsWithoutSelectedSetupContext.StandardCandleAccelerationRouteApplicableAt
        outputsWithoutSelectedSetupModel := by
    intro route
    exact noFitSetup ⟨route.2.1, route.2.2.1⟩
  have noEstablished :
      ¬outputsWithoutSelectedSetupContext.EstablishedStandardCandleAccelerationInferenceAt
        outputsWithoutSelectedSetupModel := by
    intro established
    exact noFitSetup established.2.1.1.1
  refine
    ⟨rfl, fitCalculation, interpretationCalculation, robustnessCalculation,
      noSelectedSetup, noRoute, noEstablished, ?_⟩
  intro direct
  exact direct.1.1

theorem acceleration_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedSetupContext.SelectedStandardCandleSemanticsAt
        outputsWithoutSelectedSetupModel ∧
      outputsWithoutSelectedSetupModel.DirectCosmologicalFitOutputsAt ∧
        outputsWithoutSelectedSetupModel.DirectAccelerationInterpretationOutputsAt ∧
          outputsWithoutSelectedSetupModel.DirectQualifiedRobustnessOutputsAt ∧
            ¬outputsWithoutSelectedSetupContext.SelectedStandardCandleSetupAt
                outputsWithoutSelectedSetupModel ∧
              ¬outputsWithoutSelectedSetupContext.TheoryModelGroundingAt
                declaredInterpretation .selected .selected
                  outputsWithoutSelectedSetupModel := by
  have noSetup :
      ¬outputsWithoutSelectedSetupContext.SelectedStandardCandleSetupAt
        outputsWithoutSelectedSetupModel := by
    intro setup
    exact setup.2.1.1
  refine ⟨rfl, ?_, ?_, ?_, noSetup, ?_⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · intro grounding
    exact noSetup
      (outputsWithoutSelectedSetupContext
        |>.theory_model_grounding_exposes_selected_standard_candle_setup
          declaredInterpretation grounding)

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (forall claim,
      (observationsWithoutFitContext.toTheoryModelContext
        declaredInterpretation).theoryEntails
          (StandardCandleAccelerationInferenceContext.standardCandleTheoryAt
            TestTheory.selected observationsWithoutFitModel) claim ()) ∧
      (forall claim,
        (observationsWithoutFitContext.toTheoryModelContext
          declaredInterpretation).trueIn
          (StandardCandleAccelerationInferenceContext.standardCandleWorldAt
              TestWorld.selected observationsWithoutFitModel) claim ()) ∧
        ¬observationsWithoutFitContext.StandardCandleAccelerationRouteApplicableAt
          observationsWithoutFitModel := by
  refine ⟨?_, ?_, calibrated_evidence_does_not_supply_the_complete_route⟩
  · intro _
    exact ⟨trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial⟩

/--
A finite source-shaped realization of the complete route. The fitted family
and nonaccelerating reference are distinct, and every relation is restricted
to the selected data rather than being universally true.
-/
def routeActiveContext :
    StandardCandleAccelerationInferenceContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSample := false
  selectedCalibration := false
  selectedObservation := false
  selectedModelFamily := false
  selectedReferenceModel := true
  selectedFit := false
  selectedSystematicAssessment := false
  selectedAccelerationInterpretation := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  sampleSelectedAt := fun sample regime =>
    sample = false ∧ regime = false
  standardCandleCalibrationAppliedAt := fun calibration sample regime =>
    calibration = false ∧ sample = false ∧ regime = false
  magnitudeRedshiftDataConstructedAt :=
    fun observation calibration sample regime =>
      observation = false ∧ calibration = false ∧ sample = false ∧
        regime = false
  evidenceAccessibleAt := fun observation regime =>
    observation = false ∧ regime = false
  evidenceObtainsAt := fun observation regime =>
    observation = false ∧ regime = false
  modelFamilyValidAt := fun family regime =>
    family = false ∧ regime = false
  referenceModelSelectedAt := fun reference family regime =>
    reference = true ∧ family = false ∧ regime = false
  referenceModelNonacceleratingAt := fun reference interpretation regime =>
    reference = true ∧ interpretation = false ∧ regime = false
  modelFamilyFitCalculatedAt := fun fit observation family regime =>
    fit = false ∧ observation = false ∧ family = false ∧ regime = false
  evidenceSupportsModelFamilyAt := fun observation family regime =>
    observation = false ∧ family = false ∧ regime = false
  referenceModelDisfavoredAt := fun fit reference regime =>
    fit = false ∧ reference = true ∧ regime = false
  preferredFitRegionCalculatedAt := fun fit family regime =>
    fit = false ∧ family = false ∧ regime = false
  fitRegionSupportsAccelerationAt := fun fit family interpretation regime =>
    fit = false ∧ family = false ∧ interpretation = false ∧ regime = false
  evidenceIndicatesAccelerationAt := fun observation interpretation regime =>
    observation = false ∧ interpretation = false ∧ regime = false
  identifiedSystematicsAssessedAt := fun assessment observation fit regime =>
    assessment = false ∧ observation = false ∧ fit = false ∧ regime = false
  resultRobustToAssessedSystematicsAt :=
    fun assessment interpretation regime =>
      assessment = false ∧ interpretation = false ∧ regime = false
  unquantifiedAlternativesRemainAt := fun assessment regime =>
    assessment = false ∧ regime = false

def routeActiveModel :
    StandardCandleAccelerationInferenceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  routeActiveContext.modelAt

def routeActiveRoute :
    routeActiveContext.StandardCandleAccelerationRouteApplicableAt
      routeActiveModel := by
  apply routeActiveContext.inputs_make_standard_candle_acceleration_route_applicable
  · rfl
  · simp [StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
      routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · simp [StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
      routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _setup
    simp [routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _fit
    simp [routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _acceleration
    simp [routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]

def routeActiveEstablished :
    routeActiveContext.EstablishedStandardCandleAccelerationInferenceAt
      routeActiveModel :=
  routeActiveContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      routeActiveRoute

theorem route_active_model_realizes_nonvacuous_standard_candle_acceleration_inference :
    routeActiveModel.NonvacuousStandardCandleAccelerationInferenceAt :=
  routeActiveContext
    |>.established_inference_exhibits_nonvacuous_standard_candle_acceleration_inference
      routeActiveEstablished

inductive CandleDescription where
  | selected
  | control

inductive CandleSample where
  | highRedshift
  | control
  | excluded

inductive CandleCalibration where
  | standardized
  | control

inductive CandleObservation where
  | supernovaHubbleDiagram
  | control

inductive CandleCosmology where
  | acceleratingFamily
  | nonacceleratingReference
  | controlFamily
  | controlReference

inductive CandleFit where
  | selected
  | control

inductive CandleSystematics where
  | selected
  | control

inductive CandleInterpretation where
  | acceleratedExpansion
  | nonacceleratingBenchmark
  | controlAcceleration

inductive CandleRegime where
  | selected
  | control

def physicalStandardCandleContext :
    StandardCandleAccelerationInferenceContext
      CandleDescription CandleSample CandleCalibration CandleObservation
        CandleCosmology CandleFit CandleSystematics CandleInterpretation
          CandleRegime where
  selectedDescription := .selected
  selectedSample := .highRedshift
  selectedCalibration := .standardized
  selectedObservation := .supernovaHubbleDiagram
  selectedModelFamily := .acceleratingFamily
  selectedReferenceModel := .nonacceleratingReference
  selectedFit := .selected
  selectedSystematicAssessment := .selected
  selectedAccelerationInterpretation := .acceleratedExpansion
  selectedRegime := .selected
  descriptionValidAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  sampleSelectedAt
    | .highRedshift, .selected => True
    | .control, .control => True
    | _, _ => False
  standardCandleCalibrationAppliedAt
    | .standardized, .highRedshift, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  magnitudeRedshiftDataConstructedAt
    | .supernovaHubbleDiagram, .standardized, .highRedshift, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  evidenceAccessibleAt
    | .supernovaHubbleDiagram, .selected => True
    | .control, .control => True
    | _, _ => False
  evidenceObtainsAt
    | .supernovaHubbleDiagram, .selected => True
    | .control, .control => True
    | _, _ => False
  modelFamilyValidAt
    | .acceleratingFamily, .selected => True
    | .controlFamily, .control => True
    | _, _ => False
  referenceModelSelectedAt
    | .nonacceleratingReference, .acceleratingFamily, .selected => True
    | .controlReference, .controlFamily, .control => True
    | _, _, _ => False
  referenceModelNonacceleratingAt
    | .nonacceleratingReference, .acceleratedExpansion, .selected => True
    | .controlReference, .controlAcceleration, .control => True
    | _, _, _ => False
  modelFamilyFitCalculatedAt
    | .selected, .supernovaHubbleDiagram, .acceleratingFamily, .selected => True
    | .control, .control, .controlFamily, .control => True
    | _, _, _, _ => False
  evidenceSupportsModelFamilyAt
    | .supernovaHubbleDiagram, .acceleratingFamily, .selected => True
    | .control, .controlFamily, .control => True
    | _, _, _ => False
  referenceModelDisfavoredAt
    | .selected, .nonacceleratingReference, .selected => True
    | .control, .controlReference, .control => True
    | _, _, _ => False
  preferredFitRegionCalculatedAt
    | .selected, .acceleratingFamily, .selected => True
    | .control, .controlFamily, .control => True
    | _, _, _ => False
  fitRegionSupportsAccelerationAt
    | .selected, .acceleratingFamily, .acceleratedExpansion, .selected => True
    | .control, .controlFamily, .controlAcceleration, .control => True
    | _, _, _, _ => False
  evidenceIndicatesAccelerationAt
    | .supernovaHubbleDiagram, .acceleratedExpansion, .selected => True
    | .control, .controlAcceleration, .control => True
    | _, _, _ => False
  identifiedSystematicsAssessedAt
    | .selected, .supernovaHubbleDiagram, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  resultRobustToAssessedSystematicsAt
    | .selected, .acceleratedExpansion, .selected => True
    | .control, .controlAcceleration, .control => True
    | _, _, _ => False
  unquantifiedAlternativesRemainAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

def physicalStandardCandleModel := physicalStandardCandleContext.modelAt

def physicalStandardCandleRoute :
    physicalStandardCandleContext.StandardCandleAccelerationRouteApplicableAt
      physicalStandardCandleModel := by
  apply
    physicalStandardCandleContext
      |>.inputs_make_standard_candle_acceleration_route_applicable
  · rfl
  · simp [StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
      physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · simp [StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
      physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _setup
    simp [physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _fit
    simp [physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _acceleration
    simp [physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]

def physicalStandardCandleEstablished :
    physicalStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
      physicalStandardCandleModel :=
  physicalStandardCandleContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      physicalStandardCandleRoute

def physicallyObservedWithoutFitContext :=
  { physicalStandardCandleContext with
      modelFamilyFitCalculatedAt :=
        fun
          | .control, .control, .controlFamily, .control => True
          | _, _, _, _ => False
      evidenceSupportsModelFamilyAt :=
        fun
          | .control, .controlFamily, .control => True
          | _, _, _ => False
      referenceModelDisfavoredAt :=
        fun
          | .control, .controlReference, .control => True
          | _, _, _ => False
      preferredFitRegionCalculatedAt :=
        fun
          | .control, .controlFamily, .control => True
          | _, _, _ => False
      fitRegionSupportsAccelerationAt :=
        fun
          | .control, .controlFamily, .controlAcceleration, .control => True
          | _, _, _, _ => False
      evidenceIndicatesAccelerationAt :=
        fun
          | .control, .controlAcceleration, .control => True
          | _, _, _ => False
      identifiedSystematicsAssessedAt :=
        fun
          | .control, .control, .control, .control => True
          | _, _, _, _ => False
      resultRobustToAssessedSystematicsAt :=
        fun
          | .control, .controlAcceleration, .control => True
          | _, _, _ => False }

def physicallyObservedWithoutFitModel :=
  physicallyObservedWithoutFitContext.modelAt

def physicallyFitWithoutAccelerationContext :=
  { physicalStandardCandleContext with
      fitRegionSupportsAccelerationAt :=
        fun
          | .control, .controlFamily, .controlAcceleration, .control => True
          | _, _, _, _ => False
      evidenceIndicatesAccelerationAt :=
        fun
          | .control, .controlAcceleration, .control => True
          | _, _, _ => False }

def physicallyFitWithoutAccelerationModel :=
  physicallyFitWithoutAccelerationContext.modelAt

def controlStandardCandleContext :
    StandardCandleAccelerationInferenceContext
      CandleDescription CandleSample CandleCalibration CandleObservation
        CandleCosmology CandleFit CandleSystematics CandleInterpretation
          CandleRegime :=
  { physicalStandardCandleContext with
      selectedDescription := .control
      selectedSample := .control
      selectedCalibration := .control
      selectedObservation := .control
      selectedModelFamily := .controlFamily
      selectedReferenceModel := .controlReference
      selectedFit := .control
      selectedSystematicAssessment := .control
      selectedAccelerationInterpretation := .controlAcceleration
      selectedRegime := .control }

def controlStandardCandleModel := controlStandardCandleContext.modelAt

def controlStandardCandleRoute :
    controlStandardCandleContext.StandardCandleAccelerationRouteApplicableAt
      controlStandardCandleModel := by
  apply
    controlStandardCandleContext
      |>.inputs_make_standard_candle_acceleration_route_applicable
  · rfl
  · simp [StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
      controlStandardCandleModel, controlStandardCandleContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · simp [StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
      controlStandardCandleModel, controlStandardCandleContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _setup
    simp [controlStandardCandleModel, controlStandardCandleContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _fit
    simp [controlStandardCandleModel, controlStandardCandleContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro _acceleration
    simp [controlStandardCandleModel, controlStandardCandleContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]

def controlStandardCandleEstablished :
    controlStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
      controlStandardCandleModel :=
  controlStandardCandleContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      controlStandardCandleRoute

theorem
    standard_candle_roles_distinguish_samples_calibrations_observations_models_fits_and_control_routes :
    physicalStandardCandleModel.sample = .highRedshift ∧
      physicalStandardCandleModel.calibration = .standardized ∧
        physicalStandardCandleModel.observation = .supernovaHubbleDiagram ∧
          physicalStandardCandleModel.modelFamily ≠
              physicalStandardCandleModel.referenceModel ∧
            physicalStandardCandleModel.accelerationInterpretation =
                .acceleratedExpansion ∧
              physicalStandardCandleModel.accelerationInterpretation ≠
                  .nonacceleratingBenchmark ∧
                physicallyObservedWithoutFitContext.ObservationalEvidenceSetupAt
                    physicallyObservedWithoutFitModel ∧
                  ¬physicallyObservedWithoutFitContext.CosmologicalFitCalculationAt
                      physicallyObservedWithoutFitModel ∧
                    physicallyFitWithoutAccelerationContext.EstablishedCosmologicalFitAt
                        physicallyFitWithoutAccelerationModel ∧
                      ¬physicallyFitWithoutAccelerationContext.AccelerationInterpretationCalculationAt
                            physicallyFitWithoutAccelerationModel ∧
                        physicalStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
                              physicalStandardCandleModel ∧
                          controlStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
                                controlStandardCandleModel ∧
                            physicalStandardCandleModel.unquantifiedAlternativesRemainAt
                                .selected .selected := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    physicalStandardCandleEstablished, controlStandardCandleEstablished, trivial⟩
  · simp [physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · simp [physicalStandardCandleModel, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · simp [StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
      physicallyObservedWithoutFitModel, physicallyObservedWithoutFitContext,
      physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro calculation
    have setup :
        physicallyObservedWithoutFitContext.FitSetupAt
          physicallyObservedWithoutFitModel := by
      simp [StandardCandleAccelerationInferenceContext.FitSetupAt,
        StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
        StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
        physicallyObservedWithoutFitModel, physicallyObservedWithoutFitContext,
        physicalStandardCandleContext,
        StandardCandleAccelerationInferenceContext.modelAt]
    have outputs := calculation setup
    simpa [physicallyObservedWithoutFitModel,
      physicallyObservedWithoutFitContext, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt] using outputs.1
  · simp [StandardCandleAccelerationInferenceContext.EstablishedCosmologicalFitAt,
      StandardCandleAccelerationInferenceContext.FitSetupAt,
      StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
      StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
      physicallyFitWithoutAccelerationModel,
      physicallyFitWithoutAccelerationContext, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt]
  · intro calculation
    have fit :
        physicallyFitWithoutAccelerationContext.EstablishedCosmologicalFitAt
          physicallyFitWithoutAccelerationModel := by
      simp [StandardCandleAccelerationInferenceContext.EstablishedCosmologicalFitAt,
        StandardCandleAccelerationInferenceContext.FitSetupAt,
        StandardCandleAccelerationInferenceContext.ObservationalEvidenceSetupAt,
        StandardCandleAccelerationInferenceContext.CosmologicalModelSetupAt,
        physicallyFitWithoutAccelerationModel,
        physicallyFitWithoutAccelerationContext, physicalStandardCandleContext,
        StandardCandleAccelerationInferenceContext.modelAt]
    have outputs := calculation fit
    simpa [physicallyFitWithoutAccelerationModel,
      physicallyFitWithoutAccelerationContext, physicalStandardCandleContext,
      StandardCandleAccelerationInferenceContext.modelAt] using outputs.1

inductive DirectStandardCandleIndex where
  | description
  | sample
  | calibration
  | observation
  | modelFamily
  | referenceModel
  | fit
  | systematicAssessment
  | accelerationInterpretation
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectStandardCandleIndex :
    DirectStandardCandleIndex ->
      StandardCandleAccelerationInferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => { routeActiveModel with description := true }
  | .sample => { routeActiveModel with sample := true }
  | .calibration => { routeActiveModel with calibration := true }
  | .observation => { routeActiveModel with observation := true }
  | .modelFamily => { routeActiveModel with modelFamily := true }
  | .referenceModel => { routeActiveModel with referenceModel := false }
  | .fit => { routeActiveModel with fit := true }
  | .systematicAssessment =>
      { routeActiveModel with systematicAssessment := true }
  | .accelerationInterpretation =>
      { routeActiveModel with accelerationInterpretation := true }
  | .regime => { routeActiveModel with regime := true }

inductive DirectStandardCandleRelation where
  | descriptionValidity
  | sampleSelection
  | calibrationApplication
  | magnitudeRedshiftConstruction
  | evidenceAccessibility
  | evidenceOccurrence
  | modelFamilyValidity
  | referenceModelSelection
  | referenceNonacceleration
  | modelFamilyFit
  | modelFamilySupport
  | referenceDisfavor
  | preferredFitRegion
  | fitRegionAcceleration
  | evidenceAcceleration
  | identifiedSystematics
  | assessedRobustness
  | openAlternatives
deriving DecidableEq, Repr

def modelWithChangedDirectStandardCandleRelation :
    DirectStandardCandleRelation ->
      StandardCandleAccelerationInferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .descriptionValidity =>
      { routeActiveModel with descriptionValidAt := fun _ _ => False }
  | .sampleSelection =>
      { routeActiveModel with sampleSelectedAt := fun _ _ => False }
  | .calibrationApplication =>
      { routeActiveModel with
          standardCandleCalibrationAppliedAt := fun _ _ _ => False }
  | .magnitudeRedshiftConstruction =>
      { routeActiveModel with
          magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => False }
  | .evidenceAccessibility =>
      { routeActiveModel with evidenceAccessibleAt := fun _ _ => False }
  | .evidenceOccurrence =>
      { routeActiveModel with evidenceObtainsAt := fun _ _ => False }
  | .modelFamilyValidity =>
      { routeActiveModel with modelFamilyValidAt := fun _ _ => False }
  | .referenceModelSelection =>
      { routeActiveModel with
          referenceModelSelectedAt := fun _ _ _ => False }
  | .referenceNonacceleration =>
      { routeActiveModel with
          referenceModelNonacceleratingAt := fun _ _ _ => False }
  | .modelFamilyFit =>
      { routeActiveModel with
          modelFamilyFitCalculatedAt := fun _ _ _ _ => False }
  | .modelFamilySupport =>
      { routeActiveModel with
          evidenceSupportsModelFamilyAt := fun _ _ _ => False }
  | .referenceDisfavor =>
      { routeActiveModel with
          referenceModelDisfavoredAt := fun _ _ _ => False }
  | .preferredFitRegion =>
      { routeActiveModel with
          preferredFitRegionCalculatedAt := fun _ _ _ => False }
  | .fitRegionAcceleration =>
      { routeActiveModel with
          fitRegionSupportsAccelerationAt := fun _ _ _ _ => False }
  | .evidenceAcceleration =>
      { routeActiveModel with
          evidenceIndicatesAccelerationAt := fun _ _ _ => False }
  | .identifiedSystematics =>
      { routeActiveModel with
          identifiedSystematicsAssessedAt := fun _ _ _ _ => False }
  | .assessedRobustness =>
      { routeActiveModel with
          resultRobustToAssessedSystematicsAt := fun _ _ _ => False }
  | .openAlternatives =>
      { routeActiveModel with
          unquantifiedAlternativesRemainAt := fun _ _ => False }

theorem all_ten_selected_standard_candle_indices_change_route_used_semantics :
    forall index : DirectStandardCandleIndex,
      ¬(modelWithChangedDirectStandardCandleIndex index
        |>.NonvacuousStandardCandleAccelerationInferenceAt) := by
  intro index
  cases index <;>
    simp [modelWithChangedDirectStandardCandleIndex,
      StandardCandleAccelerationInferenceModel.NonvacuousStandardCandleAccelerationInferenceAt,
      StandardCandleAccelerationInferenceModel.DirectObservationalEvidenceSetupAt,
      StandardCandleAccelerationInferenceModel.DirectCosmologicalModelSetupAt,
      StandardCandleAccelerationInferenceModel.DirectCosmologicalFitOutputsAt,
      StandardCandleAccelerationInferenceModel.DirectAccelerationInterpretationOutputsAt,
      StandardCandleAccelerationInferenceModel.DirectQualifiedRobustnessOutputsAt,
      routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]

theorem all_eighteen_standard_candle_relations_change_route_used_semantics :
    forall relation : DirectStandardCandleRelation,
      ¬(modelWithChangedDirectStandardCandleRelation relation
        |>.NonvacuousStandardCandleAccelerationInferenceAt) := by
  intro relation
  cases relation <;>
    simp [modelWithChangedDirectStandardCandleRelation,
      StandardCandleAccelerationInferenceModel.NonvacuousStandardCandleAccelerationInferenceAt,
      StandardCandleAccelerationInferenceModel.DirectObservationalEvidenceSetupAt,
      StandardCandleAccelerationInferenceModel.DirectCosmologicalModelSetupAt,
      StandardCandleAccelerationInferenceModel.DirectCosmologicalFitOutputsAt,
      StandardCandleAccelerationInferenceModel.DirectAccelerationInterpretationOutputsAt,
      StandardCandleAccelerationInferenceModel.DirectQualifiedRobustnessOutputsAt,
      routeActiveModel, routeActiveContext,
      StandardCandleAccelerationInferenceContext.modelAt]

def selectionContext :
    StandardCandleAccelerationInferenceContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSample := false
  selectedCalibration := false
  selectedObservation := false
  selectedModelFamily := false
  selectedReferenceModel := false
  selectedFit := false
  selectedSystematicAssessment := false
  selectedAccelerationInterpretation := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => False
  sampleSelectedAt := fun _ _ => False
  standardCandleCalibrationAppliedAt := fun _ _ _ => False
  magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => False
  evidenceAccessibleAt := fun _ _ => False
  evidenceObtainsAt := fun _ _ => False
  modelFamilyValidAt := fun _ _ => False
  referenceModelSelectedAt := fun _ _ _ => False
  referenceModelNonacceleratingAt := fun _ _ _ => False
  modelFamilyFitCalculatedAt := fun _ _ _ _ => False
  evidenceSupportsModelFamilyAt := fun _ _ _ => False
  referenceModelDisfavoredAt := fun _ _ _ => False
  preferredFitRegionCalculatedAt := fun _ _ _ => False
  fitRegionSupportsAccelerationAt := fun _ _ _ _ => False
  evidenceIndicatesAccelerationAt := fun _ _ _ => False
  identifiedSystematicsAssessedAt := fun _ _ _ _ => False
  resultRobustToAssessedSystematicsAt := fun _ _ _ => False
  unquantifiedAlternativesRemainAt := fun _ _ => False

def selectionModel := selectionContext.modelAt

inductive SelectedIndex where
  | description
  | sample
  | calibration
  | observation
  | modelFamily
  | referenceModel
  | fit
  | systematicAssessment
  | accelerationInterpretation
  | regime
deriving DecidableEq, Repr

def mutateSelectedIndex : SelectedIndex ->
    StandardCandleAccelerationInferenceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => { selectionModel with description := true }
  | .sample => { selectionModel with sample := true }
  | .calibration => { selectionModel with calibration := true }
  | .observation => { selectionModel with observation := true }
  | .modelFamily => { selectionModel with modelFamily := true }
  | .referenceModel => { selectionModel with referenceModel := true }
  | .fit => { selectionModel with fit := true }
  | .systematicAssessment =>
      { selectionModel with systematicAssessment := true }
  | .accelerationInterpretation =>
      { selectionModel with accelerationInterpretation := true }
  | .regime => { selectionModel with regime := true }

def selectedIndexValue
    (index : SelectedIndex)
    (model :
      StandardCandleAccelerationInferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool) : Bool :=
  match index with
  | .description => model.description
  | .sample => model.sample
  | .calibration => model.calibration
  | .observation => model.observation
  | .modelFamily => model.modelFamily
  | .referenceModel => model.referenceModel
  | .fit => model.fit
  | .systematicAssessment => model.systematicAssessment
  | .accelerationInterpretation => model.accelerationInterpretation
  | .regime => model.regime

theorem selected_standard_candle_indices_are_distinct
    (index : SelectedIndex) :
    ¬selectionContext.SelectedStandardCandleSemanticsAt
      (mutateSelectedIndex index) := by
  intro selected
  change mutateSelectedIndex index = selectionModel at selected
  have sameValue := congrArg (selectedIndexValue index) selected
  cases index <;>
    simp [mutateSelectedIndex, selectedIndexValue, selectionModel,
      selectionContext,
      StandardCandleAccelerationInferenceContext.modelAt] at sameValue

inductive RelationFamily where
  | descriptionValidAt
  | sampleSelectedAt
  | standardCandleCalibrationAppliedAt
  | magnitudeRedshiftDataConstructedAt
  | evidenceAccessibleAt
  | evidenceObtainsAt
  | modelFamilyValidAt
  | referenceModelSelectedAt
  | referenceModelNonacceleratingAt
  | modelFamilyFitCalculatedAt
  | evidenceSupportsModelFamilyAt
  | referenceModelDisfavoredAt
  | preferredFitRegionCalculatedAt
  | fitRegionSupportsAccelerationAt
  | evidenceIndicatesAccelerationAt
  | identifiedSystematicsAssessedAt
  | resultRobustToAssessedSystematicsAt
  | unquantifiedAlternativesRemainAt
deriving DecidableEq, Repr

def mutateRelation : RelationFamily ->
    StandardCandleAccelerationInferenceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .descriptionValidAt =>
      { selectionModel with descriptionValidAt := fun _ _ => True }
  | .sampleSelectedAt =>
      { selectionModel with sampleSelectedAt := fun _ _ => True }
  | .standardCandleCalibrationAppliedAt =>
      { selectionModel with
          standardCandleCalibrationAppliedAt := fun _ _ _ => True }
  | .magnitudeRedshiftDataConstructedAt =>
      { selectionModel with
          magnitudeRedshiftDataConstructedAt := fun _ _ _ _ => True }
  | .evidenceAccessibleAt =>
      { selectionModel with evidenceAccessibleAt := fun _ _ => True }
  | .evidenceObtainsAt =>
      { selectionModel with evidenceObtainsAt := fun _ _ => True }
  | .modelFamilyValidAt =>
      { selectionModel with modelFamilyValidAt := fun _ _ => True }
  | .referenceModelSelectedAt =>
      { selectionModel with referenceModelSelectedAt := fun _ _ _ => True }
  | .referenceModelNonacceleratingAt =>
      { selectionModel with
          referenceModelNonacceleratingAt := fun _ _ _ => True }
  | .modelFamilyFitCalculatedAt =>
      { selectionModel with
          modelFamilyFitCalculatedAt := fun _ _ _ _ => True }
  | .evidenceSupportsModelFamilyAt =>
      { selectionModel with
          evidenceSupportsModelFamilyAt := fun _ _ _ => True }
  | .referenceModelDisfavoredAt =>
      { selectionModel with
          referenceModelDisfavoredAt := fun _ _ _ => True }
  | .preferredFitRegionCalculatedAt =>
      { selectionModel with
          preferredFitRegionCalculatedAt := fun _ _ _ => True }
  | .fitRegionSupportsAccelerationAt =>
      { selectionModel with
          fitRegionSupportsAccelerationAt := fun _ _ _ _ => True }
  | .evidenceIndicatesAccelerationAt =>
      { selectionModel with
          evidenceIndicatesAccelerationAt := fun _ _ _ => True }
  | .identifiedSystematicsAssessedAt =>
      { selectionModel with
          identifiedSystematicsAssessedAt := fun _ _ _ _ => True }
  | .resultRobustToAssessedSystematicsAt =>
      { selectionModel with
          resultRobustToAssessedSystematicsAt := fun _ _ _ => True }
  | .unquantifiedAlternativesRemainAt =>
      { selectionModel with
          unquantifiedAlternativesRemainAt := fun _ _ => True }

def relationWitness
    (relation : RelationFamily)
    (model :
      StandardCandleAccelerationInferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool) : Prop :=
  match relation with
  | .descriptionValidAt => model.descriptionValidAt false false
  | .sampleSelectedAt => model.sampleSelectedAt false false
  | .standardCandleCalibrationAppliedAt =>
      model.standardCandleCalibrationAppliedAt false false false
  | .magnitudeRedshiftDataConstructedAt =>
      model.magnitudeRedshiftDataConstructedAt false false false false
  | .evidenceAccessibleAt => model.evidenceAccessibleAt false false
  | .evidenceObtainsAt => model.evidenceObtainsAt false false
  | .modelFamilyValidAt => model.modelFamilyValidAt false false
  | .referenceModelSelectedAt =>
      model.referenceModelSelectedAt false false false
  | .referenceModelNonacceleratingAt =>
      model.referenceModelNonacceleratingAt false false false
  | .modelFamilyFitCalculatedAt =>
      model.modelFamilyFitCalculatedAt false false false false
  | .evidenceSupportsModelFamilyAt =>
      model.evidenceSupportsModelFamilyAt false false false
  | .referenceModelDisfavoredAt =>
      model.referenceModelDisfavoredAt false false false
  | .preferredFitRegionCalculatedAt =>
      model.preferredFitRegionCalculatedAt false false false
  | .fitRegionSupportsAccelerationAt =>
      model.fitRegionSupportsAccelerationAt false false false false
  | .evidenceIndicatesAccelerationAt =>
      model.evidenceIndicatesAccelerationAt false false false
  | .identifiedSystematicsAssessedAt =>
      model.identifiedSystematicsAssessedAt false false false false
  | .resultRobustToAssessedSystematicsAt =>
      model.resultRobustToAssessedSystematicsAt false false false
  | .unquantifiedAlternativesRemainAt =>
      model.unquantifiedAlternativesRemainAt false false

theorem selected_standard_candle_relations_are_not_semantically_inert
    (relation : RelationFamily) :
    ¬selectionContext.SelectedStandardCandleSemanticsAt
      (mutateRelation relation) := by
  have mutatedHolds : relationWitness relation (mutateRelation relation) := by
    cases relation <;>
      simp [relationWitness, mutateRelation, selectionModel, selectionContext,
        StandardCandleAccelerationInferenceContext.modelAt]
  have baseFails : ¬relationWitness relation selectionModel := by
    cases relation <;>
      simp [relationWitness, selectionModel, selectionContext,
        StandardCandleAccelerationInferenceContext.modelAt]
  intro selected
  change mutateRelation relation = selectionModel at selected
  rw [selected] at mutatedHolds
  exact baseFails mutatedHolds

theorem selected_standard_candle_model_retains_every_component :
    (forall index,
      ¬selectionContext.SelectedStandardCandleSemanticsAt
        (mutateSelectedIndex index)) ∧
      (forall relation,
        ¬selectionContext.SelectedStandardCandleSemanticsAt
          (mutateRelation relation)) :=
  ⟨selected_standard_candle_indices_are_distinct,
    selected_standard_candle_relations_are_not_semantically_inert⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalStandardCandleSource where
  | riess1998
  | perlmutter1999
deriving DecidableEq, Repr

inductive PhysicalStandardCandleDerivation where
  | mlcsAndTemplateDistanceLikelihood
  | stretchCorrectedFitSequenceAndSystematicRefits
deriving DecidableEq, Repr

inductive PhysicalStandardCandleBranch where
  | riessDiscoveryAndSpectroscopicSelection
  | riessDistanceModulusAndWeightedLikelihood
  | riessMethodDependentFlatFits
  | riessConditionalAccelerationAndAge
  | riessResidualSystematicScope
  | perlmutterHighLowRedshiftSamples
  | perlmutterCrossTeamQualifiedComparison
  | perlmutterInclusiveAndPrimaryFitCuts
  | perlmutterJointConstraintAndFlatFit
  | perlmutterIdentifiedSystematicBudget
  | perlmutterUnquantifiedAlternatives
deriving DecidableEq, Repr

inductive PhysicalStandardCandleScopeClaim where
  | riessSpectroscopicallyQualifiedAcceleration
  | riessDistinctConditionalMethodFits
  | perlmutterPrimaryFitCAcceleration
  | perlmutterIdentifiedSystematicRobustness
  | greyDustAlternative
  | supernovaPopulationEvolutionAlternative
  | finiteSamplesProveAllSupernovaeAreStandardCandles
  | flatnessDerivedFromSupernovaDataAlone
  | quotedConfidenceIndependentOfPriorsAndCuts
  | identifiedErrorBudgetEliminatesUnknownSystematics
  | riessAndPerlmutterDataAreStatisticallyIndependent
  | cosmologicalConstantUniquelyIdentifiedAsPhysicalCause
  | accelerationProvenInEveryCosmologicalModel
  | variationalAgeEstimateIsAnExactCosmicAge
deriving DecidableEq, Repr

/-- Historical numerical and logical source data, with no stored proof fields. -/
structure PhysicalStandardCandleSourceReadout where
  source : PhysicalStandardCandleSource
  derivation : PhysicalStandardCandleDerivation
  branch : PhysicalStandardCandleBranch
  model :
    StandardCandleAccelerationInferenceModel
      CandleDescription CandleSample CandleCalibration CandleObservation
        CandleCosmology CandleFit CandleSystematics CandleInterpretation
          CandleRegime
  newlyReportedHighRedshiftCount : Nat
  highRedshiftSampleCount : Nat
  lowRedshiftSampleCount : Nat
  sharedHighRedshiftEventCount : Nat
  spectroscopicallyConfirmedCount : Nat
  excludedUnclassifiedCount : Nat
  inclusiveFitCount : Nat
  intermediateFitCount : Nat
  primaryFitCount : Nat
  excludedResidualOutlierCount : Nat
  excludedStretchOutlierCount : Nat
  excludedReddenedCount : Nat
  minimumRedshiftValue : Real
  maximumRedshiftValue : Real
  excludedRedshiftValue : Real
  luminosityDistanceMegaparsecValue : Real
  decimalLogLuminosityDistanceValue : Real
  predictedDistanceModulusValue : Real
  observedDistanceModulusValue : Real
  distanceResidualValue : Real
  observationalVarianceValue : Real
  peculiarVelocityVarianceValue : Real
  weightedResidualContributionValue : Real
  matterDensityValue : Real
  vacuumDensityValue : Real
  curvatureDensityValue : Real
  alternateMatterDensityValue : Real
  alternateVacuumDensityValue : Real
  primaryMethodUncertaintyValue : Real
  alternateMethodUncertaintyValue : Real
  accelerationParameterValue : Real
  primaryAccelerationSignificanceValue : Real
  alternateAccelerationSignificanceValue : Real
  primaryVacuumSignificanceValue : Real
  alternateVacuumSignificanceValue : Real
  ageEstimateGigayearsValue : Real
  ageUncertaintyGigayearsValue : Real
  positiveVacuumProbabilityValue : Real
  fitChiSquaredValue : Real
  fitDegreesOfFreedomValue : Nat
  statisticalUpperUncertaintyValue : Real
  statisticalLowerUncertaintyValue : Real
  systematicUpperUncertaintyValue : Real
  systematicLowerUncertaintyValue : Real
  reddeningDustBoundValue : Real
  selectionBiasBoundValue : Real
  kCorrectionBoundValue : Real
  identifiedEvolutionBoundValue : Real
  identifiedSystematicTotalValue : Real
  jointConstraintCentralValue : Real
  jointConstraintToleranceValue : Real
  typeIaClassificationRequired : Bool
  unclassifiedHighRedshiftObjectExcluded : Bool
  distinctLightCurveMethodsRetained : Bool
  positiveVarianceRequired : Bool
  nonnegativeMatterPriorApplied : Bool
  flatUniversePriorApplied : Bool
  modelFamilyScopeRetained : Bool
  finiteSampleUncertaintyRetained : Bool
  separateHighRedshiftSearchAndAnalysisRetained : Bool
  sharedLowRedshiftCalibrationSampleRetained : Bool
  crossTeamStatisticalIndependenceEstablished : Bool
  stretchLuminosityCorrectionApplied : Bool
  primaryFitCutsRetained : Bool
  identifiedSystematicsAssessed : Bool
  unknownGreyDustAlternativeOpen : Bool
  unknownLuminosityEvolutionAlternativeOpen : Bool
  statisticalConfidenceDeclaredUnconditional : Bool
  flatnessEstablishedBySupernovaDataAlone : Bool
  cosmologicalConstantUniquelyEstablished : Bool
  allUnknownSystematicsExcluded : Bool

def PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .riess1998 ∧
    readout.derivation = .mlcsAndTemplateDistanceLikelihood ∧
      readout.branch = .riessDiscoveryAndSpectroscopicSelection ∧
        readout.model = physicalStandardCandleModel ∧
          readout.newlyReportedHighRedshiftCount = 10 ∧
            readout.highRedshiftSampleCount = 16 ∧
              readout.lowRedshiftSampleCount = 34 ∧
                readout.spectroscopicallyConfirmedCount = 15 ∧
                  readout.excludedUnclassifiedCount = 1 ∧
                    readout.minimumRedshiftValue = 16 / 100 ∧
                      readout.maximumRedshiftValue = 62 / 100 ∧
                        readout.excludedRedshiftValue = 97 / 100 ∧
                          readout.maximumRedshiftValue <
                              readout.excludedRedshiftValue ∧
                            readout.typeIaClassificationRequired = true ∧
                              readout.unclassifiedHighRedshiftObjectExcluded = true

def PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .riess1998 ∧
    readout.derivation = .mlcsAndTemplateDistanceLikelihood ∧
      readout.branch = .riessDistanceModulusAndWeightedLikelihood ∧
        readout.model = physicalStandardCandleModel ∧
          0 < readout.luminosityDistanceMegaparsecValue ∧
            readout.decimalLogLuminosityDistanceValue =
              StandardCandleCalibration.decimalLog readout.luminosityDistanceMegaparsecValue ∧
            readout.predictedDistanceModulusValue =
                5 * readout.decimalLogLuminosityDistanceValue + 25 ∧
              readout.distanceResidualValue =
                  readout.predictedDistanceModulusValue -
                    readout.observedDistanceModulusValue ∧
                0 < readout.observationalVarianceValue ∧
                  0 < readout.peculiarVelocityVarianceValue ∧
                    readout.weightedResidualContributionValue =
                        readout.distanceResidualValue ^ 2 /
                          (readout.observationalVarianceValue +
                            readout.peculiarVelocityVarianceValue) ∧
                      readout.positiveVarianceRequired = true

def PhysicalRiessMethodDependentFlatFitsAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .riess1998 ∧
    readout.derivation = .mlcsAndTemplateDistanceLikelihood ∧
      readout.branch = .riessMethodDependentFlatFits ∧
        readout.model = physicalStandardCandleModel ∧
          readout.matterDensityValue = 32 / 100 ∧
            readout.vacuumDensityValue = 68 / 100 ∧
              readout.alternateMatterDensityValue = 16 / 100 ∧
                readout.alternateVacuumDensityValue = 84 / 100 ∧
                  readout.matterDensityValue + readout.vacuumDensityValue = 1 ∧
                    readout.alternateMatterDensityValue +
                        readout.alternateVacuumDensityValue = 1 ∧
                      readout.primaryMethodUncertaintyValue = 10 / 100 ∧
                        readout.alternateMethodUncertaintyValue = 9 / 100 ∧
                          readout.vacuumDensityValue ≠
                              readout.alternateVacuumDensityValue ∧
                            readout.distinctLightCurveMethodsRetained = true ∧
                              readout.flatUniversePriorApplied = true ∧
                                readout.nonnegativeMatterPriorApplied = true ∧
                                  readout.flatnessEstablishedBySupernovaDataAlone =
                                    false

def PhysicalRiessConditionalAccelerationAndAgeAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .riess1998 ∧
    readout.derivation = .mlcsAndTemplateDistanceLikelihood ∧
      readout.branch = .riessConditionalAccelerationAndAge ∧
        readout.model = physicalStandardCandleModel ∧
          readout.accelerationParameterValue =
              readout.matterDensityValue / 2 - readout.vacuumDensityValue ∧
            readout.accelerationParameterValue < 0 ∧
              readout.primaryAccelerationSignificanceValue = 28 / 10 ∧
                readout.alternateAccelerationSignificanceValue = 39 / 10 ∧
                  readout.primaryVacuumSignificanceValue = 3 ∧
                    readout.alternateVacuumSignificanceValue = 4 ∧
                      readout.ageEstimateGigayearsValue = 142 / 10 ∧
                        readout.ageUncertaintyGigayearsValue = 15 / 10 ∧
                          readout.modelFamilyScopeRetained = true ∧
                            readout.finiteSampleUncertaintyRetained = true ∧
                              readout.statisticalConfidenceDeclaredUnconditional =
                                false

def PhysicalRiessResidualSystematicScopeAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .riess1998 ∧
    readout.derivation = .mlcsAndTemplateDistanceLikelihood ∧
      readout.branch = .riessResidualSystematicScope ∧
        readout.model = physicalStandardCandleModel ∧
          readout.identifiedSystematicsAssessed = true ∧
            readout.unknownGreyDustAlternativeOpen = true ∧
              readout.unknownLuminosityEvolutionAlternativeOpen = true ∧
                readout.allUnknownSystematicsExcluded = false ∧
                  readout.cosmologicalConstantUniquelyEstablished = false

def PhysicalPerlmutterHighLowRedshiftSamplesAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterHighLowRedshiftSamples ∧
        readout.model = physicalStandardCandleModel ∧
          readout.highRedshiftSampleCount = 42 ∧
            readout.lowRedshiftSampleCount = 18 ∧
              readout.inclusiveFitCount = 60 ∧
                readout.highRedshiftSampleCount +
                    readout.lowRedshiftSampleCount =
                  readout.inclusiveFitCount ∧
                  readout.minimumRedshiftValue = 18 / 100 ∧
                    readout.maximumRedshiftValue = 83 / 100 ∧
                      readout.stretchLuminosityCorrectionApplied = true

def PhysicalPerlmutterCrossTeamQualifiedComparisonAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterCrossTeamQualifiedComparison ∧
        readout.model = physicalStandardCandleModel ∧
          readout.sharedHighRedshiftEventCount = 2 ∧
            readout.separateHighRedshiftSearchAndAnalysisRetained = true ∧
              readout.sharedLowRedshiftCalibrationSampleRetained = true ∧
                readout.crossTeamStatisticalIndependenceEstablished = false

def PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterInclusiveAndPrimaryFitCuts ∧
        readout.model = physicalStandardCandleModel ∧
          readout.inclusiveFitCount = 60 ∧
            readout.intermediateFitCount = 56 ∧
              readout.primaryFitCount = 54 ∧
                readout.excludedResidualOutlierCount = 2 ∧
                  readout.excludedStretchOutlierCount = 2 ∧
                    readout.excludedReddenedCount = 2 ∧
                      readout.intermediateFitCount +
                          readout.excludedResidualOutlierCount +
                            readout.excludedStretchOutlierCount =
                        readout.inclusiveFitCount ∧
                        readout.primaryFitCount +
                            readout.excludedReddenedCount =
                          readout.intermediateFitCount ∧
                          readout.fitChiSquaredValue = 56 ∧
                            readout.fitDegreesOfFreedomValue = 50 ∧
                              readout.primaryFitCutsRetained = true

def PhysicalPerlmutterJointConstraintAndFlatFitAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterJointConstraintAndFlatFit ∧
        readout.model = physicalStandardCandleModel ∧
          readout.matterDensityValue = 28 / 100 ∧
            readout.vacuumDensityValue = 72 / 100 ∧
              readout.matterDensityValue + readout.vacuumDensityValue = 1 ∧
                readout.jointConstraintCentralValue = -(2 / 10) ∧
                  readout.jointConstraintToleranceValue = 1 / 10 ∧
                    |(8 / 10) * readout.matterDensityValue -
                          (6 / 10) * readout.vacuumDensityValue -
                            readout.jointConstraintCentralValue| <
                        readout.jointConstraintToleranceValue ∧
                      readout.statisticalUpperUncertaintyValue = 9 / 100 ∧
                        readout.statisticalLowerUncertaintyValue = 8 / 100 ∧
                          readout.systematicUpperUncertaintyValue = 5 / 100 ∧
                            readout.systematicLowerUncertaintyValue = 4 / 100 ∧
                              readout.flatUniversePriorApplied = true ∧
                                readout.finiteSampleUncertaintyRetained = true ∧
                                  readout.flatnessEstablishedBySupernovaDataAlone =
                                    false

def PhysicalPerlmutterIdentifiedSystematicBudgetAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterIdentifiedSystematicBudget ∧
        readout.model = physicalStandardCandleModel ∧
          readout.reddeningDustBoundValue = 3 / 100 ∧
            readout.selectionBiasBoundValue = 4 / 100 ∧
              readout.kCorrectionBoundValue = 25 / 1000 ∧
                readout.identifiedEvolutionBoundValue = 1 / 100 ∧
                  readout.identifiedSystematicTotalValue = 5 / 100 ∧
                    readout.positiveVacuumProbabilityValue = 9979 / 10000 ∧
                      99 / 100 < readout.positiveVacuumProbabilityValue ∧
                        readout.positiveVacuumProbabilityValue < 1 ∧
                          readout.identifiedSystematicsAssessed = true ∧
                            readout.statisticalConfidenceDeclaredUnconditional =
                              false

def PhysicalPerlmutterUnquantifiedAlternativesAt
    (readout : PhysicalStandardCandleSourceReadout) : Prop :=
  readout.source = .perlmutter1999 ∧
    readout.derivation = .stretchCorrectedFitSequenceAndSystematicRefits ∧
      readout.branch = .perlmutterUnquantifiedAlternatives ∧
        readout.model = physicalStandardCandleModel ∧
          0 < readout.identifiedSystematicTotalValue ∧
            readout.identifiedSystematicsAssessed = true ∧
              readout.unknownGreyDustAlternativeOpen = true ∧
                readout.unknownLuminosityEvolutionAlternativeOpen = true ∧
                  readout.allUnknownSystematicsExcluded = false ∧
                    readout.cosmologicalConstantUniquelyEstablished = false

noncomputable def physicalRiessSpectroscopicSelectionReadout :
    PhysicalStandardCandleSourceReadout where
  source := .riess1998
  derivation := .mlcsAndTemplateDistanceLikelihood
  branch := .riessDiscoveryAndSpectroscopicSelection
  model := physicalStandardCandleModel
  newlyReportedHighRedshiftCount := 10
  highRedshiftSampleCount := 16
  lowRedshiftSampleCount := 34
  sharedHighRedshiftEventCount := 2
  spectroscopicallyConfirmedCount := 15
  excludedUnclassifiedCount := 1
  inclusiveFitCount := 60
  intermediateFitCount := 56
  primaryFitCount := 54
  excludedResidualOutlierCount := 2
  excludedStretchOutlierCount := 2
  excludedReddenedCount := 2
  minimumRedshiftValue := 16 / 100
  maximumRedshiftValue := 62 / 100
  excludedRedshiftValue := 97 / 100
  luminosityDistanceMegaparsecValue := 100
  decimalLogLuminosityDistanceValue := 2
  predictedDistanceModulusValue := 35
  observedDistanceModulusValue := 174 / 5
  distanceResidualValue := 1 / 5
  observationalVarianceValue := 3 / 100
  peculiarVelocityVarianceValue := 1 / 100
  weightedResidualContributionValue := 1
  matterDensityValue := 32 / 100
  vacuumDensityValue := 68 / 100
  curvatureDensityValue := 0
  alternateMatterDensityValue := 16 / 100
  alternateVacuumDensityValue := 84 / 100
  primaryMethodUncertaintyValue := 10 / 100
  alternateMethodUncertaintyValue := 9 / 100
  accelerationParameterValue := -(52 / 100)
  primaryAccelerationSignificanceValue := 28 / 10
  alternateAccelerationSignificanceValue := 39 / 10
  primaryVacuumSignificanceValue := 3
  alternateVacuumSignificanceValue := 4
  ageEstimateGigayearsValue := 142 / 10
  ageUncertaintyGigayearsValue := 15 / 10
  positiveVacuumProbabilityValue := 9979 / 10000
  fitChiSquaredValue := 56
  fitDegreesOfFreedomValue := 50
  statisticalUpperUncertaintyValue := 9 / 100
  statisticalLowerUncertaintyValue := 8 / 100
  systematicUpperUncertaintyValue := 5 / 100
  systematicLowerUncertaintyValue := 4 / 100
  reddeningDustBoundValue := 3 / 100
  selectionBiasBoundValue := 4 / 100
  kCorrectionBoundValue := 25 / 1000
  identifiedEvolutionBoundValue := 1 / 100
  identifiedSystematicTotalValue := 5 / 100
  jointConstraintCentralValue := -(2 / 10)
  jointConstraintToleranceValue := 1 / 10
  typeIaClassificationRequired := true
  unclassifiedHighRedshiftObjectExcluded := true
  distinctLightCurveMethodsRetained := true
  positiveVarianceRequired := true
  nonnegativeMatterPriorApplied := true
  flatUniversePriorApplied := true
  modelFamilyScopeRetained := true
  finiteSampleUncertaintyRetained := true
  separateHighRedshiftSearchAndAnalysisRetained := true
  sharedLowRedshiftCalibrationSampleRetained := true
  crossTeamStatisticalIndependenceEstablished := false
  stretchLuminosityCorrectionApplied := true
  primaryFitCutsRetained := true
  identifiedSystematicsAssessed := true
  unknownGreyDustAlternativeOpen := true
  unknownLuminosityEvolutionAlternativeOpen := true
  statisticalConfidenceDeclaredUnconditional := false
  flatnessEstablishedBySupernovaDataAlone := false
  cosmologicalConstantUniquelyEstablished := false
  allUnknownSystematicsExcluded := false

noncomputable def physicalRiessDistanceLikelihoodReadout :=
  { physicalRiessSpectroscopicSelectionReadout with
    branch := .riessDistanceModulusAndWeightedLikelihood }

noncomputable def physicalRiessDualMethodFlatFitReadout :=
  { physicalRiessSpectroscopicSelectionReadout with
    branch := .riessMethodDependentFlatFits }

noncomputable def physicalRiessConditionalAccelerationReadout :=
  { physicalRiessSpectroscopicSelectionReadout with
    branch := .riessConditionalAccelerationAndAge }

noncomputable def physicalRiessSystematicScopeReadout :=
  { physicalRiessSpectroscopicSelectionReadout with
    branch := .riessResidualSystematicScope }

noncomputable def physicalPerlmutterSampleReadout :=
  { physicalRiessSpectroscopicSelectionReadout with
    source := .perlmutter1999
    derivation := .stretchCorrectedFitSequenceAndSystematicRefits
    branch := .perlmutterHighLowRedshiftSamples
    newlyReportedHighRedshiftCount := 42
    highRedshiftSampleCount := 42
    lowRedshiftSampleCount := 18
    minimumRedshiftValue := 18 / 100
    maximumRedshiftValue := 83 / 100
    matterDensityValue := 28 / 100
    vacuumDensityValue := 72 / 100
    accelerationParameterValue := -(58 / 100)
    ageEstimateGigayearsValue := 149 / 10 }

noncomputable def physicalPerlmutterFitCutsReadout :=
  { physicalPerlmutterSampleReadout with
    branch := .perlmutterInclusiveAndPrimaryFitCuts }

noncomputable def physicalPerlmutterCrossTeamComparisonReadout :=
  { physicalPerlmutterSampleReadout with
    branch := .perlmutterCrossTeamQualifiedComparison }

noncomputable def physicalPerlmutterFlatFitReadout :=
  { physicalPerlmutterSampleReadout with
    branch := .perlmutterJointConstraintAndFlatFit }

noncomputable def physicalPerlmutterSystematicBudgetReadout :=
  { physicalPerlmutterSampleReadout with
    branch := .perlmutterIdentifiedSystematicBudget }

noncomputable def physicalPerlmutterOpenAlternativesReadout :=
  { physicalPerlmutterSampleReadout with
    branch := .perlmutterUnquantifiedAlternatives }

noncomputable def physicalRiessHighRedshiftSampleCollapsedControl :=
  { physicalRiessSpectroscopicSelectionReadout with
    highRedshiftSampleCount := 15 }

noncomputable def physicalRiessUnclassifiedObjectIncludedControl :=
  { physicalRiessSpectroscopicSelectionReadout with
    unclassifiedHighRedshiftObjectExcluded := false }

noncomputable def physicalRiessSpectroscopicClassificationErasedControl :=
  { physicalRiessSpectroscopicSelectionReadout with
    typeIaClassificationRequired := false }

noncomputable def physicalRiessDistanceModulusOffsetErasedControl :=
  { physicalRiessDistanceLikelihoodReadout with
    predictedDistanceModulusValue := 10 }

noncomputable def physicalRiessPeculiarVelocityVarianceErasedControl :=
  { physicalRiessDistanceLikelihoodReadout with
    peculiarVelocityVarianceValue := 0 }

noncomputable def physicalRiessWeightedResidualChangedControl :=
  { physicalRiessDistanceLikelihoodReadout with
    weightedResidualContributionValue := 2 }

noncomputable def physicalRiessLightCurveMethodsConflatedControl :=
  { physicalRiessDualMethodFlatFitReadout with
    alternateVacuumDensityValue := 68 / 100 }

noncomputable def physicalRiessFlatPriorErasedControl :=
  { physicalRiessDualMethodFlatFitReadout with
    flatUniversePriorApplied := false }

noncomputable def physicalRiessMethodUncertaintyErasedControl :=
  { physicalRiessDualMethodFlatFitReadout with
    primaryMethodUncertaintyValue := 0 }

noncomputable def physicalRiessAccelerationSignReversedControl :=
  { physicalRiessConditionalAccelerationReadout with
    accelerationParameterValue := 52 / 100 }

noncomputable def physicalRiessConfidenceDeclaredUnconditionalControl :=
  { physicalRiessConditionalAccelerationReadout with
    statisticalConfidenceDeclaredUnconditional := true }

noncomputable def physicalRiessAgeUncertaintyErasedControl :=
  { physicalRiessConditionalAccelerationReadout with
    ageUncertaintyGigayearsValue := 0 }

noncomputable def physicalRiessGreyDustEliminatedControl :=
  { physicalRiessSystematicScopeReadout with
    unknownGreyDustAlternativeOpen := false }

noncomputable def physicalPerlmutterSamplesInterchangedControl :=
  { physicalPerlmutterSampleReadout with
    highRedshiftSampleCount := 18
    lowRedshiftSampleCount := 42 }

noncomputable def physicalPerlmutterStretchCorrectionErasedControl :=
  { physicalPerlmutterSampleReadout with
    stretchLuminosityCorrectionApplied := false }

noncomputable def physicalPerlmutterSharedLowRedshiftSampleErasedControl :=
  { physicalPerlmutterCrossTeamComparisonReadout with
    sharedLowRedshiftCalibrationSampleRetained := false }

noncomputable def physicalPerlmutterSharedHighRedshiftEventsErasedControl :=
  { physicalPerlmutterCrossTeamComparisonReadout with
    sharedHighRedshiftEventCount := 0 }

noncomputable def physicalPerlmutterCrossTeamIndependenceClaimedControl :=
  { physicalPerlmutterCrossTeamComparisonReadout with
    crossTeamStatisticalIndependenceEstablished := true }

noncomputable def physicalPerlmutterFitCIdentifiedWithInclusiveFitControl :=
  { physicalPerlmutterFitCutsReadout with primaryFitCount := 60 }

noncomputable def physicalPerlmutterReddenedExclusionsErasedControl :=
  { physicalPerlmutterFitCutsReadout with excludedReddenedCount := 0 }

noncomputable def physicalPerlmutterPrimaryFitSelectionErasedControl :=
  { physicalPerlmutterFitCutsReadout with primaryFitCutsRetained := false }

noncomputable def physicalPerlmutterMatterDensityChangedControl :=
  { physicalPerlmutterFlatFitReadout with matterDensityValue := 32 / 100 }

noncomputable def physicalPerlmutterStatisticalErrorErasedControl :=
  { physicalPerlmutterFlatFitReadout with
    statisticalUpperUncertaintyValue := 0 }

noncomputable def physicalPerlmutterSystematicErrorErasedControl :=
  { physicalPerlmutterFlatFitReadout with
    systematicUpperUncertaintyValue := 0 }

noncomputable def physicalPerlmutterFlatnessDeclaredDataDerivedControl :=
  { physicalPerlmutterFlatFitReadout with
    flatnessEstablishedBySupernovaDataAlone := true }

noncomputable def physicalPerlmutterReddeningBudgetErasedControl :=
  { physicalPerlmutterSystematicBudgetReadout with
    reddeningDustBoundValue := 0 }

noncomputable def physicalPerlmutterConfidencePromotedToCertaintyControl :=
  { physicalPerlmutterSystematicBudgetReadout with
    positiveVacuumProbabilityValue := 1 }

noncomputable def physicalPerlmutterGreyDustDeclaredExcludedControl :=
  { physicalPerlmutterOpenAlternativesReadout with
    unknownGreyDustAlternativeOpen := false }

noncomputable def physicalPerlmutterEvolutionDeclaredExcludedControl :=
  { physicalPerlmutterOpenAlternativesReadout with
    unknownLuminosityEvolutionAlternativeOpen := false }

noncomputable def physicalPerlmutterUnknownSystematicsDeclaredExhaustedControl :=
  { physicalPerlmutterOpenAlternativesReadout with
    allUnknownSystematicsExcluded := true }

def physicalStandardCandlePossibility :
    PossibilityStatusContext
      PhysicalStandardCandleScopeClaim PhysicalStandardCandleSource where
  consideredPossibleAt
    | .greyDustAlternative, .riess1998 => True
    | .greyDustAlternative, .perlmutter1999 => True
    | .supernovaPopulationEvolutionAlternative, .riess1998 => True
    | .supernovaPopulationEvolutionAlternative, .perlmutter1999 => True
    | .cosmologicalConstantUniquelyIdentifiedAsPhysicalCause,
        .perlmutter1999 => True
    | _, _ => False

def physicalStandardCandleEstablishment :
    EstablishmentStatusContext
      PhysicalStandardCandleScopeClaim PhysicalStandardCandleSource where
  establishedAt
    | .riessSpectroscopicallyQualifiedAcceleration, .riess1998 => True
    | .riessDistinctConditionalMethodFits, .riess1998 => True
    | .perlmutterPrimaryFitCAcceleration, .perlmutter1999 => True
    | .perlmutterIdentifiedSystematicRobustness, .perlmutter1999 => True
    | _, _ => False

theorem physical_riess_sample_retains_spectroscopic_and_unclassified_object_cuts :
    PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
        physicalRiessSpectroscopicSelectionReadout ∧
      physicalRiessSpectroscopicSelectionReadout.spectroscopicallyConfirmedCount +
          physicalRiessSpectroscopicSelectionReadout.excludedUnclassifiedCount =
        physicalRiessSpectroscopicSelectionReadout.highRedshiftSampleCount := by
  norm_num [PhysicalRiessDiscoveryAndSpectroscopicSelectionAt,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_riess_distance_modulus_retains_weighted_velocity_variance :
    PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
        physicalRiessDistanceLikelihoodReadout ∧
      physicalRiessDistanceLikelihoodReadout.weightedResidualContributionValue =
        1 := by
  norm_num [PhysicalRiessDistanceModulusAndWeightedLikelihoodAt,
    StandardCandleCalibration.Calibration.decimal_log_of_one_hundred,
    physicalRiessDistanceLikelihoodReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_riess_distinct_flat_prior_methods_retain_different_fit_values :
    PhysicalRiessMethodDependentFlatFitsAt
        physicalRiessDualMethodFlatFitReadout ∧
      physicalRiessDualMethodFlatFitReadout.vacuumDensityValue <
        physicalRiessDualMethodFlatFitReadout.alternateVacuumDensityValue := by
  norm_num [PhysicalRiessMethodDependentFlatFitsAt,
    physicalRiessDualMethodFlatFitReadout,
    physicalRiessSpectroscopicSelectionReadout]
  rfl

theorem physical_riess_acceleration_confidence_and_age_remain_conditional :
    PhysicalRiessConditionalAccelerationAndAgeAt
        physicalRiessConditionalAccelerationReadout ∧
      0 < physicalRiessConditionalAccelerationReadout.ageUncertaintyGigayearsValue ∧
        physicalRiessConditionalAccelerationReadout.primaryAccelerationSignificanceValue <
          physicalRiessConditionalAccelerationReadout.alternateAccelerationSignificanceValue := by
  norm_num [PhysicalRiessConditionalAccelerationAndAgeAt,
    physicalRiessConditionalAccelerationReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_perlmutter_samples_retain_distinct_high_and_low_redshift_counts :
    PhysicalPerlmutterHighLowRedshiftSamplesAt
        physicalPerlmutterSampleReadout ∧
      physicalPerlmutterSampleReadout.highRedshiftSampleCount >
        physicalPerlmutterSampleReadout.lowRedshiftSampleCount := by
  norm_num [PhysicalPerlmutterHighLowRedshiftSamplesAt,
    physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_perlmutter_independent_searches_share_nearby_sample_and_two_distant_events :
    PhysicalPerlmutterCrossTeamQualifiedComparisonAt
        physicalPerlmutterCrossTeamComparisonReadout ∧
      physicalPerlmutterCrossTeamComparisonReadout.sharedHighRedshiftEventCount = 2 ∧
        physicalPerlmutterCrossTeamComparisonReadout.crossTeamStatisticalIndependenceEstablished =
          false := by
  norm_num [PhysicalPerlmutterCrossTeamQualifiedComparisonAt,
    physicalPerlmutterCrossTeamComparisonReadout,
    physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_perlmutter_fit_c_preserves_inclusive_outlier_and_reddening_cuts :
    PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
        physicalPerlmutterFitCutsReadout ∧
      physicalPerlmutterFitCutsReadout.primaryFitCount <
        physicalPerlmutterFitCutsReadout.inclusiveFitCount := by
  norm_num [PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt,
    physicalPerlmutterFitCutsReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem physical_perlmutter_flat_fit_separates_statistical_and_systematic_errors :
    PhysicalPerlmutterJointConstraintAndFlatFitAt
        physicalPerlmutterFlatFitReadout ∧
      physicalPerlmutterFlatFitReadout.statisticalUpperUncertaintyValue ≠
        physicalPerlmutterFlatFitReadout.systematicUpperUncertaintyValue := by
  norm_num [PhysicalPerlmutterJointConstraintAndFlatFitAt,
    physicalPerlmutterFlatFitReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout, abs_of_pos]
  rfl

theorem physical_perlmutter_identified_budget_does_not_make_confidence_certain :
    PhysicalPerlmutterIdentifiedSystematicBudgetAt
        physicalPerlmutterSystematicBudgetReadout ∧
      physicalPerlmutterSystematicBudgetReadout.positiveVacuumProbabilityValue <
        1 := by
  norm_num [PhysicalPerlmutterIdentifiedSystematicBudgetAt,
    physicalPerlmutterSystematicBudgetReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem riess_sample_classification_exclusion_and_counts_are_independent :
    PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
        physicalRiessSpectroscopicSelectionReadout ∧
      ¬PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
          physicalRiessHighRedshiftSampleCollapsedControl ∧
        ¬PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
            physicalRiessUnclassifiedObjectIncludedControl ∧
          ¬PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
              physicalRiessSpectroscopicClassificationErasedControl := by
  norm_num [PhysicalRiessDiscoveryAndSpectroscopicSelectionAt,
    physicalRiessHighRedshiftSampleCollapsedControl,
    physicalRiessUnclassifiedObjectIncludedControl,
    physicalRiessSpectroscopicClassificationErasedControl,
    physicalRiessSpectroscopicSelectionReadout]

theorem riess_distance_modulus_residual_and_velocity_variance_are_independent :
    PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
        physicalRiessDistanceLikelihoodReadout ∧
      ¬PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
          physicalRiessDistanceModulusOffsetErasedControl ∧
        ¬PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
            physicalRiessPeculiarVelocityVarianceErasedControl ∧
          ¬PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
              physicalRiessWeightedResidualChangedControl := by
  norm_num [PhysicalRiessDistanceModulusAndWeightedLikelihoodAt,
    StandardCandleCalibration.Calibration.decimal_log_of_one_hundred,
    physicalRiessDistanceModulusOffsetErasedControl,
    physicalRiessPeculiarVelocityVarianceErasedControl,
    physicalRiessWeightedResidualChangedControl,
    physicalRiessDistanceLikelihoodReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem riess_distinct_methods_flat_prior_and_fit_uncertainty_are_independent :
    PhysicalRiessMethodDependentFlatFitsAt
        physicalRiessDualMethodFlatFitReadout ∧
      ¬PhysicalRiessMethodDependentFlatFitsAt
          physicalRiessLightCurveMethodsConflatedControl ∧
        ¬PhysicalRiessMethodDependentFlatFitsAt
            physicalRiessFlatPriorErasedControl ∧
          ¬PhysicalRiessMethodDependentFlatFitsAt
              physicalRiessMethodUncertaintyErasedControl := by
  norm_num [PhysicalRiessMethodDependentFlatFitsAt,
    physicalRiessLightCurveMethodsConflatedControl,
    physicalRiessFlatPriorErasedControl,
    physicalRiessMethodUncertaintyErasedControl,
    physicalRiessDualMethodFlatFitReadout,
    physicalRiessSpectroscopicSelectionReadout]
  rfl

theorem riess_acceleration_sign_conditional_confidence_and_age_error_are_independent :
    PhysicalRiessConditionalAccelerationAndAgeAt
        physicalRiessConditionalAccelerationReadout ∧
      ¬PhysicalRiessConditionalAccelerationAndAgeAt
          physicalRiessAccelerationSignReversedControl ∧
        ¬PhysicalRiessConditionalAccelerationAndAgeAt
            physicalRiessConfidenceDeclaredUnconditionalControl ∧
          ¬PhysicalRiessConditionalAccelerationAndAgeAt
              physicalRiessAgeUncertaintyErasedControl := by
  norm_num [PhysicalRiessConditionalAccelerationAndAgeAt,
    physicalRiessAccelerationSignReversedControl,
    physicalRiessConfidenceDeclaredUnconditionalControl,
    physicalRiessAgeUncertaintyErasedControl,
    physicalRiessConditionalAccelerationReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem perlmutter_sample_counts_and_stretch_standardization_are_independent :
    PhysicalPerlmutterHighLowRedshiftSamplesAt
        physicalPerlmutterSampleReadout ∧
      ¬PhysicalPerlmutterHighLowRedshiftSamplesAt
          physicalPerlmutterSamplesInterchangedControl ∧
        ¬PhysicalPerlmutterHighLowRedshiftSamplesAt
            physicalPerlmutterStretchCorrectionErasedControl := by
  norm_num [PhysicalPerlmutterHighLowRedshiftSamplesAt,
    physicalPerlmutterSamplesInterchangedControl,
    physicalPerlmutterStretchCorrectionErasedControl,
    physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem perlmutter_distinct_searches_shared_samples_and_independence_scope_are_independent :
    PhysicalPerlmutterCrossTeamQualifiedComparisonAt
        physicalPerlmutterCrossTeamComparisonReadout ∧
      ¬PhysicalPerlmutterCrossTeamQualifiedComparisonAt
          physicalPerlmutterSharedLowRedshiftSampleErasedControl ∧
        ¬PhysicalPerlmutterCrossTeamQualifiedComparisonAt
            physicalPerlmutterSharedHighRedshiftEventsErasedControl ∧
          ¬PhysicalPerlmutterCrossTeamQualifiedComparisonAt
              physicalPerlmutterCrossTeamIndependenceClaimedControl := by
  norm_num [PhysicalPerlmutterCrossTeamQualifiedComparisonAt,
    physicalPerlmutterSharedLowRedshiftSampleErasedControl,
    physicalPerlmutterSharedHighRedshiftEventsErasedControl,
    physicalPerlmutterCrossTeamIndependenceClaimedControl,
    physicalPerlmutterCrossTeamComparisonReadout,
    physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem perlmutter_inclusive_fit_primary_fit_and_reddening_cuts_are_independent :
    PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
        physicalPerlmutterFitCutsReadout ∧
      ¬PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
          physicalPerlmutterFitCIdentifiedWithInclusiveFitControl ∧
        ¬PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
            physicalPerlmutterReddenedExclusionsErasedControl ∧
          ¬PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
              physicalPerlmutterPrimaryFitSelectionErasedControl := by
  norm_num [PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt,
    physicalPerlmutterFitCIdentifiedWithInclusiveFitControl,
    physicalPerlmutterReddenedExclusionsErasedControl,
    physicalPerlmutterPrimaryFitSelectionErasedControl,
    physicalPerlmutterFitCutsReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem perlmutter_fit_density_error_types_and_conditional_flatness_are_independent :
    PhysicalPerlmutterJointConstraintAndFlatFitAt
        physicalPerlmutterFlatFitReadout ∧
      ¬PhysicalPerlmutterJointConstraintAndFlatFitAt
          physicalPerlmutterMatterDensityChangedControl ∧
        ¬PhysicalPerlmutterJointConstraintAndFlatFitAt
            physicalPerlmutterStatisticalErrorErasedControl ∧
          ¬PhysicalPerlmutterJointConstraintAndFlatFitAt
              physicalPerlmutterSystematicErrorErasedControl ∧
            ¬PhysicalPerlmutterJointConstraintAndFlatFitAt
                physicalPerlmutterFlatnessDeclaredDataDerivedControl := by
  norm_num [PhysicalPerlmutterJointConstraintAndFlatFitAt,
    physicalPerlmutterMatterDensityChangedControl,
    physicalPerlmutterStatisticalErrorErasedControl,
    physicalPerlmutterSystematicErrorErasedControl,
    physicalPerlmutterFlatnessDeclaredDataDerivedControl,
    physicalPerlmutterFlatFitReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout, abs_of_pos]
  rfl

theorem perlmutter_reddening_budget_and_subunit_confidence_are_independent :
    PhysicalPerlmutterIdentifiedSystematicBudgetAt
        physicalPerlmutterSystematicBudgetReadout ∧
      ¬PhysicalPerlmutterIdentifiedSystematicBudgetAt
          physicalPerlmutterReddeningBudgetErasedControl ∧
        ¬PhysicalPerlmutterIdentifiedSystematicBudgetAt
            physicalPerlmutterConfidencePromotedToCertaintyControl := by
  norm_num [PhysicalPerlmutterIdentifiedSystematicBudgetAt,
    physicalPerlmutterReddeningBudgetErasedControl,
    physicalPerlmutterConfidencePromotedToCertaintyControl,
    physicalPerlmutterSystematicBudgetReadout, physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem identified_systematic_budgets_do_not_eliminate_grey_dust_or_evolution :
    PhysicalRiessResidualSystematicScopeAt physicalRiessSystematicScopeReadout ∧
      ¬PhysicalRiessResidualSystematicScopeAt
          physicalRiessGreyDustEliminatedControl ∧
        PhysicalPerlmutterUnquantifiedAlternativesAt
            physicalPerlmutterOpenAlternativesReadout ∧
          ¬PhysicalPerlmutterUnquantifiedAlternativesAt
              physicalPerlmutterGreyDustDeclaredExcludedControl ∧
            ¬PhysicalPerlmutterUnquantifiedAlternativesAt
                physicalPerlmutterEvolutionDeclaredExcludedControl ∧
              ¬PhysicalPerlmutterUnquantifiedAlternativesAt
                  physicalPerlmutterUnknownSystematicsDeclaredExhaustedControl := by
  norm_num [PhysicalRiessResidualSystematicScopeAt,
    PhysicalPerlmutterUnquantifiedAlternativesAt,
    physicalRiessSystematicScopeReadout,
    physicalRiessGreyDustEliminatedControl,
    physicalPerlmutterOpenAlternativesReadout,
    physicalPerlmutterGreyDustDeclaredExcludedControl,
    physicalPerlmutterEvolutionDeclaredExcludedControl,
    physicalPerlmutterUnknownSystematicsDeclaredExhaustedControl,
    physicalPerlmutterSampleReadout,
    physicalRiessSpectroscopicSelectionReadout]

theorem standard_candle_source_overclaims_remain_epistemically_unestablished :
    ¬physicalStandardCandleEstablishment.establishedAt
        .finiteSamplesProveAllSupernovaeAreStandardCandles .riess1998 ∧
      ¬physicalStandardCandleEstablishment.establishedAt
          .flatnessDerivedFromSupernovaDataAlone .perlmutter1999 ∧
        ¬physicalStandardCandleEstablishment.establishedAt
            .quotedConfidenceIndependentOfPriorsAndCuts .riess1998 ∧
          ¬physicalStandardCandleEstablishment.establishedAt
              .identifiedErrorBudgetEliminatesUnknownSystematics
                .perlmutter1999 ∧
            ¬physicalStandardCandleEstablishment.establishedAt
                .accelerationProvenInEveryCosmologicalModel .riess1998 ∧
              physicalStandardCandlePossibility.TentativeAt
                physicalStandardCandleEstablishment
                  .greyDustAlternative .perlmutter1999 ∧
                physicalStandardCandlePossibility.TentativeAt
                  physicalStandardCandleEstablishment
                    .supernovaPopulationEvolutionAlternative .riess1998 ∧
                  physicalStandardCandlePossibility.TentativeAt
                    physicalStandardCandleEstablishment
                      .cosmologicalConstantUniquelyIdentifiedAsPhysicalCause
                        .perlmutter1999 ∧
                    ¬physicalStandardCandleEstablishment.establishedAt
                        .riessAndPerlmutterDataAreStatisticallyIndependent
                          .perlmutter1999 := by
  simp [physicalStandardCandlePossibility,
    physicalStandardCandleEstablishment, PossibilityStatusContext.TentativeAt]

theorem
    standard_candle_sources_distinguish_historical_samples_likelihoods_fits_uncertainties_and_scope :
    PhysicalRiessDiscoveryAndSpectroscopicSelectionAt
        physicalRiessSpectroscopicSelectionReadout ∧
      PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
          physicalRiessDistanceLikelihoodReadout ∧
        PhysicalRiessMethodDependentFlatFitsAt
            physicalRiessDualMethodFlatFitReadout ∧
          PhysicalRiessConditionalAccelerationAndAgeAt
              physicalRiessConditionalAccelerationReadout ∧
            PhysicalPerlmutterHighLowRedshiftSamplesAt
                physicalPerlmutterSampleReadout ∧
              PhysicalPerlmutterCrossTeamQualifiedComparisonAt
                  physicalPerlmutterCrossTeamComparisonReadout ∧
                PhysicalPerlmutterInclusiveAndPrimaryFitCutsAt
                    physicalPerlmutterFitCutsReadout ∧
                  PhysicalPerlmutterJointConstraintAndFlatFitAt
                      physicalPerlmutterFlatFitReadout ∧
                    PhysicalPerlmutterIdentifiedSystematicBudgetAt
                        physicalPerlmutterSystematicBudgetReadout ∧
                      PhysicalPerlmutterUnquantifiedAlternativesAt
                          physicalPerlmutterOpenAlternativesReadout ∧
                        physicalRiessSpectroscopicSelectionReadout.highRedshiftSampleCount ≠
                            physicalPerlmutterSampleReadout.highRedshiftSampleCount ∧
                          ¬physicalStandardCandleEstablishment.establishedAt
                              .identifiedErrorBudgetEliminatesUnknownSystematics
                                .perlmutter1999 := by
  refine ⟨physical_riess_sample_retains_spectroscopic_and_unclassified_object_cuts.1,
    physical_riess_distance_modulus_retains_weighted_velocity_variance.1,
    physical_riess_distinct_flat_prior_methods_retain_different_fit_values.1,
    physical_riess_acceleration_confidence_and_age_remain_conditional.1,
    physical_perlmutter_samples_retain_distinct_high_and_low_redshift_counts.1,
    physical_perlmutter_independent_searches_share_nearby_sample_and_two_distant_events.1,
    physical_perlmutter_fit_c_preserves_inclusive_outlier_and_reddening_cuts.1,
    physical_perlmutter_flat_fit_separates_statistical_and_systematic_errors.1,
    physical_perlmutter_identified_budget_does_not_make_confidence_certain.1,
    identified_systematic_budgets_do_not_eliminate_grey_dust_or_evolution.2.2.1,
    ?_, standard_candle_source_overclaims_remain_epistemically_unestablished.2.2.2.1⟩
  norm_num [physicalRiessSpectroscopicSelectionReadout,
    physicalPerlmutterSampleReadout]

end StandardCandleAccelerationInferenceCountermodels


/-!
Riess et al. 1998, author TeX 1438-1525, and Perlmutter et al. 1999,
author TeX 915-1027: detection acts on a population, standardization removes
a modeled shape dependence, and residual selection differences survive.
Finite weighted populations provide explicit realizations of this mechanism,
not a reconstruction of either survey's continuous Monte Carlo model.
-/
namespace StandardCandleSelection

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
noncomputable section

universe uEvent vEvent

def weightedMean {Event : Type uEvent} [Fintype Event]
    (weight value : Event → Real) : Real :=
  (∑ event, weight event * value event) / ∑ event, weight event

theorem a_positive_weighted_mean_preserves_an_additive_offset
    {Event : Type uEvent} [Fintype Event] (weight value : Event → Real) (offset : Real)
    (positive : 0 < ∑ event, weight event) :
    weightedMean weight (fun event => offset + value event) =
      offset + weightedMean weight value := by
  have numerator : (∑ event, weight event * (offset + value event)) =
      offset * (∑ event, weight event) + ∑ event, weight event * value event := by
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  unfold weightedMean
  rw [numerator]
  field_simp [positive.ne']

structure Population (Event : Type uEvent) where
  weight : Event → Real
  detectionEfficiency : Event → Real
  distanceModulus : Event → Real
  zeroPoint : Real
  shapeCorrection : Event → Real
  residual : Event → Real
  phaseDimming : Event → Real

def Population.peakMagnitude {Event : Type uEvent}
    (population : Population Event) (event : Event) : Real :=
  population.distanceModulus event + population.zeroPoint -
    population.shapeCorrection event + population.residual event

def Population.detectionMagnitude {Event : Type uEvent}
    (population : Population Event) (event : Event) : Real :=
  population.peakMagnitude event + population.phaseDimming event

def Population.standardizedDistance {Event : Type uEvent}
    (population : Population Event) (event : Event) : Real :=
  population.peakMagnitude event + population.shapeCorrection event - population.zeroPoint

def Population.distanceError {Event : Type uEvent}
    (population : Population Event) (event : Event) : Real :=
  population.standardizedDistance event - population.distanceModulus event

def Population.selectedWeight {Event : Type uEvent}
    (population : Population Event) (event : Event) : Real :=
  population.weight event * population.detectionEfficiency event

def Population.Admissible {Event : Type uEvent} [Fintype Event]
    (population : Population Event) : Prop :=
  (∀ event, 0 ≤ population.weight event) ∧ (∑ event, population.weight event) = 1 ∧
    (∀ event, 0 ≤ population.detectionEfficiency event ∧ population.detectionEfficiency event ≤ 1) ∧
    (∀ event, 0 ≤ population.phaseDimming event) ∧
    0 < ∑ event, population.selectedWeight event

/-- A sharp magnitude limit is one possible search law, not a universal survey model. -/
def Population.ThresholdSelectionAt {Event : Type uEvent}
    (population : Population Event) (limit : Real) : Prop :=
  ∀ event,
    (population.detectionMagnitude event ≤ limit → population.detectionEfficiency event = 1) ∧
    (limit < population.detectionMagnitude event → population.detectionEfficiency event = 0)

def Population.populationMean {Event : Type uEvent} [Fintype Event]
    (population : Population Event) (value : Event → Real) : Real :=
  weightedMean population.weight value

def Population.selectedMean {Event : Type uEvent} [Fintype Event]
    (population : Population Event) (value : Event → Real) : Real :=
  weightedMean population.selectedWeight value

def Population.selectionShift {Event : Type uEvent} [Fintype Event]
    (population : Population Event) : Real :=
  population.selectedMean population.distanceError - population.populationMean population.distanceError

theorem standardization_removes_the_shape_term_but_retains_residual_scatter
    {Event : Type uEvent} (population : Population Event) (event : Event) :
    population.standardizedDistance event = population.distanceModulus event + population.residual event ∧
      population.distanceError event = population.residual event := by
  dsimp [Population.standardizedDistance, Population.distanceError, Population.peakMagnitude]
  constructor <;> ring

theorem the_selected_distance_shift_is_a_residual_selection_shift
    {Event : Type uEvent} [Fintype Event] (population : Population Event) :
    population.selectionShift =
      population.selectedMean population.residual - population.populationMean population.residual := by
  have errors : population.distanceError = population.residual :=
    funext fun event => (standardization_removes_the_shape_term_but_retains_residual_scatter population event).2
  rw [Population.selectionShift, errors]

def NonvacuousStandardizedSelection {Event : Type uEvent} [Fintype Event]
    (population : Population Event) : Prop :=
  population.Admissible ∧
    (∀ event, population.standardizedDistance event = population.distanceModulus event + population.residual event) ∧
    population.selectionShift =
      population.selectedMean population.residual - population.populationMean population.residual

theorem admissible_detection_weights_realize_standardized_selection
    {Event : Type uEvent} [Fintype Event] (population : Population Event)
    (admissible : population.Admissible) : NonvacuousStandardizedSelection population :=
  ⟨admissible, fun event =>
    (standardization_removes_the_shape_term_but_retains_residual_scatter population event).1,
    the_selected_distance_shift_is_a_residual_selection_shift population⟩

theorem an_empty_detected_population_cannot_realize_selection
    {Event : Type uEvent} [Fintype Event] (population : Population Event)
    (empty : (∑ event, population.selectedWeight event) = 0) :
    ¬NonvacuousStandardizedSelection population := by
  intro selected
  have positive := selected.1.2.2.2.2
  rw [empty] at positive
  exact (lt_irrefl 0) positive

theorem constant_residuals_have_no_selection_shift
    {Event : Type uEvent} [Fintype Event] (population : Population Event)
    (selected : NonvacuousStandardizedSelection population)
    (offset : Real) (constant : ∀ event, population.residual event = offset) :
    population.selectionShift = 0 := by
  rw [selected.2.2]
  have pointwise : population.residual = fun _ => offset + 0 :=
    funext fun event => by simpa using constant event
  rw [pointwise]
  have total : 0 < ∑ event, population.weight event := by rw [selected.1.2.1]; norm_num
  have observed := a_positive_weighted_mean_preserves_an_additive_offset
    population.selectedWeight (fun _ => 0) offset selected.1.2.2.2.2
  have reference := a_positive_weighted_mean_preserves_an_additive_offset
    population.weight (fun _ => 0) offset total
  change weightedMean _ _ - weightedMean _ _ = 0
  rw [observed, reference]
  simp [weightedMean]

/-- Numerical expectations may also be supplied by a continuous or simulated population. -/
structure BiasComparison where
  lowPopulationMean : Real
  lowSelectedMean : Real
  highPopulationMean : Real
  highSelectedMean : Real

def BiasComparison.lowShift (comparison : BiasComparison) : Real :=
  comparison.lowSelectedMean - comparison.lowPopulationMean

def BiasComparison.highShift (comparison : BiasComparison) : Real :=
  comparison.highSelectedMean - comparison.highPopulationMean

def BiasComparison.differentialShift (comparison : BiasComparison) : Real :=
  comparison.highShift - comparison.lowShift

def BiasComparison.referenceContrast (comparison : BiasComparison) : Real :=
  comparison.highPopulationMean - comparison.lowPopulationMean

def BiasComparison.observedContrast (comparison : BiasComparison) : Real :=
  comparison.highSelectedMean - comparison.lowSelectedMean

def comparisonOf {Low : Type uEvent} {High : Type vEvent} [Fintype Low] [Fintype High]
    (low : Population Low) (high : Population High) : BiasComparison where
  lowPopulationMean := low.populationMean low.distanceError
  lowSelectedMean := low.selectedMean low.distanceError
  highPopulationMean := high.populationMean high.distanceError
  highSelectedMean := high.selectedMean high.distanceError

theorem the_observed_contrast_retains_only_the_difference_of_biases (comparison : BiasComparison) :
    comparison.observedContrast - comparison.referenceContrast = comparison.differentialShift := by
  dsimp [BiasComparison.observedContrast, BiasComparison.referenceContrast, BiasComparison.differentialShift,
    BiasComparison.lowShift, BiasComparison.highShift]
  ring

theorem equal_biases_cancel_in_the_relative_comparison
    (comparison : BiasComparison) (same : comparison.lowShift = comparison.highShift) :
    comparison.observedContrast = comparison.referenceContrast := by
  have identity := the_observed_contrast_retains_only_the_difference_of_biases comparison
  simp only [BiasComparison.differentialShift, same, sub_self] at identity
  linarith

theorem two_realized_populations_retain_the_residual_contrast
    {Low : Type uEvent} {High : Type vEvent} [Fintype Low] [Fintype High]
    (low : Population Low) (high : Population High)
    (lowSelected : NonvacuousStandardizedSelection low)
    (highSelected : NonvacuousStandardizedSelection high) :
    (comparisonOf low high).observedContrast - (comparisonOf low high).referenceContrast =
      (high.selectedMean high.residual - high.populationMean high.residual) -
        (low.selectedMean low.residual - low.populationMean low.residual) := by
  rw [the_observed_contrast_retains_only_the_difference_of_biases]
  change high.selectionShift - low.selectionShift = _
  rw [lowSelected.2.2, highSelected.2.2]

namespace Countermodels

def perfectStandardization : Population Bool where
  weight := fun _ => 1 / 2
  detectionEfficiency := fun bright => if bright then 1 else 0
  distanceModulus := fun _ => 10
  zeroPoint := 0
  shapeCorrection := fun bright => if bright then 1 else 0
  residual := fun _ => 0
  phaseDimming := fun _ => 0

theorem a_bright_tail_is_selected_despite_exact_standardization :
    NonvacuousStandardizedSelection perfectStandardization ∧
      perfectStandardization.ThresholdSelectionAt (19 / 2) ∧
      perfectStandardization.selectedMean perfectStandardization.peakMagnitude -
        perfectStandardization.populationMean perfectStandardization.peakMagnitude = -1 / 2 ∧
      perfectStandardization.selectionShift = 0 := by
  have admissible : perfectStandardization.Admissible := by
    norm_num [Population.Admissible, Population.selectedWeight, perfectStandardization, Fintype.sum_bool]
  have realized := admissible_detection_weights_realize_standardized_selection _ admissible
  refine ⟨realized, ?_, ?_, constant_residuals_have_no_selection_shift _ realized 0 (by intro event; rfl)⟩
  · intro event
    cases event <;> norm_num [Population.detectionMagnitude, Population.peakMagnitude, perfectStandardization]
  · norm_num [Population.selectedMean, Population.populationMean, weightedMean,
      Population.peakMagnitude, Population.selectedWeight, perfectStandardization, Fintype.sum_bool]

def nearby : Population (Bool × Bool) where
  weight := fun _ => 1 / 4
  detectionEfficiency := fun event => if event.2 then 1 else 0
  distanceModulus := fun _ => 10
  zeroPoint := 0
  shapeCorrection := fun event => if event.1 then 1 / 10 else 0
  residual := fun event => if event.2 then -1 / 10 else 1 / 10
  phaseDimming := fun event => if event.1 then 1 / 10 else 0

def distant : Population (Bool × Bool) :=
  { nearby with
    distanceModulus := fun _ => 20
    detectionEfficiency := fun event => if event.2 then 1 else 1 / 3 }

theorem both_brightness_selected_populations_are_realized :
    NonvacuousStandardizedSelection nearby ∧ NonvacuousStandardizedSelection distant := by
  constructor <;> apply admissible_detection_weights_realize_standardized_selection <;>
    norm_num [Population.Admissible, Population.selectedWeight, nearby, distant,
      Fintype.sum_prod_type, Fintype.sum_bool]

theorem the_detection_laws_act_on_apparent_magnitude :
    nearby.ThresholdSelectionAt 10 ∧
      (∀ first second, distant.detectionMagnitude first ≤ distant.detectionMagnitude second →
        distant.detectionEfficiency second ≤ distant.detectionEfficiency first) := by
  constructor
  · rintro ⟨shape, scatter⟩
    cases shape <;> cases scatter <;>
      norm_num [Population.detectionMagnitude, Population.peakMagnitude, nearby]
  · rintro ⟨shape1, scatter1⟩ ⟨shape2, scatter2⟩
    cases shape1 <;> cases scatter1 <;> cases shape2 <;> cases scatter2 <;>
      norm_num [Population.detectionMagnitude, Population.peakMagnitude, nearby, distant]

theorem the_entire_selected_shape_distributions_agree :
    ∀ shape : Bool,
      nearby.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2 ∧
      distant.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2 := by
  intro shape
  cases shape <;> norm_num [Population.selectedMean, weightedMean, Population.selectedWeight,
    nearby, distant, Fintype.sum_prod_type, Fintype.sum_bool]

theorem equal_shape_distributions_and_two_bright_tails_do_not_cancel_residual_bias :
    ((comparisonOf nearby distant).lowShift = -1 / 10 ∧
      (comparisonOf nearby distant).highShift = -1 / 20 ∧
      (comparisonOf nearby distant).differentialShift = 1 / 20) ∧
      (comparisonOf nearby distant).observedContrast ≠ (comparisonOf nearby distant).referenceContrast := by
  norm_num [comparisonOf, BiasComparison.lowShift, BiasComparison.highShift,
    BiasComparison.differentialShift, BiasComparison.observedContrast, BiasComparison.referenceContrast,
    Population.populationMean, Population.selectedMean, Population.distanceError,
    Population.standardizedDistance, Population.peakMagnitude, weightedMean,
    Population.selectedWeight, nearby, distant, Fintype.sum_prod_type, Fintype.sum_bool]

def commonBias : BiasComparison := ⟨0, -1 / 10, 0, -1 / 10⟩

theorem nonzero_equal_biases_do_cancel :
    commonBias.lowShift ≠ 0 ∧ commonBias.highShift ≠ 0 ∧
      commonBias.observedContrast = commonBias.referenceContrast := by
  refine ⟨by norm_num [commonBias, BiasComparison.lowShift],
    by norm_num [commonBias, BiasComparison.highShift], ?_⟩
  exact equal_biases_cancel_in_the_relative_comparison commonBias (by rfl)

def noDetections : Population Bool :=
  { perfectStandardization with detectionEfficiency := fun _ => 0 }

theorem a_totalized_empty_mean_does_not_supply_an_observed_population :
    noDetections.selectedMean noDetections.distanceError = 0 ∧
      ¬NonvacuousStandardizedSelection noDetections := by
  refine ⟨by simp [Population.selectedMean, weightedMean, Population.selectedWeight, noDetections], ?_⟩
  apply an_empty_detected_population_cannot_realize_selection
  simp [Population.selectedWeight, noDetections]

end Countermodels

end
end StandardCandleSelection


end PhysicsLogic.Framework
