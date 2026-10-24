import PhysicsLogic.Framework.StandardCandleAccelerationInference
import PhysicsLogic.Papers.RiessEtAl1998.DistancePrediction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Formal Logic of Riess et al. 1998

This module parses the original `astro-ph/9805201v1` paper
*Observational Evidence from Supernovae for an Accelerating Universe and a
Cosmological Constant*.

The empirical reductions and numerical fits are explicit proposition-valued
calculations. Lean checks how calibrated supernova observations, a scoped FRW
model family with separate nonnegative-matter and nonbouncing-domain
restrictions, statistical preference, a two-component acceleration bridge,
systematic-error assessments, and separate age/fate calculations compose.
Statistical preference is not identified with unconditional physical truth.
The source-sensitive shared adapter begins from the raw sample, distance,
likelihood, deceleration, and robustness calculations rather than an
established cosmological endpoint.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RiessEtAl1998

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe u

structure RiessTypes where
  Description : Type u
  Supernova : Type u
  Sample : Type u
  RedshiftWindow : Type u
  Spectrum : Type u
  Photometry : Type u
  Calibration : Type u
  DistanceData : Type u
  Cosmology : Type u
  Fit : Type u
  SystematicAssessment : Type u
  Interpretation : Type u
  AgeEstimate : Type u
  Fate : Type u
  Regime : Type u

inductive RiessTheory where
  | calibratedSupernovaCosmology
deriving DecidableEq, Repr

inductive RiessWorld where
  | observedSupernovaUniverse
deriving DecidableEq, Repr

/-- The paper-local route producing Riess's shared acceleration inference. -/
inductive RiessStandardCandleAccelerationDerivation where
  | mlcsTemplateSnapshotDistanceLikelihoodDecelerationAndRobustness
deriving DecidableEq, Repr

inductive DistanceMethod where
  | mlcs
  | template
deriving DecidableEq, Repr

/--
Paper-local observational, inferential, and interpretive vocabulary. Every
field is data or a proposition-valued relation; no unresolved calculation or
desired conclusion is stored as a proof.
-/
structure SupernovaAccelerationFramework (T : RiessTypes) where
  description : T.Description
  newHighRedshiftSample : T.Sample
  spectroscopicSample : T.Sample
  nearbySample : T.Sample
  snapshotSample : T.Sample
  uncertainHighestRedshiftObject : T.Supernova
  highRedshiftWindow : T.RedshiftWindow
  spectra : T.Spectrum
  photometry : T.Photometry
  distanceCalibration : T.Calibration
  distanceData : T.DistanceData
  frwModelFamily : T.Cosmology
  lambdaZeroReference : T.Cosmology
  likelihoodFit : T.Fit
  systematicAssessment : T.SystematicAssessment
  accelerationInterpretation : T.Interpretation
  dynamicalAgeEstimate : T.AgeEstimate
  eternalExpansionFate : T.Fate
  observationalRegime : T.Regime

  intrinsicLuminosityValueAt : T.Supernova → Real
  observedFluxValueAt : T.Supernova → Real
  luminosityDistanceValueAt : T.DistanceData → T.Supernova → Real
  fitSupernovae : Finset T.Supernova
  speedOfLightValue : Real
  redshiftValueAt : T.Supernova → Real
  hubbleConstantValueAt : T.Cosmology → Real
  curvatureDensityValueAt : T.Cosmology → Real
  predictedLuminosityDistanceValueAt : T.Cosmology → T.Supernova → Real
  predictedLuminosityDistanceUnitAt :
    T.Cosmology → T.Supernova → DistancePrediction.DistanceUnit
  predictedDistanceModulusValueAt : T.Cosmology → T.Supernova → Real
  observedDistanceModulusValueAt : T.DistanceData → T.Supernova → Real
  distanceModulusUncertaintyValueAt : T.DistanceData → T.Supernova → Real
  peculiarVelocityDistanceModulusDispersionValueAt : T.Fit → Real
  chiSquareValueAt : T.Fit → T.Cosmology → Real
  matterDensityValueAt : T.Cosmology → Real
  lambdaDensityValueAt : T.Cosmology → Real
  decelerationParameterValueAt : T.Interpretation → Real

  fitForMethod : DistanceMethod → T.Fit
  distanceDataForMethod : DistanceMethod → T.DistanceData
  cosmologyForParameters : StandardCandlePosterior.Parameters × Real → T.Cosmology
  allowedPosteriorParameters : Set (StandardCandlePosterior.Parameters × Real)

  descriptionValidAt : T.Description → T.Regime → Prop
  sampleHasCountAt : T.Sample → Nat → T.Regime → Prop
  sampleInRedshiftWindowAt :
    T.Sample → T.RedshiftWindow → T.Regime → Prop
  spectraIdentifyTypeIaSampleAt :
    T.Spectrum → T.Sample → T.Regime → Prop
  hostRedshiftsAssignedAt : T.Spectrum → T.Sample → T.Regime → Prop
  photometryCalibratedAt : T.Photometry → T.Sample → T.Regime → Prop
  hostLightSubtractedAt : T.Photometry → T.Sample → T.Regime → Prop
  uncertainObjectExcludedFromAt :
    T.Supernova → T.Sample → T.Regime → Prop
  observationalSampleConstructedAt :
    T.Sample → T.Spectrum → T.Photometry → T.Regime → Prop

  crossBandCorrectionsCalculatedAt :
    T.Calibration → T.Photometry → T.Sample → T.Regime → Prop
  correctionsUsePhaseAndColorAt :
    T.Calibration → T.Sample → T.Regime → Prop
  nearbyAndDistantSamplesTreatedConsistentlyAt :
    T.Calibration → T.Sample → T.Sample → T.Regime → Prop
  twoLightCurveMethodsAppliedAt :
    T.Calibration → T.Photometry → T.Sample → T.Regime → Prop
  snapshotDistancesSeparatelyQualifiedAt :
    T.Calibration → T.Sample → T.Regime → Prop
  luminosityDistancesDerivedAt :
    T.DistanceData → T.Calibration → T.Sample → T.Regime → Prop
  distanceUncertaintiesAssignedAt :
    T.DistanceData → T.Sample → T.Regime → Prop
  distanceModulusExcessBetweenAt :
    T.DistanceData → ℚ → ℚ → T.Regime → Prop

  frwLuminosityDistanceFamilySelectedAt :
    T.Cosmology → T.Regime → Prop
  modelFamilyValidForSelectedRedshiftsAt :
    T.Cosmology → T.RedshiftWindow → T.Regime → Prop
  lambdaZeroReferenceModelAt :
    T.Cosmology → T.Cosmology → T.Regime → Prop
  referenceModelNonacceleratingAt :
    T.Cosmology → T.Interpretation → T.Regime → Prop
  nonnegativeMatterDomainRetainedAt : T.Cosmology → T.Regime → Prop
  bouncingNoBigBangRegionExcludedAt : T.Cosmology → T.Regime → Prop
  gaussianIndependentDistanceLikelihoodAssumedAt :
    T.Fit → T.DistanceData → T.Regime → Prop
  peculiarVelocityUncertaintyIncludedAt :
    T.Fit → T.DistanceData → T.Regime → Prop
  nuisanceDistanceScaleMarginalizedAt : T.Fit → T.Regime → Prop
  likelihoodCalculatedAt :
    T.Fit → T.DistanceData → T.Cosmology → T.Regime → Prop
  lambdaZeroReferenceDisfavoredAt :
    T.Fit → T.Cosmology → T.Regime → Prop
  positiveLambdaRegionPreferredAt :
    T.Fit → T.Cosmology → T.Regime → Prop
  positiveLambdaSignificanceRangeAt :
    T.Fit → ℚ → ℚ → T.Regime → Prop
  flatLambdaMethodEstimatesAt :
    T.Fit → ℚ → ℚ → ℚ → ℚ → T.Regime → Prop
  twoComponentDecelerationRelationAt :
    T.Interpretation → T.Cosmology → T.Regime → Prop
  fitPreferenceInterpretedAsCurrentAccelerationAt :
    T.Interpretation → T.Fit → T.Cosmology → T.Regime → Prop
  currentAccelerationSignificanceRangeAt :
    T.Fit → ℚ → ℚ → T.Regime → Prop
  decelerationEstimateAt : T.Fit → ℚ → ℚ → T.Regime → Prop

  twoDistanceMethodsAgreeOnSignAt :
    T.Calibration → T.Fit → T.Regime → Prop
  uncertainObjectExclusionPreservesConclusionAt :
    T.Supernova → T.Fit → T.Regime → Prop
  highConfidenceSamplePreservesConclusionAt :
    T.Sample → T.Fit → T.Regime → Prop
  namedSystematicsAssessedAt :
    T.SystematicAssessment → T.DistanceData → T.Fit → T.Regime → Prop
  assessedSystematicsFailToReconcileReferenceAt :
    T.SystematicAssessment → T.Cosmology → T.Fit → T.Regime → Prop
  conclusionRobustToAssessedSystematicsAt :
    T.SystematicAssessment → T.Interpretation → T.Regime → Prop
  evolutionRemainsSeriousConcernAt :
    T.SystematicAssessment → T.Regime → Prop
  allPossibleSystematicsExcludedAt :
    T.SystematicAssessment → T.Regime → Prop

  ageCalculatedFromFittedParametersAt :
    T.AgeEstimate → T.Fit → T.Cosmology → T.Regime → Prop
  ageRetainsDistanceScaleSystematicAt :
    T.AgeEstimate → T.Regime → Prop
  dynamicalAgeEstimateGyrAt :
    T.AgeEstimate → ℚ → ℚ → T.Regime → Prop
  eternalExpansionCalculatedAt :
    T.Fate → T.Fit → T.Cosmology → T.Regime → Prop
  eternalExpansionSignificanceRangeAt :
    T.Fate → ℚ → ℚ → T.Regime → Prop
  ageAndFateAreDistinctFromAccelerationAt :
    T.AgeEstimate → T.Fate → T.Interpretation → T.Regime → Prop

namespace SupernovaAccelerationFramework

variable {T : RiessTypes}

/-- Selection-bias discussion, author TeX 1438-1525. The modeled shape
correction removes shape-dependent luminosity, not residual selection. -/
theorem exact_shape_standardization_removes_luminosity_selection_when_no_residual_scatter_remains
    {Event : Type} [Fintype Event] (population : StandardCandleSelection.Population Event)
    (admissible : population.Admissible) (noScatter : ∀ event, population.residual event = 0) :
    StandardCandleSelection.NonvacuousStandardizedSelection population ∧ population.selectionShift = 0 := by
  have realized := StandardCandleSelection.admissible_detection_weights_realize_standardized_selection
    population admissible
  exact ⟨realized, StandardCandleSelection.constant_residuals_have_no_selection_shift population realized 0 noScatter⟩

theorem residual_selection_differences_survive_light_curve_standardization
    {Low High : Type} [Fintype Low] [Fintype High]
    (low : StandardCandleSelection.Population Low) (high : StandardCandleSelection.Population High)
    (lowAdmissible : low.Admissible) (highAdmissible : high.Admissible) :
    (StandardCandleSelection.comparisonOf low high).observedContrast -
        (StandardCandleSelection.comparisonOf low high).referenceContrast =
      (high.selectedMean high.residual - high.populationMean high.residual) -
        (low.selectedMean low.residual - low.populationMean low.residual) :=
  StandardCandleSelection.two_realized_populations_retain_the_residual_contrast low high
    (StandardCandleSelection.admissible_detection_weights_realize_standardized_selection _ lowAdmissible)
    (StandardCandleSelection.admissible_detection_weights_realize_standardized_selection _ highAdmissible)



def predictedLuminosityDistanceInMegaparsecsAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (supernova : T.Supernova) : Prop :=
  framework.predictedLuminosityDistanceUnitAt cosmology supernova = .megaparsec

/-- The image of the physical parameter domain actually used by the posterior. -/
def SelectedCosmology
    (framework : SupernovaAccelerationFramework T) (cosmology : T.Cosmology) : Prop :=
  ∃ parameters ∈ framework.allowedPosteriorParameters,
    cosmology = framework.cosmologyForParameters parameters

def distancePredictions
    (framework : SupernovaAccelerationFramework T) :
    DistancePrediction.Data T.Cosmology T.Supernova where
  selectedModels := {cosmology | framework.SelectedCosmology cosmology}
  fitData := framework.fitSupernovae
  distance := framework.predictedLuminosityDistanceValueAt
  distanceUnit := framework.predictedLuminosityDistanceUnitAt
  modulus := framework.predictedDistanceModulusValueAt

def toValidityContext
    (framework : SupernovaAccelerationFramework T) :
    ValidityContext T.Description T.Regime :=
  { validAt := framework.descriptionValidAt }

def ObservationalSampleSetup
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.observationalRegime ∧
    framework.sampleHasCountAt
        framework.newHighRedshiftSample 10 framework.observationalRegime ∧
      framework.sampleHasCountAt
          framework.spectroscopicSample 15 framework.observationalRegime ∧
        framework.sampleHasCountAt
            framework.nearbySample 34 framework.observationalRegime ∧
          framework.sampleInRedshiftWindowAt
            framework.spectroscopicSample framework.highRedshiftWindow
              framework.observationalRegime ∧
          framework.spectraIdentifyTypeIaSampleAt
              framework.spectra framework.spectroscopicSample
                framework.observationalRegime ∧
            framework.hostRedshiftsAssignedAt
                framework.spectra framework.spectroscopicSample
                  framework.observationalRegime ∧
              framework.photometryCalibratedAt
                  framework.photometry framework.spectroscopicSample
                    framework.observationalRegime ∧
                framework.hostLightSubtractedAt
                    framework.photometry framework.spectroscopicSample
                      framework.observationalRegime ∧
                  framework.uncertainObjectExcludedFromAt
                      framework.uncertainHighestRedshiftObject
                        framework.spectroscopicSample
                          framework.observationalRegime ∧
                    framework.observationalSampleConstructedAt
                      framework.spectroscopicSample framework.spectra
                        framework.photometry framework.observationalRegime

theorem discovery_classification_and_photometry_construct_primary_sample
    (framework : SupernovaAccelerationFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.observationalRegime)
    (newCount :
      framework.sampleHasCountAt
        framework.newHighRedshiftSample 10 framework.observationalRegime)
    (spectroscopicCount :
      framework.sampleHasCountAt
        framework.spectroscopicSample 15 framework.observationalRegime)
    (nearbyCount :
      framework.sampleHasCountAt
        framework.nearbySample 34 framework.observationalRegime)
    (window :
      framework.sampleInRedshiftWindowAt
        framework.spectroscopicSample framework.highRedshiftWindow
          framework.observationalRegime)
    (classified :
      framework.spectraIdentifyTypeIaSampleAt
        framework.spectra framework.spectroscopicSample
          framework.observationalRegime)
    (redshifts :
      framework.hostRedshiftsAssignedAt
        framework.spectra framework.spectroscopicSample
          framework.observationalRegime)
    (calibrated :
      framework.photometryCalibratedAt
        framework.photometry framework.spectroscopicSample
          framework.observationalRegime)
    (subtracted :
      framework.hostLightSubtractedAt
        framework.photometry framework.spectroscopicSample
          framework.observationalRegime)
    (excluded :
      framework.uncertainObjectExcludedFromAt
        framework.uncertainHighestRedshiftObject
          framework.spectroscopicSample framework.observationalRegime)
    (constructed :
      framework.observationalSampleConstructedAt
        framework.spectroscopicSample framework.spectra
          framework.photometry framework.observationalRegime) :
    framework.ObservationalSampleSetup :=
  ⟨valid, newCount, spectroscopicCount, nearbyCount, window, classified, redshifts,
    calibrated, subtracted, excluded, constructed⟩

/--
Author TeX lines 727-730, equation (1). Intrinsic luminosity, observed flux,
and the selected distance readout are imported paper-local values. This
proposition retains the luminosity-distance definition on its physical
positive-flux domain without claiming to derive the photometry.
-/
def PrintedLuminosityDistanceDefinitionOne
    (framework : SupernovaAccelerationFramework T) : Prop :=
  ∀ supernova,
    0 ≤ framework.intrinsicLuminosityValueAt supernova →
      0 < framework.observedFluxValueAt supernova →
        framework.luminosityDistanceValueAt
            framework.distanceData supernova =
          Real.sqrt
            (framework.intrinsicLuminosityValueAt supernova /
              (4 * Real.pi *
                framework.observedFluxValueAt supernova))

/--
Author TeX lines 1019-1024. The matter, vacuum, and deceleration values are
imported paper-local readouts. This proposition retains the two-component
relation used by the paper's acceleration interpretation; it is not a
general equation for arbitrary energy components.
-/
def PrintedTwoComponentDecelerationEquation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.decelerationParameterValueAt
      framework.accelerationInterpretation =
    framework.matterDensityValueAt framework.frwModelFamily / 2 -
      framework.lambdaDensityValueAt framework.frwModelFamily

def frwDistanceRadicandAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (redshift : Real) : Real :=
  (1 + redshift) ^ 2 *
      (1 + framework.matterDensityValueAt cosmology * redshift) -
    redshift * (2 + redshift) *
      framework.lambdaDensityValueAt cosmology

noncomputable def frwDistanceIntegrandAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (redshift : Real) : Real :=
  1 / Real.sqrt (framework.frwDistanceRadicandAt cosmology redshift)

noncomputable def frwRadialIntegralAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (supernova : T.Supernova) : Real :=
  intervalIntegral (framework.frwDistanceIntegrandAt cosmology)
    0 (framework.redshiftValueAt supernova) MeasureTheory.volume

/--
The paper's `sinn` branch away from zero curvature. The flat case is kept
separately in the printed equation below because the displayed nonflat factor
has a removable singularity at zero curvature.
-/
noncomputable def frwSinnValueAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (argument : Real) : Real :=
  if 0 < framework.curvatureDensityValueAt cosmology then
    Real.sinh argument
  else
    Real.sin argument

/--
Author TeX lines 739-746, equation (2). The integral and branch structure are
retained as paper-local values. The source writes the nonflat `sinn` form and
also fits flat universes; the zero-curvature clause records its continuous
flat-limit reading instead of applying the singular factor literally.
The contract applies to the selected posterior domain, not excluded models.
-/
def PrintedFRWLuminosityDistanceEquationTwo
    (framework : SupernovaAccelerationFramework T) : Prop :=
  ∀ cosmology supernova,
    framework.SelectedCosmology cosmology →
    supernova ∈ framework.fitSupernovae →
      framework.curvatureDensityValueAt cosmology =
          1 - framework.matterDensityValueAt cosmology -
            framework.lambdaDensityValueAt cosmology ∧
        0 ≤ framework.redshiftValueAt supernova ∧
          0 < framework.speedOfLightValue ∧
            0 < framework.hubbleConstantValueAt cosmology ∧
              (∀ redshift ∈
                  Set.Icc 0 (framework.redshiftValueAt supernova),
                  0 < framework.frwDistanceRadicandAt cosmology redshift) ∧
                IntervalIntegrable
                    (framework.frwDistanceIntegrandAt cosmology)
                    MeasureTheory.volume 0
                      (framework.redshiftValueAt supernova) ∧
                  (framework.curvatureDensityValueAt cosmology ≠ 0 →
                    framework.predictedLuminosityDistanceValueAt
                        cosmology supernova =
                      framework.speedOfLightValue *
                        (framework.hubbleConstantValueAt cosmology)⁻¹ *
                          (1 + framework.redshiftValueAt supernova) *
                            (1 /
                              Real.sqrt
                                (abs
                                  (framework.curvatureDensityValueAt
                                    cosmology))) *
                              framework.frwSinnValueAt cosmology
                                (Real.sqrt
                                    (abs
                                      (framework.curvatureDensityValueAt
                                        cosmology)) *
                                  framework.frwRadialIntegralAt
                                    cosmology supernova)) ∧
                    (framework.curvatureDensityValueAt cosmology = 0 →
                      framework.predictedLuminosityDistanceValueAt
                          cosmology supernova =
                        framework.speedOfLightValue *
                          (framework.hubbleConstantValueAt cosmology)⁻¹ *
                            (1 + framework.redshiftValueAt supernova) *
                              framework.frwRadialIntegralAt
                                cosmology supernova)

/--
Author TeX lines 745-747, equation (3). The predicted luminosity distance is
an imported paper-local value. Every selected fit input must have an actual
Mpc coordinate, positive distance, and the base-ten distance-modulus formula.
-/
def PrintedPredictedDistanceModulusEquationThree
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.distancePredictions.SelectedPredictions

/--
Author TeX lines 757-763, equation (4). The selected finite fit sample and
paper-local value readouts retain the displayed chi-square sum. Positivity of
each variance denominator is explicit instead of being hidden in division.
-/
def PrintedChiSquareEquationFour
    (framework : SupernovaAccelerationFramework T) : Prop :=
  (∀ supernova ∈ framework.fitSupernovae,
      0 <
        framework.distanceModulusUncertaintyValueAt
            framework.distanceData supernova ^ 2 +
          framework.peculiarVelocityDistanceModulusDispersionValueAt
              framework.likelihoodFit ^ 2) ∧
    ∀ cosmology,
      framework.chiSquareValueAt framework.likelihoodFit cosmology =
        Finset.sum framework.fitSupernovae fun supernova =>
          (framework.predictedDistanceModulusValueAt cosmology supernova -
              framework.observedDistanceModulusValueAt
                framework.distanceData supernova) ^ 2 /
            (framework.distanceModulusUncertaintyValueAt
                framework.distanceData supernova ^ 2 +
              framework.peculiarVelocityDistanceModulusDispersionValueAt
                framework.likelihoodFit ^ 2)

/-
Equations (2)-(3), author TeX 739-747. The H0-free shape is calculated from
the same FRW branch and radial integral, not supplied as an independent
readout. This identity alone does not identify different cosmologies or priors.
-/
noncomputable def frwHubbleFreeDistanceShapeAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (supernova : T.Supernova) : Real :=
  if framework.curvatureDensityValueAt cosmology = 0 then
    framework.speedOfLightValue * (1 + framework.redshiftValueAt supernova) *
      framework.frwRadialIntegralAt cosmology supernova
  else
    framework.speedOfLightValue * (1 + framework.redshiftValueAt supernova) *
      (1 / Real.sqrt (abs (framework.curvatureDensityValueAt cosmology))) *
      framework.frwSinnValueAt cosmology
        (Real.sqrt (abs (framework.curvatureDensityValueAt cosmology)) *
          framework.frwRadialIntegralAt cosmology supernova)

theorem printed_frw_distance_cancels_explicit_hubble_normalization
    (framework : SupernovaAccelerationFramework T)
    (formula : framework.PrintedFRWLuminosityDistanceEquationTwo)
    (cosmology : T.Cosmology) (supernova : T.Supernova)
    (selected : framework.SelectedCosmology cosmology)
    (member : supernova ∈ framework.fitSupernovae) :
    framework.hubbleConstantValueAt cosmology *
        framework.predictedLuminosityDistanceValueAt cosmology supernova =
      framework.frwHubbleFreeDistanceShapeAt cosmology supernova := by
  have physical := formula cosmology supernova selected member
  have nonzero := ne_of_gt physical.2.2.2.1
  unfold frwHubbleFreeDistanceShapeAt
  split_ifs with flat
  · rw [physical.2.2.2.2.2.2.2 flat]
    field_simp
  · rw [physical.2.2.2.2.2.2.1 flat]
    field_simp

noncomputable def magnitudeCalibrationAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (supernova : T.Supernova) (absoluteMagnitude : Real) :
    StandardCandleCalibration.Calibration where
  hubbleScale := framework.hubbleConstantValueAt cosmology
  absoluteMagnitude := absoluteMagnitude
  distanceMpc := framework.predictedLuminosityDistanceValueAt cosmology supernova

/-- Allowing absolute magnitude to move is an uncalibrated comparison, not a
claim that the source's Cepheid-calibrated H0 fit has this freedom. The
source discusses that independent calibration at author TeX 842-882. -/
def CalibrationNormalizationAt
    (framework : SupernovaAccelerationFramework T)
    (cosmology : T.Cosmology) (supernova : T.Supernova) (absoluteMagnitude : Real) : Prop :=
  let calibration := framework.magnitudeCalibrationAt cosmology supernova absoluteMagnitude
  calibration.Domain ∧
    calibration.hubbleFreeDistance = framework.frwHubbleFreeDistanceShapeAt cosmology supernova ∧
    framework.predictedDistanceModulusValueAt cosmology supernova =
      calibration.apparentMagnitude - absoluteMagnitude ∧
    (∀ scale : Real, 0 < scale →
      StandardCandleCalibration.distanceModulus (calibration.rescale scale).distanceMpc =
        framework.predictedDistanceModulusValueAt cosmology supernova -
          5 * StandardCandleCalibration.decimalLog scale) ∧
    calibration.NonvacuousHubbleCalibrationDegeneracy

theorem printed_frw_and_modulus_equations_retain_calibration_normalization
    (framework : SupernovaAccelerationFramework T)
    (frw : framework.PrintedFRWLuminosityDistanceEquationTwo)
    (modulus : framework.PrintedPredictedDistanceModulusEquationThree)
    (cosmology : T.Cosmology) (supernova : T.Supernova)
    (selected : framework.SelectedCosmology cosmology)
    (member : supernova ∈ framework.fitSupernovae)
    (absoluteMagnitude : Real) :
    framework.CalibrationNormalizationAt cosmology supernova absoluteMagnitude := by
  have prediction := modulus cosmology selected supernova member
  have domain : (framework.magnitudeCalibrationAt cosmology supernova absoluteMagnitude).Domain :=
    ⟨(frw cosmology supernova selected member).2.2.2.1, prediction.2.1⟩
  have equation : framework.predictedDistanceModulusValueAt cosmology supernova =
      StandardCandleCalibration.distanceModulus
        (framework.predictedLuminosityDistanceValueAt cosmology supernova) := prediction.2.2
  refine ⟨domain, framework.printed_frw_distance_cancels_explicit_hubble_normalization
    frw cosmology supernova selected member, ?_, ?_, ?_⟩
  · change _ = absoluteMagnitude +
      StandardCandleCalibration.distanceModulus
        (framework.predictedLuminosityDistanceValueAt cosmology supernova) - absoluteMagnitude
    rw [equation]
    unfold StandardCandleCalibration.distanceModulus StandardCandleCalibration.decimalLog
    ring
  · intro scale scalePositive
    rw [StandardCandleCalibration.Calibration.distance_modulus_retains_the_calibration_shift
      _ domain scale scalePositive]
    exact congrArg (fun value => value - 5 * StandardCandleCalibration.decimalLog scale)
      equation.symm
  · exact StandardCandleCalibration.Calibration.positive_calibration_has_an_indistinguishable_different_hubble_scale
      _ domain

theorem printed_distance_inputs_exhibit_nonvacuous_shared_calibration
    (framework : SupernovaAccelerationFramework T)
    (frw : framework.PrintedFRWLuminosityDistanceEquationTwo)
    (modulus : framework.PrintedPredictedDistanceModulusEquationThree)
    (cosmology : T.Cosmology) (supernova : T.Supernova)
    (selected : framework.SelectedCosmology cosmology)
    (member : supernova ∈ framework.fitSupernovae)
    (absoluteMagnitude : Real) :
    (framework.magnitudeCalibrationAt cosmology supernova absoluteMagnitude).NonvacuousHubbleCalibrationDegeneracy :=
  (framework.printed_frw_and_modulus_equations_retain_calibration_normalization
    frw modulus cosmology supernova selected member absoluteMagnitude).2.2.2.2

theorem fixed_absolute_calibration_identifies_hubble_scale_at_fixed_frw_shape
    (framework : SupernovaAccelerationFramework T)
    (first second : T.Cosmology) (supernova : T.Supernova) (absoluteMagnitude : Real)
    (firstPhysical : framework.CalibrationNormalizationAt first supernova absoluteMagnitude)
    (secondPhysical : framework.CalibrationNormalizationAt second supernova absoluteMagnitude)
    (sameShape : framework.frwHubbleFreeDistanceShapeAt first supernova =
      framework.frwHubbleFreeDistanceShapeAt second supernova)
    (sameModulus : framework.predictedDistanceModulusValueAt first supernova =
      framework.predictedDistanceModulusValueAt second supernova) :
    framework.hubbleConstantValueAt first = framework.hubbleConstantValueAt second := by
  apply StandardCandleCalibration.Calibration.fixed_absolute_calibration_and_same_predictions_identify_the_hubble_scale
    (framework.magnitudeCalibrationAt first supernova absoluteMagnitude)
    (framework.magnitudeCalibrationAt second supernova absoluteMagnitude)
    firstPhysical.1 secondPhysical.1 rfl
  · exact firstPhysical.2.1.trans (sameShape.trans secondPhysical.2.1.symm)
  · have firstModulus := firstPhysical.2.2.1
    have secondModulus := secondPhysical.2.2.1
    linarith

noncomputable def posteriorLikelihood
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod) :
    StandardCandlePosterior.LikelihoodModel (StandardCandlePosterior.Parameters × Real) where
  prior := MeasureTheory.volume.restrict framework.allowedPosteriorParameters
  chiSquare parameters := framework.chiSquareValueAt (framework.fitForMethod method)
    (framework.cosmologyForParameters parameters)

noncomputable def cosmologicalPosterior
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod) :
    MeasureTheory.Measure StandardCandlePosterior.Parameters :=
  StandardCandlePosterior.NuisanceMarginalization.marginal
    (framework.posteriorLikelihood method).posterior

/-
Author TeX 867-882 marginalizes the H0 nuisance. A positive rescaling maps
the positive domain to itself; the cosmological marginal is unchanged only
for the pushforward of the same law, not for an independently reassigned prior.
-/
def rescaleHubbleNuisance (scale : Real)
    (point : StandardCandlePosterior.Parameters × Real) :
    StandardCandlePosterior.Parameters × Real :=
  (point.1, scale * point.2)

theorem positive_hubble_nuisance_pushforward_retains_domain_and_cosmological_posterior
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod)
    (scale : Real) (positive : 0 < scale) :
    (∀ point : StandardCandlePosterior.Parameters × Real, 0 < point.2 →
      0 < (rescaleHubbleNuisance scale point).2) ∧
    StandardCandlePosterior.NuisanceMarginalization.marginal
        ((framework.posteriorLikelihood method).posterior.map (rescaleHubbleNuisance scale)) =
      framework.cosmologicalPosterior method := by
  refine ⟨fun point h => mul_pos positive h, ?_⟩
  apply StandardCandlePosterior.NuisanceMarginalization.nuisance_only_pushforward_preserves_cosmological_marginal
  · unfold rescaleHubbleNuisance
    fun_prop
  · intro point
    rfl

def MethodChiSquareRepresentationAt
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod) : Prop :=
  (∀ supernova ∈ framework.fitSupernovae,
    0 < framework.distanceModulusUncertaintyValueAt
        (framework.distanceDataForMethod method) supernova ^ 2 +
      framework.peculiarVelocityDistanceModulusDispersionValueAt
        (framework.fitForMethod method) ^ 2) ∧
    ∀ parameters ∈ framework.allowedPosteriorParameters,
      (framework.posteriorLikelihood method).chiSquare parameters =
        Finset.sum framework.fitSupernovae fun supernova =>
          (framework.predictedDistanceModulusValueAt
              (framework.cosmologyForParameters parameters) supernova -
            framework.observedDistanceModulusValueAt
              (framework.distanceDataForMethod method) supernova) ^ 2 /
          (framework.distanceModulusUncertaintyValueAt
              (framework.distanceDataForMethod method) supernova ^ 2 +
            framework.peculiarVelocityDistanceModulusDispersionValueAt
              (framework.fitForMethod method) ^ 2)

noncomputable def geometryBasedChiSquare
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod)
    (parameters : StandardCandlePosterior.Parameters × Real) : Real :=
  framework.distancePredictions.geometricResidualSum
    (framework.cosmologyForParameters parameters)
    (framework.observedDistanceModulusValueAt (framework.distanceDataForMethod method))
    (fun supernova => framework.distanceModulusUncertaintyValueAt
      (framework.distanceDataForMethod method) supernova ^ 2 +
      framework.peculiarVelocityDistanceModulusDispersionValueAt (framework.fitForMethod method) ^ 2)

/-- Equations (3)-(4), author TeX 745-777: the actual method likelihood is
determined by the selected geometric distances, not independent modulus data. -/
theorem predicted_distances_determine_method_chi_square
    (framework : SupernovaAccelerationFramework T)
    (modulus : framework.PrintedPredictedDistanceModulusEquationThree)
    (method : DistanceMethod) (representation : framework.MethodChiSquareRepresentationAt method)
    (parameters : StandardCandlePosterior.Parameters × Real)
    (allowed : parameters ∈ framework.allowedPosteriorParameters) :
    0 ≤ (framework.posteriorLikelihood method).chiSquare parameters ∧
      (framework.posteriorLikelihood method).chiSquare parameters =
        framework.geometryBasedChiSquare method parameters := by
  have geometric := framework.distancePredictions.selected_predictions_determine_the_nonnegative_geometric_residual_sum
    modulus (framework.cosmologyForParameters parameters) ⟨parameters, allowed, rfl⟩
    (framework.observedDistanceModulusValueAt (framework.distanceDataForMethod method))
    (fun supernova => framework.distanceModulusUncertaintyValueAt
      (framework.distanceDataForMethod method) supernova ^ 2 +
      framework.peculiarVelocityDistanceModulusDispersionValueAt (framework.fitForMethod method) ^ 2)
    representation.1
  rw [representation.2 parameters allowed]
  exact geometric

/-- Equations (4)-(10): the two reductions have separate data and chi-square
functions. Their uniform prior is restricted to the declared physical domain;
the coordinate identification and Gaussian-error assumptions are inputs. -/
def PosteriorModelSetup
    (framework : SupernovaAccelerationFramework T) : Prop :=
  MeasurableSet framework.allowedPosteriorParameters ∧
    framework.fitSupernovae.Nonempty ∧
    (∀ parameters ∈ framework.allowedPosteriorParameters,
      0 ≤ parameters.1.1 ∧ 0 < parameters.2 ∧
        framework.matterDensityValueAt (framework.cosmologyForParameters parameters) = parameters.1.1 ∧
        framework.lambdaDensityValueAt (framework.cosmologyForParameters parameters) = parameters.1.2 ∧
        framework.hubbleConstantValueAt (framework.cosmologyForParameters parameters) = parameters.2) ∧
    ∀ method,
      framework.gaussianIndependentDistanceLikelihoodAssumedAt
        (framework.fitForMethod method) (framework.distanceDataForMethod method)
          framework.observationalRegime ∧
      framework.luminosityDistancesDerivedAt
        (framework.distanceDataForMethod method) framework.distanceCalibration
          framework.spectroscopicSample framework.observationalRegime ∧
      framework.distanceUncertaintiesAssignedAt
        (framework.distanceDataForMethod method) framework.spectroscopicSample
          framework.observationalRegime ∧
      framework.MethodChiSquareRepresentationAt method ∧
      Measurable (framework.posteriorLikelihood method).relativeLikelihood

/-- Section 4.1 supplies a separate region integral for acceleration. These
reported probability bounds are imported numerical calculations, not inferred
from positive-Lambda preference or reconstructed from the printed sigmas. -/
def AccelerationPosteriorCalculation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.PosteriorModelSetup ∧
    (∀ method, (framework.posteriorLikelihood method).ProperNormalizationAt) ∧
    (995 / 1000 : ENNReal) ≤
      (framework.posteriorLikelihood .mlcs).posterior
        (StandardCandlePosterior.accelerating ×ˢ Set.univ) ∧
    (999 / 1000 : ENNReal) <
      (framework.posteriorLikelihood .template).posterior
        (StandardCandlePosterior.accelerating ×ˢ Set.univ)

def AccelerationPosteriorEvidence
    (framework : SupernovaAccelerationFramework T) : Prop :=
  StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      (framework.cosmologicalPosterior .mlcs) (995 / 1000) ∧
    StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      (framework.cosmologicalPosterior .template) (999 / 1000) ∧
    (999 / 1000 : ENNReal) <
      framework.cosmologicalPosterior .template StandardCandlePosterior.accelerating ∧
    (∀ method,
      framework.cosmologicalPosterior method StandardCandlePosterior.nondecelerating =
        framework.cosmologicalPosterior method StandardCandlePosterior.accelerating) ∧
    framework.PosteriorModelSetup

theorem the_uniform_restricted_prior_retains_nonnegative_matter
    (framework : SupernovaAccelerationFramework T) (setup : framework.PosteriorModelSetup)
    (method : DistanceMethod) :
    ∀ᵐ parameters ∂(framework.posteriorLikelihood method).prior, 0 ≤ parameters.1.1 := by
  change ∀ᵐ parameters ∂MeasureTheory.volume.restrict framework.allowedPosteriorParameters,
    0 ≤ parameters.1.1
  filter_upwards [MeasureTheory.ae_restrict_mem setup.1] with parameters allowed
  exact (setup.2.2.1 parameters allowed).1

theorem the_likelihood_posterior_retains_the_physical_parameter_domain
    (framework : SupernovaAccelerationFramework T) (setup : framework.PosteriorModelSetup)
    (method : DistanceMethod) :
    ∀ᵐ parameters ∂(framework.posteriorLikelihood method).posterior, 0 ≤ parameters.1.1 := by
  exact MeasureTheory.ae_iff.mpr
    ((framework.posteriorLikelihood method).posterior_reweighting_preserves_prior_null_sets
      (MeasureTheory.ae_iff.mp (framework.the_uniform_restricted_prior_retains_nonnegative_matter
        setup method)))

theorem the_actual_hubble_marginal_retains_the_joint_acceleration_integral
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod) :
    framework.cosmologicalPosterior method StandardCandlePosterior.accelerating =
      (∫⁻ parameters in StandardCandlePosterior.accelerating ×ˢ Set.univ,
        (framework.posteriorLikelihood method).relativeLikelihood parameters
          ∂(framework.posteriorLikelihood method).prior) /
        (framework.posteriorLikelihood method).evidence := by
  rw [cosmologicalPosterior,
    StandardCandlePosterior.NuisanceMarginalization.marginalization_retains_the_same_parameter_event
      _ _ StandardCandlePosterior.the_acceleration_region_is_measurable]
  exact (framework.posteriorLikelihood method).the_selected_posterior_event_is_the_normalized_likelihood_integral
    _ (StandardCandlePosterior.the_acceleration_region_is_measurable.prod MeasurableSet.univ)

theorem the_joint_density_justifies_the_printed_weak_acceleration_boundary
    (framework : SupernovaAccelerationFramework T) (method : DistanceMethod) :
    framework.cosmologicalPosterior method StandardCandlePosterior.nondecelerating =
      framework.cosmologicalPosterior method StandardCandlePosterior.accelerating := by
  apply StandardCandlePosterior.NuisanceMarginalization.a_joint_density_justifies_the_printed_strict_weak_boundary_identification
    _ (MeasureTheory.volume : MeasureTheory.Measure Real)
  exact (framework.posteriorLikelihood method).posterior_reweighting_preserves_prior_null_sets.trans
    MeasureTheory.Measure.absolutelyContinuous_restrict

theorem the_two_source_probability_calculations_establish_actual_acceleration_evidence
    (framework : SupernovaAccelerationFramework T)
    (calculation : framework.AccelerationPosteriorCalculation) :
    framework.AccelerationPosteriorEvidence := by
  have physical (method : DistanceMethod) :=
    framework.the_likelihood_posterior_retains_the_physical_parameter_domain calculation.1 method
  have normalized (method : DistanceMethod) :=
    (framework.posteriorLikelihood method).the_posterior_has_total_mass_one_only_after_resolving_normalization
      (calculation.2.1 method)
  have half : (1 / 2 : ENNReal) = 500 / 1000 := by
    apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num
  have mlcs : StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      (framework.cosmologicalPosterior .mlcs) (995 / 1000) :=
    StandardCandlePosterior.NuisanceMarginalization.a_normalized_joint_acceleration_calculation_establishes_nonvacuous_evidence
      _ (normalized .mlcs) (physical .mlcs) _
        (by rw [half]; exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num))
        calculation.2.2.1
  have template : StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      (framework.cosmologicalPosterior .template) (999 / 1000) :=
    StandardCandlePosterior.NuisanceMarginalization.a_normalized_joint_acceleration_calculation_establishes_nonvacuous_evidence
      _ (normalized .template) (physical .template) _
        (by rw [half]; exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num))
        calculation.2.2.2.le
  refine ⟨mlcs, template, ?_, framework.the_joint_density_justifies_the_printed_weak_acceleration_boundary,
    calculation.1⟩
  simpa only [cosmologicalPosterior,
    StandardCandlePosterior.NuisanceMarginalization.marginalization_retains_the_same_parameter_event
      _ _ StandardCandlePosterior.the_acceleration_region_is_measurable] using calculation.2.2.2

theorem riess_calculation_exhibits_nonvacuous_shared_acceleration_posterior
    (framework : SupernovaAccelerationFramework T)
    (calculation : framework.AccelerationPosteriorCalculation) :
    StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      (framework.cosmologicalPosterior .mlcs) (995 / 1000) :=
  (framework.the_two_source_probability_calculations_establish_actual_acceleration_evidence calculation).1

def DistanceReductionCalculation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.ObservationalSampleSetup →
    framework.crossBandCorrectionsCalculatedAt
        framework.distanceCalibration framework.photometry
          framework.spectroscopicSample framework.observationalRegime ∧
      framework.correctionsUsePhaseAndColorAt
          framework.distanceCalibration framework.spectroscopicSample
            framework.observationalRegime ∧
        framework.nearbyAndDistantSamplesTreatedConsistentlyAt
            framework.distanceCalibration framework.nearbySample
              framework.spectroscopicSample framework.observationalRegime ∧
          framework.twoLightCurveMethodsAppliedAt
              framework.distanceCalibration framework.photometry
                framework.spectroscopicSample framework.observationalRegime ∧
            framework.snapshotDistancesSeparatelyQualifiedAt
                framework.distanceCalibration framework.snapshotSample
                  framework.observationalRegime ∧
              framework.luminosityDistancesDerivedAt
                  framework.distanceData framework.distanceCalibration
                    framework.spectroscopicSample
                      framework.observationalRegime ∧
                framework.distanceUncertaintiesAssignedAt
                  framework.distanceData framework.spectroscopicSample
                    framework.observationalRegime ∧
                  framework.distanceModulusExcessBetweenAt
                    framework.distanceData (1 / 4 : ℚ) (7 / 25 : ℚ)
                      framework.observationalRegime

def EstablishedDistanceData
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.ObservationalSampleSetup ∧
    framework.PrintedLuminosityDistanceDefinitionOne ∧
      framework.crossBandCorrectionsCalculatedAt
          framework.distanceCalibration framework.photometry
            framework.spectroscopicSample framework.observationalRegime ∧
        framework.correctionsUsePhaseAndColorAt
            framework.distanceCalibration framework.spectroscopicSample
              framework.observationalRegime ∧
          framework.nearbyAndDistantSamplesTreatedConsistentlyAt
              framework.distanceCalibration framework.nearbySample
                framework.spectroscopicSample framework.observationalRegime ∧
            framework.twoLightCurveMethodsAppliedAt
                framework.distanceCalibration framework.photometry
                  framework.spectroscopicSample framework.observationalRegime ∧
              framework.snapshotDistancesSeparatelyQualifiedAt
                  framework.distanceCalibration framework.snapshotSample
                    framework.observationalRegime ∧
                framework.luminosityDistancesDerivedAt
                    framework.distanceData framework.distanceCalibration
                      framework.spectroscopicSample
                        framework.observationalRegime ∧
                  framework.distanceUncertaintiesAssignedAt
                    framework.distanceData framework.spectroscopicSample
                      framework.observationalRegime ∧
                    framework.distanceModulusExcessBetweenAt
                      framework.distanceData (1 / 4 : ℚ) (7 / 25 : ℚ)
                        framework.observationalRegime

theorem calibrated_light_curves_establish_distance_data
    (framework : SupernovaAccelerationFramework T)
    (setup : framework.ObservationalSampleSetup)
    (calculation : framework.DistanceReductionCalculation)
    (luminosityDistanceDefinition :
      framework.PrintedLuminosityDistanceDefinitionOne) :
    framework.EstablishedDistanceData :=
  ⟨setup, luminosityDistanceDefinition, calculation setup⟩

theorem established_distance_data_retain_printed_luminosity_distance_definition_one
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData) :
    framework.PrintedLuminosityDistanceDefinitionOne :=
  distance.2.1

theorem established_distance_data_retain_reported_distance_excess
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData) :
    framework.distanceModulusExcessBetweenAt
      framework.distanceData (1 / 4 : ℚ) (7 / 25 : ℚ)
        framework.observationalRegime := by
  rcases distance with
    ⟨_setup, _definition, _crossBand, _phaseColor, _consistentSamples, _twoMethods,
      _snapshot, _distances, _uncertainties, excess⟩
  exact excess

def CosmologicalModelSetup
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.frwLuminosityDistanceFamilySelectedAt
        framework.frwModelFamily framework.observationalRegime ∧
      framework.modelFamilyValidForSelectedRedshiftsAt
          framework.frwModelFamily framework.highRedshiftWindow
            framework.observationalRegime ∧
        framework.lambdaZeroReferenceModelAt
            framework.lambdaZeroReference framework.frwModelFamily
              framework.observationalRegime ∧
          framework.referenceModelNonacceleratingAt
              framework.lambdaZeroReference
                framework.accelerationInterpretation
                  framework.observationalRegime ∧
            framework.nonnegativeMatterDomainRetainedAt
                framework.frwModelFamily framework.observationalRegime ∧
              framework.bouncingNoBigBangRegionExcludedAt
                  framework.frwModelFamily framework.observationalRegime ∧
                framework.gaussianIndependentDistanceLikelihoodAssumedAt
                    framework.likelihoodFit framework.distanceData
                      framework.observationalRegime ∧
                  framework.peculiarVelocityUncertaintyIncludedAt
                      framework.likelihoodFit framework.distanceData
                        framework.observationalRegime ∧
                    framework.nuisanceDistanceScaleMarginalizedAt
                      framework.likelihoodFit framework.observationalRegime

def CosmologicalFitCalculation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedDistanceData →
    framework.CosmologicalModelSetup →
      framework.PrintedFRWLuminosityDistanceEquationTwo →
        framework.PrintedPredictedDistanceModulusEquationThree →
          framework.PrintedChiSquareEquationFour →
            framework.likelihoodCalculatedAt
                framework.likelihoodFit framework.distanceData
                  framework.frwModelFamily framework.observationalRegime ∧
              framework.lambdaZeroReferenceDisfavoredAt
                  framework.likelihoodFit framework.lambdaZeroReference
                    framework.observationalRegime ∧
                framework.positiveLambdaRegionPreferredAt
                  framework.likelihoodFit framework.frwModelFamily
                    framework.observationalRegime ∧
                  framework.positiveLambdaSignificanceRangeAt
                      framework.likelihoodFit (3 : ℚ) (4 : ℚ)
                        framework.observationalRegime ∧
                    framework.flatLambdaMethodEstimatesAt
                      framework.likelihoodFit (17 / 25 : ℚ) (1 / 10 : ℚ)
                        (21 / 25 : ℚ) (9 / 100 : ℚ)
                          framework.observationalRegime

def AccelerationInterpretationBridge
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedDistanceData →
    framework.CosmologicalModelSetup →
      framework.AccelerationPosteriorEvidence →
      framework.twoComponentDecelerationRelationAt
            framework.accelerationInterpretation framework.frwModelFamily
              framework.observationalRegime →
          framework.PrintedTwoComponentDecelerationEquation →
            framework.fitPreferenceInterpretedAsCurrentAccelerationAt
              framework.accelerationInterpretation framework.likelihoodFit
                framework.frwModelFamily framework.observationalRegime ∧
              framework.currentAccelerationSignificanceRangeAt
                  framework.likelihoodFit (14 / 5 : ℚ) (39 / 10 : ℚ)
                    framework.observationalRegime ∧
                framework.decelerationEstimateAt
                  framework.likelihoodFit (-1 : ℚ) (2 / 5 : ℚ)
                    framework.observationalRegime

def EstablishedCosmologicalInference
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedDistanceData ∧
    framework.CosmologicalModelSetup ∧
      framework.PrintedFRWLuminosityDistanceEquationTwo ∧
        framework.PrintedPredictedDistanceModulusEquationThree ∧
          framework.PrintedChiSquareEquationFour ∧
            framework.likelihoodCalculatedAt
                  framework.likelihoodFit framework.distanceData
                    framework.frwModelFamily framework.observationalRegime ∧
                framework.lambdaZeroReferenceDisfavoredAt
                    framework.likelihoodFit framework.lambdaZeroReference
                      framework.observationalRegime ∧
                    framework.positiveLambdaRegionPreferredAt
                      framework.likelihoodFit framework.frwModelFamily
                        framework.observationalRegime ∧
                      framework.positiveLambdaSignificanceRangeAt
                          framework.likelihoodFit (3 : ℚ) (4 : ℚ)
                            framework.observationalRegime ∧
                        framework.flatLambdaMethodEstimatesAt
                            framework.likelihoodFit (17 / 25 : ℚ) (1 / 10 : ℚ)
                              (21 / 25 : ℚ) (9 / 100 : ℚ)
                                framework.observationalRegime ∧
                          framework.twoComponentDecelerationRelationAt
                              framework.accelerationInterpretation
                                framework.frwModelFamily
                                  framework.observationalRegime ∧
                            framework.PrintedTwoComponentDecelerationEquation ∧
                              framework.fitPreferenceInterpretedAsCurrentAccelerationAt
                                  framework.accelerationInterpretation
                                    framework.likelihoodFit framework.frwModelFamily
                                      framework.observationalRegime ∧
                                framework.currentAccelerationSignificanceRangeAt
                                    framework.likelihoodFit (14 / 5 : ℚ)
                                      (39 / 10 : ℚ)
                                        framework.observationalRegime ∧
                                  framework.decelerationEstimateAt
                                    framework.likelihoodFit (-1 : ℚ) (2 / 5 : ℚ)
                                      framework.observationalRegime ∧
                                    framework.AccelerationPosteriorEvidence

theorem scoped_likelihood_and_two_component_bridge_establish_acceleration_preference
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (modelSetup : framework.CosmologicalModelSetup)
    (fitCalculation : framework.CosmologicalFitCalculation)
    (posteriorCalculation : framework.AccelerationPosteriorCalculation)
    (frwLuminosityDistanceFormula :
      framework.PrintedFRWLuminosityDistanceEquationTwo)
    (predictedDistanceModulusFormula :
      framework.PrintedPredictedDistanceModulusEquationThree)
    (chiSquareFormula :
      framework.PrintedChiSquareEquationFour)
    (decelerationRelation :
      framework.twoComponentDecelerationRelationAt
        framework.accelerationInterpretation framework.frwModelFamily
          framework.observationalRegime)
    (printedDeceleration :
      framework.PrintedTwoComponentDecelerationEquation)
    (interpretation : framework.AccelerationInterpretationBridge) :
    framework.EstablishedCosmologicalInference := by
  have posteriorEvidence :=
    framework.the_two_source_probability_calculations_establish_actual_acceleration_evidence posteriorCalculation
  have fit :=
    fitCalculation distance modelSetup frwLuminosityDistanceFormula
      predictedDistanceModulusFormula chiSquareFormula
  have acceleration :=
    interpretation distance modelSetup posteriorEvidence decelerationRelation
      printedDeceleration
  exact
    ⟨distance, modelSetup, frwLuminosityDistanceFormula,
      predictedDistanceModulusFormula, chiSquareFormula,
      fit.1, fit.2.1, fit.2.2.1,
      fit.2.2.2.1, fit.2.2.2.2, decelerationRelation,
      printedDeceleration, acceleration.1, acceleration.2.1, acceleration.2.2, posteriorEvidence⟩

theorem established_inference_retains_actual_acceleration_posterior_evidence
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.AccelerationPosteriorEvidence := by
  rcases inference with
    ⟨_distance, _model, _frw, _modulus, _chiSquare, _likelihood, _reference,
      _positive, _significance, _flat, _relation, _deceleration, _interpretation,
      _accelerationSignificance, _estimate, posterior⟩
  exact posterior

theorem established_inference_retains_the_method_likelihood_representation
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.PosteriorModelSetup :=
  (framework.established_inference_retains_actual_acceleration_posterior_evidence inference).2.2.2.2

theorem established_inference_retains_printed_frw_luminosity_distance_equation_two
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.PrintedFRWLuminosityDistanceEquationTwo := by
  rcases inference with
    ⟨_distance, _modelSetup, frwLuminosityDistanceFormula,
      _predictedDistanceModulusFormula, _chiSquareFormula,
      _likelihood, _referenceDisfavored, _preferredRegion,
      _positiveSignificance, _flatEstimates, _decelerationRelation,
      _printedDeceleration, _accelerationInterpretation,
      _accelerationSignificance, _decelerationEstimate, _posteriorEvidence⟩
  exact frwLuminosityDistanceFormula

theorem established_inference_retains_printed_predicted_distance_modulus_equation_three
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.PrintedPredictedDistanceModulusEquationThree := by
  rcases inference with
    ⟨_distance, _modelSetup, _frwLuminosityDistanceFormula,
      predictedDistanceModulusFormula, _chiSquareFormula,
      _likelihood, _referenceDisfavored,
      _preferredRegion, _positiveSignificance, _flatEstimates,
      _decelerationRelation, _printedDeceleration,
      _accelerationInterpretation, _accelerationSignificance,
      _decelerationEstimate, _posteriorEvidence⟩
  exact predictedDistanceModulusFormula

theorem established_inference_retains_calibration_normalization
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference)
    (cosmology : T.Cosmology) (supernova : T.Supernova)
    (selected : framework.SelectedCosmology cosmology)
    (member : supernova ∈ framework.fitSupernovae)
    (absoluteMagnitude : Real) :
    framework.CalibrationNormalizationAt cosmology supernova absoluteMagnitude :=
  framework.printed_frw_and_modulus_equations_retain_calibration_normalization
    (framework.established_inference_retains_printed_frw_luminosity_distance_equation_two inference)
    (framework.established_inference_retains_printed_predicted_distance_modulus_equation_three inference)
    cosmology supernova selected member absoluteMagnitude

theorem established_inference_uses_selected_geometric_distances_in_the_likelihood
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference)
    (method : DistanceMethod) (parameters : StandardCandlePosterior.Parameters × Real)
    (allowed : parameters ∈ framework.allowedPosteriorParameters) :
    0 ≤ (framework.posteriorLikelihood method).chiSquare parameters ∧
      (framework.posteriorLikelihood method).chiSquare parameters =
        framework.geometryBasedChiSquare method parameters := by
  apply framework.predicted_distances_determine_method_chi_square
    (framework.established_inference_retains_printed_predicted_distance_modulus_equation_three inference)
    method _ parameters allowed
  exact ((framework.established_inference_retains_the_method_likelihood_representation inference).2.2.2 method).2.2.2.1

theorem established_inference_retains_printed_chi_square_equation_four
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.PrintedChiSquareEquationFour := by
  rcases inference with
    ⟨_distance, _modelSetup, _frwLuminosityDistanceFormula,
      _predictedDistanceModulusFormula, chiSquareFormula,
      _likelihood, _referenceDisfavored,
      _preferredRegion, _positiveSignificance, _flatEstimates,
      _decelerationRelation, _printedDeceleration,
      _accelerationInterpretation, _accelerationSignificance,
      _decelerationEstimate, _posteriorEvidence⟩
  exact chiSquareFormula

theorem established_inference_retains_printed_two_component_deceleration_equation
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.PrintedTwoComponentDecelerationEquation := by
  rcases inference with
    ⟨_distance, _modelSetup, _frwLuminosityDistanceFormula,
      _predictedDistanceModulusFormula, _chiSquareFormula,
      _likelihood, _referenceDisfavored,
      _preferredRegion, _positiveSignificance, _flatEstimates,
      _decelerationRelation, printedDeceleration,
      _accelerationInterpretation, _accelerationSignificance,
      _decelerationEstimate, _posteriorEvidence⟩
  exact printedDeceleration

theorem scoped_fit_retains_the_nonnegative_and_nonbouncing_domain
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.nonnegativeMatterDomainRetainedAt
        framework.frwModelFamily framework.observationalRegime ∧
      framework.bouncingNoBigBangRegionExcludedAt
        framework.frwModelFamily framework.observationalRegime := by
  rcases inference.2.1 with
    ⟨_familySelected, _familyValid, _referenceSelected,
      _referenceNonaccelerating, matterDomain, bouncingDomain,
      _gaussianLikelihood, _peculiarVelocity, _marginalizedScale⟩
  exact ⟨matterDomain, bouncingDomain⟩

def RobustnessAssessmentCalculation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedCosmologicalInference →
    framework.twoDistanceMethodsAgreeOnSignAt
        framework.distanceCalibration framework.likelihoodFit
          framework.observationalRegime ∧
      framework.uncertainObjectExclusionPreservesConclusionAt
          framework.uncertainHighestRedshiftObject framework.likelihoodFit
            framework.observationalRegime ∧
        framework.highConfidenceSamplePreservesConclusionAt
            framework.spectroscopicSample framework.likelihoodFit
              framework.observationalRegime ∧
          framework.namedSystematicsAssessedAt
              framework.systematicAssessment framework.distanceData
                framework.likelihoodFit framework.observationalRegime ∧
            framework.assessedSystematicsFailToReconcileReferenceAt
                framework.systematicAssessment framework.lambdaZeroReference
                  framework.likelihoodFit framework.observationalRegime ∧
              framework.conclusionRobustToAssessedSystematicsAt
                  framework.systematicAssessment
                    framework.accelerationInterpretation
                      framework.observationalRegime ∧
                framework.evolutionRemainsSeriousConcernAt
                  framework.systematicAssessment framework.observationalRegime ∧
                  ¬framework.allPossibleSystematicsExcludedAt
                    framework.systematicAssessment framework.observationalRegime

def EstablishedRobustnessAssessment
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedCosmologicalInference ∧
    framework.twoDistanceMethodsAgreeOnSignAt
          framework.distanceCalibration framework.likelihoodFit
            framework.observationalRegime ∧
        framework.uncertainObjectExclusionPreservesConclusionAt
            framework.uncertainHighestRedshiftObject framework.likelihoodFit
              framework.observationalRegime ∧
          framework.highConfidenceSamplePreservesConclusionAt
              framework.spectroscopicSample framework.likelihoodFit
                framework.observationalRegime ∧
            framework.namedSystematicsAssessedAt
                framework.systematicAssessment framework.distanceData
                  framework.likelihoodFit framework.observationalRegime ∧
              framework.assessedSystematicsFailToReconcileReferenceAt
                  framework.systematicAssessment framework.lambdaZeroReference
                    framework.likelihoodFit framework.observationalRegime ∧
                framework.conclusionRobustToAssessedSystematicsAt
                    framework.systematicAssessment
                      framework.accelerationInterpretation
                        framework.observationalRegime ∧
                  framework.evolutionRemainsSeriousConcernAt
                    framework.systematicAssessment framework.observationalRegime ∧
                    ¬framework.allPossibleSystematicsExcludedAt
                      framework.systematicAssessment framework.observationalRegime

theorem assessed_systematics_preserve_preference_but_not_exhaustive_certainty
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference)
    (calculation : framework.RobustnessAssessmentCalculation) :
    framework.EstablishedRobustnessAssessment :=
  ⟨inference, calculation inference⟩

def ConsequenceCalculation
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedCosmologicalInference →
    framework.ageCalculatedFromFittedParametersAt
        framework.dynamicalAgeEstimate framework.likelihoodFit
          framework.frwModelFamily framework.observationalRegime ∧
      framework.ageRetainsDistanceScaleSystematicAt
          framework.dynamicalAgeEstimate framework.observationalRegime ∧
        framework.dynamicalAgeEstimateGyrAt
            framework.dynamicalAgeEstimate (71 / 5 : ℚ) (3 / 2 : ℚ)
              framework.observationalRegime ∧
          framework.eternalExpansionCalculatedAt
            framework.eternalExpansionFate framework.likelihoodFit
              framework.frwModelFamily framework.observationalRegime ∧
            framework.eternalExpansionSignificanceRangeAt
                framework.eternalExpansionFate (3 : ℚ) (4 : ℚ)
                  framework.observationalRegime ∧
              framework.ageAndFateAreDistinctFromAccelerationAt
                framework.dynamicalAgeEstimate framework.eternalExpansionFate
                  framework.accelerationInterpretation
                    framework.observationalRegime

def EstablishedCosmologicalConsequences
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedCosmologicalInference ∧
    framework.ageCalculatedFromFittedParametersAt
          framework.dynamicalAgeEstimate framework.likelihoodFit
            framework.frwModelFamily framework.observationalRegime ∧
        framework.ageRetainsDistanceScaleSystematicAt
            framework.dynamicalAgeEstimate framework.observationalRegime ∧
          framework.dynamicalAgeEstimateGyrAt
              framework.dynamicalAgeEstimate (71 / 5 : ℚ) (3 / 2 : ℚ)
                framework.observationalRegime ∧
            framework.eternalExpansionCalculatedAt
              framework.eternalExpansionFate framework.likelihoodFit
                framework.frwModelFamily framework.observationalRegime ∧
              framework.eternalExpansionSignificanceRangeAt
                  framework.eternalExpansionFate (3 : ℚ) (4 : ℚ)
                    framework.observationalRegime ∧
                framework.ageAndFateAreDistinctFromAccelerationAt
                  framework.dynamicalAgeEstimate framework.eternalExpansionFate
                    framework.accelerationInterpretation
                      framework.observationalRegime

theorem fitted_parameters_yield_separate_age_and_fate_consequences
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference)
    (calculation : framework.ConsequenceCalculation) :
    framework.EstablishedCosmologicalConsequences :=
  ⟨inference, calculation inference⟩

theorem established_inference_retains_reported_quantitative_results
    (framework : SupernovaAccelerationFramework T)
    (inference : framework.EstablishedCosmologicalInference) :
    framework.positiveLambdaSignificanceRangeAt
        framework.likelihoodFit (3 : ℚ) (4 : ℚ)
          framework.observationalRegime ∧
      framework.flatLambdaMethodEstimatesAt
          framework.likelihoodFit (17 / 25 : ℚ) (1 / 10 : ℚ)
            (21 / 25 : ℚ) (9 / 100 : ℚ)
              framework.observationalRegime ∧
        framework.currentAccelerationSignificanceRangeAt
            framework.likelihoodFit (14 / 5 : ℚ) (39 / 10 : ℚ)
              framework.observationalRegime ∧
          framework.decelerationEstimateAt
            framework.likelihoodFit (-1 : ℚ) (2 / 5 : ℚ)
              framework.observationalRegime := by
  rcases inference with
    ⟨_distance, _model, _frwLuminosityDistanceFormula,
      _distanceModulusFormula, _chiSquareFormula, _likelihood, _reference,
      _positive, positiveSignificance, flatEstimates, _decelerationRelation,
      _printedDeceleration, _acceleration, accelerationSignificance,
      decelerationEstimate, _posteriorEvidence⟩
  exact
    ⟨positiveSignificance, flatEstimates, accelerationSignificance,
      decelerationEstimate⟩

theorem established_consequences_retain_reported_age
    (framework : SupernovaAccelerationFramework T)
    (consequences : framework.EstablishedCosmologicalConsequences) :
    framework.dynamicalAgeEstimateGyrAt
          framework.dynamicalAgeEstimate (71 / 5 : ℚ) (3 / 2 : ℚ)
            framework.observationalRegime ∧
      framework.eternalExpansionSignificanceRangeAt
        framework.eternalExpansionFate (3 : ℚ) (4 : ℚ)
          framework.observationalRegime := by
  rcases consequences with
    ⟨_inference, _ageCalculated, _scaleSystematic, reportedAge,
      _eternalExpansion, eternalSignificance, _distinct⟩
  exact ⟨reportedAge, eternalSignificance⟩

def CompletePaperResult
    (framework : SupernovaAccelerationFramework T) : Prop :=
  framework.EstablishedDistanceData ∧
    framework.EstablishedCosmologicalInference ∧
      framework.EstablishedRobustnessAssessment ∧
        framework.EstablishedCosmologicalConsequences

theorem paper_conclusions_from_distinct_observation_fit_robustness_and_consequence_routes
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment)
    (consequences : framework.EstablishedCosmologicalConsequences) :
    framework.CompletePaperResult :=
  ⟨distance, inference, robustness, consequences⟩

/-! ## Shared standard-candle acceleration-inference adapter -/

def toSharedStandardCandleAccelerationContext
    (framework : SupernovaAccelerationFramework T) :
    StandardCandleAccelerationInferenceContext
      T.Description T.Sample T.Calibration T.DistanceData T.Cosmology T.Fit
        T.SystematicAssessment T.Interpretation T.Regime where
  selectedDescription := framework.description
  selectedSample := framework.spectroscopicSample
  selectedCalibration := framework.distanceCalibration
  selectedObservation := framework.distanceData
  selectedModelFamily := framework.frwModelFamily
  selectedReferenceModel := framework.lambdaZeroReference
  selectedFit := framework.likelihoodFit
  selectedSystematicAssessment := framework.systematicAssessment
  selectedAccelerationInterpretation := framework.accelerationInterpretation
  selectedRegime := framework.observationalRegime
  descriptionValidAt := framework.descriptionValidAt
  sampleSelectedAt := fun sample regime =>
    framework.observationalSampleConstructedAt
      sample framework.spectra framework.photometry regime
  standardCandleCalibrationAppliedAt := fun calibration sample regime =>
    framework.crossBandCorrectionsCalculatedAt
        calibration framework.photometry sample regime ∧
      framework.twoLightCurveMethodsAppliedAt
        calibration framework.photometry sample regime
  magnitudeRedshiftDataConstructedAt :=
    fun observation calibration sample regime =>
      framework.luminosityDistancesDerivedAt
          observation calibration sample regime ∧
        framework.distanceUncertaintiesAssignedAt observation sample regime
  evidenceAccessibleAt := fun observation regime =>
    framework.distanceUncertaintiesAssignedAt
      observation framework.spectroscopicSample regime
  evidenceObtainsAt := fun observation regime =>
    framework.luminosityDistancesDerivedAt
      observation framework.distanceCalibration framework.spectroscopicSample
        regime
  modelFamilyValidAt := fun model regime =>
    framework.frwLuminosityDistanceFamilySelectedAt model regime ∧
      framework.modelFamilyValidForSelectedRedshiftsAt
          model framework.highRedshiftWindow regime ∧
        framework.nonnegativeMatterDomainRetainedAt model regime ∧
          framework.bouncingNoBigBangRegionExcludedAt model regime
  referenceModelSelectedAt := framework.lambdaZeroReferenceModelAt
  referenceModelNonacceleratingAt :=
    framework.referenceModelNonacceleratingAt
  modelFamilyFitCalculatedAt := framework.likelihoodCalculatedAt
  evidenceSupportsModelFamilyAt := fun observation model regime =>
    framework.likelihoodCalculatedAt
        framework.likelihoodFit observation model regime ∧
      framework.positiveLambdaRegionPreferredAt
        framework.likelihoodFit model regime
  referenceModelDisfavoredAt := framework.lambdaZeroReferenceDisfavoredAt
  preferredFitRegionCalculatedAt := fun fit model regime =>
    framework.positiveLambdaRegionPreferredAt fit model regime ∧
      framework.AccelerationPosteriorEvidence
  fitRegionSupportsAccelerationAt := fun fit model interpretation regime =>
    framework.twoComponentDecelerationRelationAt
        interpretation model regime ∧
      framework.AccelerationPosteriorEvidence ∧
      framework.fitPreferenceInterpretedAsCurrentAccelerationAt
        interpretation fit model regime
  evidenceIndicatesAccelerationAt := fun _ interpretation regime =>
    framework.AccelerationPosteriorEvidence ∧
    framework.fitPreferenceInterpretedAsCurrentAccelerationAt
      interpretation framework.likelihoodFit framework.frwModelFamily regime
  identifiedSystematicsAssessedAt :=
    fun assessment observation fit regime =>
      framework.namedSystematicsAssessedAt
          assessment observation fit regime ∧
        framework.assessedSystematicsFailToReconcileReferenceAt
          assessment framework.lambdaZeroReference fit regime
  resultRobustToAssessedSystematicsAt :=
    framework.conclusionRobustToAssessedSystematicsAt
  unquantifiedAlternativesRemainAt := fun assessment regime =>
    framework.evolutionRemainsSeriousConcernAt assessment regime ∧
      ¬framework.allPossibleSystematicsExcludedAt assessment regime

def selectedStandardCandleAccelerationModel
    (framework : SupernovaAccelerationFramework T) :
    StandardCandleAccelerationInferenceModel
      T.Description T.Sample T.Calibration T.DistanceData T.Cosmology T.Fit
        T.SystematicAssessment T.Interpretation T.Regime :=
  framework.toSharedStandardCandleAccelerationContext.modelAt

theorem shared_standard_candle_model_retains_paper_semantics
    (framework : SupernovaAccelerationFramework T) :
    framework.toSharedStandardCandleAccelerationContext
      |>.SelectedStandardCandleSemanticsAt
        framework.selectedStandardCandleAccelerationModel :=
  rfl

theorem riess_inputs_realize_selected_standard_candle_setup
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (modelSetup : framework.CosmologicalModelSetup) :
    framework.toSharedStandardCandleAccelerationContext
      |>.SelectedStandardCandleSetupAt
        framework.selectedStandardCandleAccelerationModel := by
  rcases distance with
    ⟨observationalSetup, _printedDistanceDefinition, crossBand, _phaseAndColor,
      _consistentTreatment, twoMethods, _snapshotQualification,
      luminosityDistances, distanceUncertainties, _distanceExcess⟩
  rcases observationalSetup with
    ⟨valid, _newCount, _spectroscopicCount, _nearbyCount, _window,
      _classified, _redshifts, _calibratedPhotometry, _hostSubtraction,
      _excluded, sampleConstructed⟩
  rcases modelSetup with
    ⟨familySelected, familyValid, referenceSelected,
      referenceNonaccelerating, matterDomain, bouncingDomain,
      _gaussianLikelihood, _peculiarVelocity, _marginalizedScale⟩
  exact
    ⟨framework.shared_standard_candle_model_retains_paper_semantics,
      ⟨⟨valid, sampleConstructed, ⟨crossBand, twoMethods⟩,
          ⟨luminosityDistances, distanceUncertainties⟩,
          distanceUncertainties, luminosityDistances⟩,
        ⟨⟨familySelected, familyValid, matterDomain, bouncingDomain⟩,
          referenceSelected, referenceNonaccelerating⟩⟩⟩

theorem paper_results_make_shared_standard_candle_route_applicable
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.StandardCandleAccelerationRouteApplicableAt
        framework.selectedStandardCandleAccelerationModel := by
  let context := framework.toSharedStandardCandleAccelerationContext
  let model := framework.selectedStandardCandleAccelerationModel
  have selectedSetup :=
    framework.riess_inputs_realize_selected_standard_candle_setup
      distance inference.2.1
  rcases inference with
    ⟨_distanceAgain, _modelSetup, _frwLuminosityDistanceFormula,
      _distanceModulusFormula, _chiSquareFormula, likelihood,
      referenceDisfavored, preferredRegion, _positiveSignificance,
      _flatEstimates, decelerationRelation, _printedDeceleration,
      accelerationInterpretation,
      _accelerationSignificance, _decelerationEstimate, posteriorEvidence⟩
  rcases robustness with
    ⟨_inferenceAgain, _methodsAgree,
      _exclusionStable, _confidenceSample, namedSystematics,
      referenceStillDisfavored, robustToAssessed, evolutionConcern,
      alternativesNotExcluded⟩
  have fitCalculation : context.CosmologicalFitCalculationAt model := by
    intro _
    exact
      ⟨likelihood, ⟨likelihood, preferredRegion⟩,
        referenceDisfavored, ⟨preferredRegion, posteriorEvidence⟩⟩
  have acceleration :
      context.AccelerationInterpretationCalculationAt model := by
    intro _
    exact
      ⟨⟨decelerationRelation, posteriorEvidence, accelerationInterpretation⟩,
        ⟨posteriorEvidence, accelerationInterpretation⟩⟩
  have systematicAssessment :
      context.RobustnessAssessmentCalculationAt model := by
    intro _
    exact
      ⟨⟨namedSystematics, referenceStillDisfavored⟩,
        robustToAssessed, ⟨evolutionConcern, alternativesNotExcluded⟩⟩
  exact context.inputs_make_standard_candle_acceleration_route_applicable
    selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2 fitCalculation
      acceleration systematicAssessment

/-!
Execute the Riess route from raw observational, reduction, fit,
interpretation, and robustness premises. No established distance, fit, or
terminal shared inference is accepted as an input.
-/
theorem riess_calculation_stages_make_shared_standard_candle_route_applicable
    (framework : SupernovaAccelerationFramework T)
    (observationalSetup : framework.ObservationalSampleSetup)
    (distanceCalculation : framework.DistanceReductionCalculation)
    (luminosityDistanceDefinition :
      framework.PrintedLuminosityDistanceDefinitionOne)
    (modelSetup : framework.CosmologicalModelSetup)
    (fitCalculation : framework.CosmologicalFitCalculation)
    (posteriorCalculation : framework.AccelerationPosteriorCalculation)
    (frwLuminosityDistanceFormula :
      framework.PrintedFRWLuminosityDistanceEquationTwo)
    (predictedDistanceModulusFormula :
      framework.PrintedPredictedDistanceModulusEquationThree)
    (chiSquareFormula :
      framework.PrintedChiSquareEquationFour)
    (decelerationRelation :
      framework.twoComponentDecelerationRelationAt
        framework.accelerationInterpretation framework.frwModelFamily
          framework.observationalRegime)
    (printedDeceleration :
      framework.PrintedTwoComponentDecelerationEquation)
    (interpretation : framework.AccelerationInterpretationBridge)
    (robustnessCalculation : framework.RobustnessAssessmentCalculation) :
    framework.toSharedStandardCandleAccelerationContext
      |>.StandardCandleAccelerationRouteApplicableAt
        framework.selectedStandardCandleAccelerationModel := by
  have distance :=
    framework.calibrated_light_curves_establish_distance_data
      observationalSetup distanceCalculation luminosityDistanceDefinition
  have inference :=
    framework
      |>.scoped_likelihood_and_two_component_bridge_establish_acceleration_preference
        distance modelSetup fitCalculation posteriorCalculation frwLuminosityDistanceFormula
          predictedDistanceModulusFormula chiSquareFormula
            decelerationRelation printedDeceleration interpretation
  have robustness :=
    framework
      |>.assessed_systematics_preserve_preference_but_not_exhaustive_certainty
        inference robustnessCalculation
  exact framework.paper_results_make_shared_standard_candle_route_applicable
    distance inference robustness

/-- The raw Riess route retained by the source-sensitive explanation. -/
def riessStandardCandleAccelerationDerivationObtains
    (framework : SupernovaAccelerationFramework T) :
    RiessStandardCandleAccelerationDerivation -> Prop
  | .mlcsTemplateSnapshotDistanceLikelihoodDecelerationAndRobustness =>
      framework.ObservationalSampleSetup ∧
        framework.DistanceReductionCalculation ∧
          framework.PrintedLuminosityDistanceDefinitionOne ∧
            framework.CosmologicalModelSetup ∧
              framework.CosmologicalFitCalculation ∧
                framework.AccelerationPosteriorCalculation ∧
                framework.PrintedFRWLuminosityDistanceEquationTwo ∧
                  framework.PrintedPredictedDistanceModulusEquationThree ∧
                    framework.PrintedChiSquareEquationFour ∧
                      framework.twoComponentDecelerationRelationAt
                          framework.accelerationInterpretation
                            framework.frwModelFamily framework.observationalRegime ∧
                        framework.PrintedTwoComponentDecelerationEquation ∧
                          framework.AccelerationInterpretationBridge ∧
                            framework.RobustnessAssessmentCalculation

/-!
Riess's source route begins with classified photometry and executes the
MLCS/template/snapshot distance reduction, scoped FRW likelihood, separate
two-component deceleration interpretation, and qualified systematic
assessment before invoking the shared source explanation.
-/
theorem
    two_method_distance_likelihood_realizes_source_structural_acceleration_explanation
    (framework : SupernovaAccelerationFramework T)
    (observationalSetup : framework.ObservationalSampleSetup)
    (distanceCalculation : framework.DistanceReductionCalculation)
    (luminosityDistanceDefinition :
      framework.PrintedLuminosityDistanceDefinitionOne)
    (modelSetup : framework.CosmologicalModelSetup)
    (fitCalculation : framework.CosmologicalFitCalculation)
    (posteriorCalculation : framework.AccelerationPosteriorCalculation)
    (frwLuminosityDistanceFormula :
      framework.PrintedFRWLuminosityDistanceEquationTwo)
    (predictedDistanceModulusFormula :
      framework.PrintedPredictedDistanceModulusEquationThree)
    (chiSquareFormula :
      framework.PrintedChiSquareEquationFour)
    (decelerationRelation :
      framework.twoComponentDecelerationRelationAt
        framework.accelerationInterpretation framework.frwModelFamily
          framework.observationalRegime)
    (printedDeceleration :
      framework.PrintedTwoComponentDecelerationEquation)
    (interpretation : framework.AccelerationInterpretationBridge)
    (robustnessCalculation : framework.RobustnessAssessmentCalculation) :
    framework.toSharedStandardCandleAccelerationContext
      |>.RouteSourceStructuralStandardCandleAccelerationExplanationAt
        framework.selectedStandardCandleAccelerationModel
          .mlcsTemplateSnapshotDistanceLikelihoodDecelerationAndRobustness
            framework.riessStandardCandleAccelerationDerivationObtains := by
  have applicable :=
    framework
      |>.riess_calculation_stages_make_shared_standard_candle_route_applicable
        observationalSetup distanceCalculation luminosityDistanceDefinition
          modelSetup fitCalculation posteriorCalculation frwLuminosityDistanceFormula
            predictedDistanceModulusFormula chiSquareFormula
              decelerationRelation printedDeceleration interpretation
                robustnessCalculation
  have sourceRealized :
      framework.riessStandardCandleAccelerationDerivationObtains
        .mlcsTemplateSnapshotDistanceLikelihoodDecelerationAndRobustness :=
    ⟨observationalSetup, distanceCalculation, luminosityDistanceDefinition,
      modelSetup, fitCalculation, posteriorCalculation, frwLuminosityDistanceFormula,
      predictedDistanceModulusFormula, chiSquareFormula,
      decelerationRelation, printedDeceleration, interpretation,
      robustnessCalculation⟩
  exact
    framework.toSharedStandardCandleAccelerationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_standard_candle_acceleration_explanation
        .mlcsTemplateSnapshotDistanceLikelihoodDecelerationAndRobustness
          framework.riessStandardCandleAccelerationDerivationObtains
            sourceRealized applicable

theorem paper_results_realize_shared_standard_candle_acceleration_inference
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.EstablishedStandardCandleAccelerationInferenceAt
        framework.selectedStandardCandleAccelerationModel :=
  framework.toSharedStandardCandleAccelerationContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      (framework.paper_results_make_shared_standard_candle_route_applicable
        distance inference robustness)

/--
Sections 4-6 of the original author manuscript (PDF pp. 11-27) realize the
direct shared proposition: calibrated distance evidence supports a scoped FRW
fit, the selected nonaccelerating reference is disfavored, the fit is
interpreted as current acceleration, and assessed robustness retains
unquantified alternatives.
-/
theorem riess_results_exhibit_nonvacuous_shared_standard_candle_acceleration_inference
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment) :
    framework.selectedStandardCandleAccelerationModel
      |>.NonvacuousStandardCandleAccelerationInferenceAt :=
  framework.toSharedStandardCandleAccelerationContext
    |>.established_inference_exhibits_nonvacuous_standard_candle_acceleration_inference
      (framework.paper_results_realize_shared_standard_candle_acceleration_inference
        distance inference robustness)

def OpenScopedAccelerationUncertaintyAssessment
    (framework : SupernovaAccelerationFramework T) : Prop :=
  let model := framework.selectedStandardCandleAccelerationModel
  model.toUncertaintyAssessmentContext.OpenScopedUncertaintyAssessmentAt
    StandardCandleAccelerationInferenceModel.selectedStandardCandleUncertaintySource
      model.systematicAssessment
        model.systematicAssessment model.accelerationInterpretation model.regime

theorem paper_results_realize_open_scoped_uncertainty_assessment
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment) :
    framework.OpenScopedAccelerationUncertaintyAssessment := by
  unfold OpenScopedAccelerationUncertaintyAssessment
  exact
    framework.selectedStandardCandleAccelerationModel
      |>.established_inference_realizes_open_scoped_uncertainty_assessment
        framework.toSharedStandardCandleAccelerationContext
          (framework
            |>.paper_results_realize_shared_standard_candle_acceleration_inference
              distance inference robustness)

def toStandardCandleAccelerationInterpretation
    (framework : SupernovaAccelerationFramework T) :
    StandardCandleAccelerationInferenceInterpretation
      RiessTheory RiessWorld T.Description T.Sample T.Calibration T.DistanceData
        T.Cosmology T.Fit T.SystematicAssessment T.Interpretation T.Regime where
  theoryUsesStandardCandleModel := fun theory model =>
    theory = .calibratedSupernovaCosmology ∧
      model = framework.selectedStandardCandleAccelerationModel
  standardCandleModelRepresentsWorld := fun model world =>
    world = .observedSupernovaUniverse ∧
      model = framework.selectedStandardCandleAccelerationModel
  theoryClaim := fun _ model claim =>
    framework.toSharedStandardCandleAccelerationContext.ClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedStandardCandleAccelerationContext.ClaimHoldsAt
      model claim

theorem standard_candle_model_inputs_establish_theory_model_grounding
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (modelSetup : framework.CosmologicalModelSetup) :
    framework.toSharedStandardCandleAccelerationContext
      |>.TheoryModelGroundingAt
        framework.toStandardCandleAccelerationInterpretation
        .calibratedSupernovaCosmology .observedSupernovaUniverse
        framework.selectedStandardCandleAccelerationModel := by
  apply framework.toSharedStandardCandleAccelerationContext
    |>.theory_model_inputs_establish_grounding
      framework.toStandardCandleAccelerationInterpretation
  · exact
      framework.riess_inputs_realize_selected_standard_candle_setup
        distance modelSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem paper_results_establish_grounded_shared_standard_candle_inference
    (framework : SupernovaAccelerationFramework T)
    (distance : framework.EstablishedDistanceData)
    (inference : framework.EstablishedCosmologicalInference)
    (robustness : framework.EstablishedRobustnessAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        framework.toStandardCandleAccelerationInterpretation
        .calibratedSupernovaCosmology .observedSupernovaUniverse
        framework.selectedStandardCandleAccelerationModel :=
  framework.toSharedStandardCandleAccelerationContext
    |>.established_and_grounding_establish_grounded_result
      (framework
        |>.paper_results_realize_shared_standard_candle_acceleration_inference
          distance inference robustness)
      (framework.standard_candle_model_inputs_establish_theory_model_grounding
        distance inference.2.1)

theorem grounded_standard_candle_result_transfers_every_shared_claim
    (framework : SupernovaAccelerationFramework T)
    (grounded :
      framework.toSharedStandardCandleAccelerationContext
        |>.TheoryModelGroundedStandardCandleAccelerationInferenceAt
          framework.toStandardCandleAccelerationInterpretation
          .calibratedSupernovaCosmology .observedSupernovaUniverse
          framework.selectedStandardCandleAccelerationModel) :
    forall claim,
      (framework.toSharedStandardCandleAccelerationContext
        |>.toTheoryModelContext
          framework.toStandardCandleAccelerationInterpretation
        |>.theoryEntails
          (StandardCandleAccelerationInferenceContext.standardCandleTheoryAt
            RiessTheory.calibratedSupernovaCosmology
            framework.selectedStandardCandleAccelerationModel)
          claim ()) ∧
      (framework.toSharedStandardCandleAccelerationContext
        |>.toTheoryModelContext
          framework.toStandardCandleAccelerationInterpretation
        |>.trueIn
          (StandardCandleAccelerationInferenceContext.standardCandleWorldAt
            RiessWorld.observedSupernovaUniverse
            framework.selectedStandardCandleAccelerationModel)
          claim ()) :=
  framework.toSharedStandardCandleAccelerationContext
    |>.grounded_inference_transfers_every_shared_claim grounded

namespace Countermodels

open PhysicsLogic.Framework.StandardCandleAccelerationInferenceCountermodels

noncomputable def independentLogDistanceReadout : PhysicalStandardCandleSourceReadout :=
  { physicalRiessDistanceLikelihoodReadout with luminosityDistanceMegaparsecValue := 200 }

/-- Keeping the entire printed modulus and weighted-residual arithmetic
while changing only its underlying distance must fail the source relation. -/
theorem an_independent_log_readout_does_not_realize_the_distance_modulus :
    (0 < independentLogDistanceReadout.luminosityDistanceMegaparsecValue ∧
      independentLogDistanceReadout.predictedDistanceModulusValue =
        5 * independentLogDistanceReadout.decimalLogLuminosityDistanceValue + 25 ∧
      independentLogDistanceReadout.weightedResidualContributionValue =
        independentLogDistanceReadout.distanceResidualValue ^ 2 /
          (independentLogDistanceReadout.observationalVarianceValue +
            independentLogDistanceReadout.peculiarVelocityVarianceValue)) ∧
    ¬PhysicalRiessDistanceModulusAndWeightedLikelihoodAt independentLogDistanceReadout := by
  constructor
  · norm_num [independentLogDistanceReadout, physicalRiessDistanceLikelihoodReadout,
      physicalRiessSpectroscopicSelectionReadout]
  · intro h
    have logValue : StandardCandleCalibration.decimalLog 200 = 2 := by
      simpa [independentLogDistanceReadout, physicalRiessDistanceLikelihoodReadout,
        physicalRiessSpectroscopicSelectionReadout] using h.2.2.2.2.2.1.symm
    have sameLog : Real.log (200 : Real) = Real.log 100 := by
      apply (div_left_inj' (ne_of_gt (Real.log_pos (by norm_num : (1 : Real) < 10)))).mp
      change StandardCandleCalibration.decimalLog 200 = StandardCandleCalibration.decimalLog 100
      rw [logValue, StandardCandleCalibration.Calibration.decimal_log_of_one_hundred]
    have sameDistance := Real.log_injOn_pos (by norm_num : (0 : Real) < 200)
      (by norm_num : (0 : Real) < 100) sameLog
    norm_num at sameDistance

structure ReducedLuminosityDistanceModel where
  intrinsicLuminosity : Real
  observedFlux : Real
  reportedDistance : Real

def hasNamedLuminosityDistance
    (model : ReducedLuminosityDistanceModel) : Prop :=
  0 ≤ model.intrinsicLuminosity ∧ 0 < model.observedFlux

def realizesPrintedLuminosityDistanceDefinition
    (model : ReducedLuminosityDistanceModel) : Prop :=
  model.reportedDistance =
    Real.sqrt
      (model.intrinsicLuminosity /
        (4 * Real.pi * model.observedFlux))

def wrongPrintedLuminosityDistance :
    ReducedLuminosityDistanceModel where
  intrinsicLuminosity := 0
  observedFlux := 1
  reportedDistance := 1

theorem named_luminosity_distance_does_not_supply_printed_definition_one :
    hasNamedLuminosityDistance wrongPrintedLuminosityDistance ∧
      ¬realizesPrintedLuminosityDistanceDefinition
        wrongPrintedLuminosityDistance := by
  norm_num [hasNamedLuminosityDistance,
    realizesPrintedLuminosityDistanceDefinition,
    wrongPrintedLuminosityDistance]

structure ReducedFRWLuminosityDistanceModel where
  speedOfLight : Real
  hubbleConstant : Real
  redshift : Real
  curvatureDensity : Real
  radialIntegral : Real
  reportedDistance : Real

def hasNamedFRWLuminosityDistanceRelation
    (model : ReducedFRWLuminosityDistanceModel) : Prop :=
  0 < model.speedOfLight ∧
    0 < model.hubbleConstant ∧
      0 ≤ model.redshift ∧ 0 ≤ model.radialIntegral

noncomputable def reducedFRWSinnValue
    (model : ReducedFRWLuminosityDistanceModel)
    (argument : Real) : Real :=
  if 0 < model.curvatureDensity then Real.sinh argument
  else Real.sin argument

def realizesPrintedFRWLuminosityDistanceEquationTwo
    (model : ReducedFRWLuminosityDistanceModel) : Prop :=
  (model.curvatureDensity ≠ 0 →
      model.reportedDistance =
        model.speedOfLight * model.hubbleConstant⁻¹ *
          (1 + model.redshift) *
            (1 / Real.sqrt (abs model.curvatureDensity)) *
              reducedFRWSinnValue model
                (Real.sqrt (abs model.curvatureDensity) *
                  model.radialIntegral)) ∧
    (model.curvatureDensity = 0 →
      model.reportedDistance =
        model.speedOfLight * model.hubbleConstant⁻¹ *
          (1 + model.redshift) * model.radialIntegral)

def wrongPrintedFRWLuminosityDistance :
    ReducedFRWLuminosityDistanceModel where
  speedOfLight := 1
  hubbleConstant := 1
  redshift := 0
  curvatureDensity := 1
  radialIntegral := 0
  reportedDistance := 1

theorem named_frw_distance_relation_does_not_supply_printed_equation_two :
    hasNamedFRWLuminosityDistanceRelation
        wrongPrintedFRWLuminosityDistance ∧
      ¬realizesPrintedFRWLuminosityDistanceEquationTwo
        wrongPrintedFRWLuminosityDistance := by
  norm_num [hasNamedFRWLuminosityDistanceRelation,
    realizesPrintedFRWLuminosityDistanceEquationTwo,
    reducedFRWSinnValue, wrongPrintedFRWLuminosityDistance]

structure ReducedPredictedDistanceModulusModel where
  luminosityDistance : Real
  predictedDistanceModulus : Real

def hasNamedPredictedDistanceModulusRelation
    (model : ReducedPredictedDistanceModulusModel) : Prop :=
  0 < model.luminosityDistance

def realizesPrintedPredictedDistanceModulusEquationThree
    (model : ReducedPredictedDistanceModulusModel) : Prop :=
  0 < model.luminosityDistance ∧
    model.predictedDistanceModulus =
      5 * (Real.log model.luminosityDistance / Real.log 10) + 25

def wrongPrintedPredictedDistanceModulus :
    ReducedPredictedDistanceModulusModel where
  luminosityDistance := 1
  predictedDistanceModulus := 0

theorem named_distance_modulus_relation_does_not_supply_printed_equation_three :
    hasNamedPredictedDistanceModulusRelation
        wrongPrintedPredictedDistanceModulus ∧
      ¬realizesPrintedPredictedDistanceModulusEquationThree
        wrongPrintedPredictedDistanceModulus := by
  norm_num [hasNamedPredictedDistanceModulusRelation,
    realizesPrintedPredictedDistanceModulusEquationThree,
    wrongPrintedPredictedDistanceModulus]

structure ReducedChiSquareModel where
  predictedDistanceModulus : Real
  observedDistanceModulus : Real
  distanceModulusUncertainty : Real
  peculiarVelocityDispersion : Real
  chiSquare : Real

def hasNamedChiSquareRelation
    (model : ReducedChiSquareModel) : Prop :=
  0 <
    model.distanceModulusUncertainty ^ 2 +
      model.peculiarVelocityDispersion ^ 2

def realizesPrintedChiSquareEquationFour
    (model : ReducedChiSquareModel) : Prop :=
  0 <
      model.distanceModulusUncertainty ^ 2 +
        model.peculiarVelocityDispersion ^ 2 ∧
    model.chiSquare =
      (model.predictedDistanceModulus - model.observedDistanceModulus) ^ 2 /
        (model.distanceModulusUncertainty ^ 2 +
          model.peculiarVelocityDispersion ^ 2)

def wrongPrintedChiSquare :
    ReducedChiSquareModel where
  predictedDistanceModulus := 0
  observedDistanceModulus := 0
  distanceModulusUncertainty := 1
  peculiarVelocityDispersion := 0
  chiSquare := 1

theorem named_chi_square_relation_does_not_supply_printed_equation_four :
    hasNamedChiSquareRelation wrongPrintedChiSquare ∧
      ¬realizesPrintedChiSquareEquationFour wrongPrintedChiSquare := by
  norm_num [hasNamedChiSquareRelation,
    realizesPrintedChiSquareEquationFour, wrongPrintedChiSquare]

structure ReducedTwoComponentDecelerationModel where
  matterDensity : Real
  lambdaDensity : Real
  decelerationParameter : Real

def hasNamedTwoComponentDecelerationRelation
    (model : ReducedTwoComponentDecelerationModel) : Prop :=
  0 ≤ model.matterDensity

def realizesPrintedTwoComponentDecelerationEquation
    (model : ReducedTwoComponentDecelerationModel) : Prop :=
  model.decelerationParameter =
    model.matterDensity / 2 - model.lambdaDensity

def wrongPrintedTwoComponentDeceleration :
    ReducedTwoComponentDecelerationModel where
  matterDensity := 0
  lambdaDensity := 0
  decelerationParameter := 1

theorem named_deceleration_relation_does_not_supply_printed_two_component_equation :
    hasNamedTwoComponentDecelerationRelation
        wrongPrintedTwoComponentDeceleration ∧
      ¬realizesPrintedTwoComponentDecelerationEquation
        wrongPrintedTwoComponentDeceleration := by
  norm_num [hasNamedTwoComponentDecelerationRelation,
    realizesPrintedTwoComponentDecelerationEquation,
    wrongPrintedTwoComponentDeceleration]

def vacuousStandardCandleContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  PhysicsLogic.Framework.StandardCandleAccelerationInferenceCountermodels.outputsWithoutSelectedSetupContext

def vacuousStandardCandleModel := vacuousStandardCandleContext.modelAt

/--
The shared standard-candle model makes all three Riess-style fit,
interpretation, and robustness contracts vacuous when observational validity
is absent; none of the selected setup, route, or terminal inference follows.
-/
theorem vacuous_calculation_does_not_establish_terminal_result :
    vacuousStandardCandleContext.SelectedStandardCandleSemanticsAt
        vacuousStandardCandleModel ∧
      vacuousStandardCandleContext.CosmologicalFitCalculationAt
          vacuousStandardCandleModel ∧
        vacuousStandardCandleContext.AccelerationInterpretationCalculationAt
            vacuousStandardCandleModel ∧
          vacuousStandardCandleContext.RobustnessAssessmentCalculationAt
              vacuousStandardCandleModel ∧
            ¬vacuousStandardCandleContext.SelectedStandardCandleSetupAt
                vacuousStandardCandleModel ∧
              ¬vacuousStandardCandleContext.StandardCandleAccelerationRouteApplicableAt
                  vacuousStandardCandleModel ∧
                ¬vacuousStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
                    vacuousStandardCandleModel ∧
                  ¬vacuousStandardCandleModel.NonvacuousStandardCandleAccelerationInferenceAt := by
  simpa [vacuousStandardCandleContext, vacuousStandardCandleModel] using
    PhysicsLogic.Framework.StandardCandleAccelerationInferenceCountermodels.a_vacuous_calculation_contract_does_not_establish_a_terminal_inference

structure ReducedRiessInferenceRouteModel where
  calibratedDistanceCount : Nat
  positiveVarianceCount : Nat
  admissibleFRWModelCount : Nat
  likelihoodEvaluationCount : Nat
  preferredRegionCount : Nat
  accelerationInterpretationCount : Nat
  preferredMatterDensityValue : Real
  preferredLambdaDensityValue : Real
  interpretedDecelerationValue : Real
  assessedSystematicCount : Nat
  unmodeledAlternativeCount : Nat

def calibratedDistancesAvailable
    (model : ReducedRiessInferenceRouteModel) : Prop :=
  0 < model.calibratedDistanceCount ∧
    model.calibratedDistanceCount ≤ model.positiveVarianceCount

def scopedCosmologicalFitAvailable
    (model : ReducedRiessInferenceRouteModel) : Prop :=
  0 < model.admissibleFRWModelCount ∧
    0 < model.likelihoodEvaluationCount ∧
      0 < model.preferredRegionCount

def accelerationBridgeAvailable
    (model : ReducedRiessInferenceRouteModel) : Prop :=
  0 < model.accelerationInterpretationCount ∧
    0 ≤ model.preferredMatterDensityValue ∧
      model.interpretedDecelerationValue =
        model.preferredMatterDensityValue / 2 -
          model.preferredLambdaDensityValue ∧
        model.interpretedDecelerationValue < 0

def qualifiedRobustnessAvailable
    (model : ReducedRiessInferenceRouteModel) : Prop :=
  0 < model.assessedSystematicCount

def systematicsExhaustive
    (model : ReducedRiessInferenceRouteModel) : Prop :=
  model.unmodeledAlternativeCount = 0

def calibrationWithoutFit : ReducedRiessInferenceRouteModel :=
  { calibratedDistanceCount := 15
    positiveVarianceCount := 15
    admissibleFRWModelCount := 1
    likelihoodEvaluationCount := 0
    preferredRegionCount := 0
    accelerationInterpretationCount := 0
    preferredMatterDensityValue := 2
    preferredLambdaDensityValue := 0
    interpretedDecelerationValue := 1
    assessedSystematicCount := 0
    unmodeledAlternativeCount := 1 }

theorem calibrated_distances_do_not_supply_a_cosmological_fit :
    calibratedDistancesAvailable calibrationWithoutFit ∧
      ¬scopedCosmologicalFitAvailable calibrationWithoutFit := by
  norm_num [calibratedDistancesAvailable, scopedCosmologicalFitAvailable,
    calibrationWithoutFit]

def fitWithoutBridge : ReducedRiessInferenceRouteModel :=
  { calibratedDistanceCount := 15
    positiveVarianceCount := 15
    admissibleFRWModelCount := 1
    likelihoodEvaluationCount := 1
    preferredRegionCount := 1
    accelerationInterpretationCount := 0
    preferredMatterDensityValue := 2
    preferredLambdaDensityValue := 0
    interpretedDecelerationValue := 1
    assessedSystematicCount := 0
    unmodeledAlternativeCount := 1 }

theorem a_preferred_parameter_region_does_not_by_itself_supply_acceleration :
    calibratedDistancesAvailable fitWithoutBridge ∧
      scopedCosmologicalFitAvailable fitWithoutBridge ∧
        ¬accelerationBridgeAvailable fitWithoutBridge := by
  norm_num [calibratedDistancesAvailable, scopedCosmologicalFitAvailable,
    accelerationBridgeAvailable, fitWithoutBridge]

def assessedButNotExhaustive : ReducedRiessInferenceRouteModel :=
  { calibratedDistanceCount := 15
    positiveVarianceCount := 15
    admissibleFRWModelCount := 1
    likelihoodEvaluationCount := 1
    preferredRegionCount := 1
    accelerationInterpretationCount := 1
    preferredMatterDensityValue := 2
    preferredLambdaDensityValue := 2
    interpretedDecelerationValue := -1
    assessedSystematicCount := 6
    unmodeledAlternativeCount := 1 }

theorem robustness_to_named_systematics_does_not_exclude_every_alternative :
    scopedCosmologicalFitAvailable assessedButNotExhaustive ∧
      accelerationBridgeAvailable assessedButNotExhaustive ∧
        qualifiedRobustnessAvailable assessedButNotExhaustive ∧
          ¬systematicsExhaustive assessedButNotExhaustive := by
  norm_num [scopedCosmologicalFitAvailable, accelerationBridgeAvailable,
    qualifiedRobustnessAvailable, systematicsExhaustive,
    assessedButNotExhaustive]

end Countermodels

end SupernovaAccelerationFramework

end PhysicsLogic.Papers.RiessEtAl1998
