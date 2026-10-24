import PhysicsLogic.Framework.StandardCandleAccelerationInference
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Perlmutter et al. 1999

This module parses the original `astro-ph/9812133v1` paper
*Measurements of Omega and Lambda from 42 High-Redshift Supernovae*.

The formalization separates sample construction, supernova standardization,
the simultaneous FRW fit, the primary Fit C selection, identified-systematic
robustness, residual loopholes, and cosmological interpretation. Empirical and
numerical work is explicit theorem input rather than hidden global axioms.
The source-sensitive shared adapter begins from the raw sample,
standardization, Fit A/B/C, interpretation, and systematic-refit calculations
rather than an established cosmological endpoint.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PerlmutterEtAl1999

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe u

structure PerlmutterTypes where
  Description : Type u
  Supernova : Type u
  Sample : Type u
  RedshiftWindow : Type u
  Spectrum : Type u
  Photometry : Type u
  Standardization : Type u
  CorrectedData : Type u
  Cosmology : Type u
  Fit : Type u
  NuisanceParameters : Type u
  SystematicAssessment : Type u
  Interpretation : Type u
  AgeEstimate : Type u
  Regime : Type u

inductive PerlmutterTheory where
  | standardizedSupernovaCosmology
deriving DecidableEq, Repr

inductive PerlmutterWorld where
  | observedSupernovaUniverse
deriving DecidableEq, Repr

/-- The paper-local route producing Perlmutter's shared acceleration inference. -/
inductive PerlmutterStandardCandleAccelerationDerivation where
  | stretchStandardizationFitABCSystematicRefitAndOpenLoopholes
deriving DecidableEq, Repr

/-- Paper-local data and proposition-valued physical relations. -/
structure SupernovaCosmologyFramework (T : PerlmutterTypes) where
  description : T.Description
  highRedshiftSample : T.Sample
  lowRedshiftSample : T.Sample
  primaryFitSample : T.Sample
  highConfidenceSample : T.Sample
  highRedshiftWindow : T.RedshiftWindow
  spectra : T.Spectrum
  photometry : T.Photometry
  standardization : T.Standardization
  correctedMagnitudeData : T.CorrectedData
  frwModelFamily : T.Cosmology
  lambdaZeroReference : T.Cosmology
  inclusiveFitA : T.Fit
  outlierControlledFitB : T.Fit
  primaryFitC : T.Fit
  nuisanceParameters : T.NuisanceParameters
  systematicAssessment : T.SystematicAssessment
  accelerationInterpretation : T.Interpretation
  ageEstimate : T.AgeEstimate
  observationalRegime : T.Regime

  observedRPeakMagnitudeValueAt : T.Supernova → Real
  widthLuminosityCorrectionValueAt : T.Supernova → Real
  crossFilterKCorrectionValueAt : T.Supernova → Real
  galacticExtinctionValueAt : T.Supernova → Real
  effectiveBMagnitudeValueAt : T.Supernova → Real
  stretchValueAt : T.Supernova → Real
  redshiftValueAt : T.Supernova → Real
  widthLuminositySlopeValue : Real
  hubbleFreeAbsoluteBMagnitudeValue : Real
  hubbleFreeLuminosityDistanceValueAt : Real → Real → Real → Real
  frwPredictedEffectiveBMagnitudeValueAt :
    T.Supernova → Real → Real → Real
  magnitudeResidualValueAt : T.Supernova → Real → Real → Real
  jointParameterProbabilityDensityValueAt :
    T.Fit → Real → Real → Real → Real → Real
  marginalizedCosmologicalProbabilityDensityValueAt :
    T.Fit → Real → Real → Real
  accelerationConfidenceThreshold : ENNReal

  descriptionValidAt : T.Description → T.Regime → Prop
  supernovaInSampleAt : T.Supernova → T.Sample → T.Regime → Prop
  frwParametersAdmissibleAt :
    Real → Real → T.Cosmology → T.Regime → Prop
  sampleHasCountAt : T.Sample → Nat → T.Regime → Prop
  sampleInRedshiftWindowAt :
    T.Sample → T.RedshiftWindow → T.Regime → Prop
  spectraClassifyTypeIaSampleAt : T.Spectrum → T.Sample → T.Regime → Prop
  redshiftsMeasuredAt : T.Spectrum → T.Sample → T.Regime → Prop
  photometryCalibratedAt : T.Photometry → T.Sample → T.Regime → Prop
  lowAndHighProceduresMatchedAt :
    T.Photometry → T.Sample → T.Sample → T.Regime → Prop
  observationalSamplesConstructedAt :
    T.Sample → T.Sample → T.Spectrum → T.Photometry → T.Regime → Prop

  crossFilterCorrectionsCalculatedAt :
    T.Standardization → T.Photometry → T.Sample → T.Regime → Prop
  galacticExtinctionCorrectedAt :
    T.Standardization → T.Sample → T.Regime → Prop
  cosmologicalTimeDilationAppliedAt :
    T.Standardization → T.Sample → T.Regime → Prop
  widthLuminosityStandardizationAppliedAt :
    T.Standardization → T.Sample → T.Sample → T.Regime → Prop
  correctedEffectiveMagnitudesConstructedAt :
    T.CorrectedData → T.Standardization → T.Sample → T.Sample →
      T.Regime → Prop
  correlatedAndIntrinsicUncertaintiesAssignedAt :
    T.CorrectedData → T.Regime → Prop

  frwMagnitudeRedshiftFamilySelectedAt :
    T.Cosmology → T.Regime → Prop
  modelFamilyValidForSelectedRedshiftsAt :
    T.Cosmology → T.RedshiftWindow → T.Regime → Prop
  lambdaZeroReferenceModelAt :
    T.Cosmology → T.Cosmology → T.Regime → Prop
  referenceModelNonacceleratingAt :
    T.Cosmology → T.Interpretation → T.Regime → Prop
  hubbleConstantFreeDistanceUsedAt : T.Cosmology → T.Regime → Prop
  nuisanceParametersFitSimultaneouslyAt :
    T.NuisanceParameters → T.Fit → T.CorrectedData → T.Regime → Prop
  bayesianAndFrequentistProceduresComparedAt :
    T.Fit → T.Regime → Prop
  magnitudeAndFluxResidualFitsComparedAt : T.Fit → T.Regime → Prop
  inclusiveFitCalculatedAt :
    T.Fit → T.CorrectedData → T.Cosmology → T.Regime → Prop
  outlierControlledFitCalculatedAt :
    T.Fit → T.Fit → T.Regime → Prop
  reddeningRobustPrimaryFitCalculatedAt :
    T.Fit → T.Fit → T.Sample → T.Regime → Prop
  likelihoodCalculatedAt :
    T.Fit → T.CorrectedData → T.Cosmology → T.Regime → Prop
  jointOmegaConstraintAt :
    T.Fit → ℚ → ℚ → ℚ → ℚ → T.Regime → Prop
  flatMatterEstimateAt :
    T.Fit → ℚ → ℚ → ℚ → ℚ → ℚ → T.Regime → Prop
  lambdaZeroReferenceDisfavoredAt :
    T.Fit → T.Cosmology → T.Regime → Prop
  positiveLambdaRegionPreferredAt :
    T.Fit → T.Cosmology → T.Regime → Prop
  positiveLambdaConfidenceAtLeastAt :
    T.Fit → ℚ → T.Regime → Prop
  fitRegionPredominantlyAcceleratingAt :
    T.Fit → T.Interpretation → T.Regime → Prop
  fitPreferenceInterpretedAsCurrentAccelerationAt :
    T.Interpretation → T.Fit → T.Cosmology → T.Regime → Prop

  reddeningSubsetsAssessedAt :
    T.SystematicAssessment → T.Sample → T.Fit → T.Regime → Prop
  malmquistBiasReadout :
    T.SystematicAssessment → T.Sample → T.Sample → T.Regime → StandardCandleSelection.BiasComparison
  crossFilterAndMetallicityErrorsBoundedAt :
    T.SystematicAssessment → T.Standardization → T.Regime → Prop
  identifiedErrorBudgetCombinedAt :
    T.SystematicAssessment → T.Regime → Prop
  identifiedSystematicRefitPreservesPositiveLambdaAt :
    T.SystematicAssessment → T.Fit → T.Regime → Prop
  conclusionRobustToAssessedSystematicsAt :
    T.SystematicAssessment → T.Interpretation → T.Regime → Prop
  greyDustLoopholeUnquantifiedAt :
    T.SystematicAssessment → T.Regime → Prop
  luminosityEvolutionLoopholeUnquantifiedAt :
    T.SystematicAssessment → T.Regime → Prop
  allPossibleSystematicsExcludedAt :
    T.SystematicAssessment → T.Regime → Prop
  zeroLambdaAlternativeRequiresDimmingAt :
    T.SystematicAssessment → ℚ → ℚ → T.Regime → Prop

  ageCalculatedFromFitAt :
    T.AgeEstimate → T.Fit → T.Cosmology → T.Regime → Prop
  hubbleTimeAgeEstimateAt :
    T.AgeEstimate → ℚ → ℚ → ℚ → T.Regime → Prop
  flatHubbleTimeAgeEstimateAt :
    T.AgeEstimate → ℚ → ℚ → ℚ → T.Regime → Prop
  flatnessAndZeroLambdaJointlyRejectedAt :
    T.Fit → T.Cosmology → T.Regime → Prop
  positiveLambdaDoesNotUniquelyIdentifyOntologyAt :
    T.Fit → T.Interpretation → T.Regime → Prop
  separateHighRedshiftSearchAndAnalysisAt :
    T.Description → T.Regime → Prop
  lowRedshiftAndTwoHighRedshiftInputsOverlapAt :
    T.Description → T.Regime → Prop
  independentCrossCheckQualifiedAt :
    T.Description → T.Regime → Prop

namespace SupernovaCosmologyFramework

variable {T : PerlmutterTypes}

/-- Section 4.2, author TeX 1016-1027. Positive shift means the distant
sample is fainter relative to the nearby calibration. -/
def malmquistDifferenceBoundedAt (framework : SupernovaCosmologyFramework T)
    (assessment : T.SystematicAssessment) (low high : T.Sample) (regime : T.Regime) : Prop :=
  -(1 / 100 : Real) ≤ (framework.malmquistBiasReadout assessment low high regime).differentialShift ∧
    (framework.malmquistBiasReadout assessment low high regime).differentialShift ≤ 3 / 100

/-- These are the source's conservative component estimates, not automatic
consequences of similar stretch histograms or actual survey guarantees. -/
theorem the_source_component_estimates_derive_the_asymmetric_selection_bound
    (framework : SupernovaCosmologyFramework T)
    (lowEstimate : -(4 / 100 : Real) ≤ (framework.malmquistBiasReadout
      framework.systematicAssessment framework.lowRedshiftSample framework.highRedshiftSample
      framework.observationalRegime).lowShift)
    (lowBright : (framework.malmquistBiasReadout framework.systematicAssessment
      framework.lowRedshiftSample framework.highRedshiftSample framework.observationalRegime).lowShift ≤ 0)
    (highEstimate : (framework.malmquistBiasReadout framework.systematicAssessment
      framework.lowRedshiftSample framework.highRedshiftSample framework.observationalRegime).highShift = -(1 / 100 : Real)) :
    framework.malmquistDifferenceBoundedAt framework.systematicAssessment
      framework.lowRedshiftSample framework.highRedshiftSample framework.observationalRegime := by
  dsimp [malmquistDifferenceBoundedAt, StandardCandleSelection.BiasComparison.differentialShift]
  constructor <;> linarith

theorem realized_low_and_high_populations_retain_the_actual_selection_difference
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



def toValidityContext
    (framework : SupernovaCosmologyFramework T) :
    ValidityContext T.Description T.Regime :=
  { validAt := framework.descriptionValidAt }

def ObservationalSampleSetup
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.observationalRegime ∧
    framework.sampleHasCountAt
        framework.highRedshiftSample 42 framework.observationalRegime ∧
      framework.sampleHasCountAt
          framework.lowRedshiftSample 18 framework.observationalRegime ∧
        framework.sampleInRedshiftWindowAt
            framework.highRedshiftSample framework.highRedshiftWindow
              framework.observationalRegime ∧
          framework.spectraClassifyTypeIaSampleAt
              framework.spectra framework.highRedshiftSample
                framework.observationalRegime ∧
            framework.redshiftsMeasuredAt
                framework.spectra framework.highRedshiftSample
                  framework.observationalRegime ∧
              framework.photometryCalibratedAt
                  framework.photometry framework.highRedshiftSample
                    framework.observationalRegime ∧
                framework.lowAndHighProceduresMatchedAt
                    framework.photometry framework.lowRedshiftSample
                      framework.highRedshiftSample
                        framework.observationalRegime ∧
                  framework.observationalSamplesConstructedAt
                    framework.lowRedshiftSample framework.highRedshiftSample
                      framework.spectra framework.photometry
                        framework.observationalRegime

theorem classified_low_and_high_redshift_samples_are_constructed_consistently
    (framework : SupernovaCosmologyFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.observationalRegime)
    (highCount :
      framework.sampleHasCountAt
        framework.highRedshiftSample 42 framework.observationalRegime)
    (lowCount :
      framework.sampleHasCountAt
        framework.lowRedshiftSample 18 framework.observationalRegime)
    (window :
      framework.sampleInRedshiftWindowAt
        framework.highRedshiftSample framework.highRedshiftWindow
          framework.observationalRegime)
    (classified :
      framework.spectraClassifyTypeIaSampleAt
        framework.spectra framework.highRedshiftSample
          framework.observationalRegime)
    (redshifts :
      framework.redshiftsMeasuredAt
        framework.spectra framework.highRedshiftSample
          framework.observationalRegime)
    (photometry :
      framework.photometryCalibratedAt
        framework.photometry framework.highRedshiftSample
          framework.observationalRegime)
    (matched :
      framework.lowAndHighProceduresMatchedAt
        framework.photometry framework.lowRedshiftSample
          framework.highRedshiftSample framework.observationalRegime)
    (constructed :
      framework.observationalSamplesConstructedAt
        framework.lowRedshiftSample framework.highRedshiftSample
          framework.spectra framework.photometry
            framework.observationalRegime) :
    framework.ObservationalSampleSetup :=
  ⟨valid, highCount, lowCount, window, classified, redshifts,
    photometry, matched, constructed⟩

/--
Author TeX lines 398-406, equation (1). This is the correction applied to
each supernova in either selected low- or high-redshift sample.
-/
def PrintedEquationOneCorrectedMagnitudeAt
    (framework : SupernovaCosmologyFramework T)
    (supernova : T.Supernova) : Prop :=
  framework.effectiveBMagnitudeValueAt supernova =
    framework.observedRPeakMagnitudeValueAt supernova +
      framework.widthLuminosityCorrectionValueAt supernova -
        framework.crossFilterKCorrectionValueAt supernova -
          framework.galacticExtinctionValueAt supernova

def AllPrintedEquationOneCorrectedMagnitudes
    (framework : SupernovaCosmologyFramework T) : Prop :=
  ∀ supernova,
    (framework.supernovaInSampleAt supernova framework.lowRedshiftSample
        framework.observationalRegime ∨
      framework.supernovaInSampleAt supernova framework.highRedshiftSample
        framework.observationalRegime) →
      framework.PrintedEquationOneCorrectedMagnitudeAt supernova

/--
Author TeX lines 439-458, the labeled FRW magnitude-redshift relation. The
Hubble-free luminosity distance remains an explicit imported physical value
map; the base-ten logarithm is written using `Real.log`. Because the paper fits noisy data,
the observed corrected magnitude and parameter-indexed FRW prediction are
connected by an explicit residual rather than asserted equal for every datum.
-/
def PrintedFRWMagnitudeRedshiftRelationAt
    (framework : SupernovaCosmologyFramework T)
    (supernova : T.Supernova)
    (omegaMatter omegaLambda : Real) : Prop :=
  let luminosityDistance :=
    framework.hubbleFreeLuminosityDistanceValueAt
      (framework.redshiftValueAt supernova) omegaMatter omegaLambda
  framework.widthLuminosityCorrectionValueAt supernova =
      framework.widthLuminositySlopeValue *
        (framework.stretchValueAt supernova - 1) ∧
    0 < luminosityDistance ∧
      framework.frwPredictedEffectiveBMagnitudeValueAt
          supernova omegaMatter omegaLambda =
        framework.hubbleFreeAbsoluteBMagnitudeValue +
          5 * (Real.log luminosityDistance / Real.log 10) ∧
      framework.magnitudeResidualValueAt
          supernova omegaMatter omegaLambda =
        framework.effectiveBMagnitudeValueAt supernova -
          framework.frwPredictedEffectiveBMagnitudeValueAt
            supernova omegaMatter omegaLambda

def AllPrintedFRWMagnitudeRedshiftRelations
    (framework : SupernovaCosmologyFramework T) : Prop :=
  ∀ supernova omegaMatter omegaLambda,
    framework.supernovaInSampleAt supernova framework.primaryFitSample
        framework.observationalRegime →
      framework.frwParametersAdmissibleAt omegaMatter omegaLambda
          framework.frwModelFamily framework.observationalRegime →
        framework.PrintedFRWMagnitudeRedshiftRelationAt
          supernova omegaMatter omegaLambda

/--
Author TeX lines 461-474. The printed differential order is
`d cal M_B d alpha`: the inner Lean integral is over the Hubble-free
absolute magnitude and the outer integral is over the width-luminosity slope
`alpha`. The probability density and both integrability obligations remain
paper-local imported mathematics; the equality itself is the source formula.
-/
noncomputable def nuisanceMarginalIntegralValueAt
    (framework : SupernovaCosmologyFramework T)
    (fit : T.Fit) (omegaMatter omegaLambda : Real) : Real :=
  MeasureTheory.integral MeasureTheory.volume
    (fun widthLuminositySlope =>
      MeasureTheory.integral MeasureTheory.volume
        (fun hubbleFreeAbsoluteMagnitude =>
          framework.jointParameterProbabilityDensityValueAt
            fit omegaMatter omegaLambda hubbleFreeAbsoluteMagnitude
              widthLuminositySlope))

/--
Author TeX lines 461-474:
`P(Omega_M, Omega_Lambda) =
  integral integral P(Omega_M, Omega_Lambda, cal M_B, alpha)
    d cal M_B d alpha`.

The source calls `cal M_B` and `alpha` statistical nuisance parameters. Lean
therefore keeps the nonnegative joint density, the two analytic integrability
requirements, and the selected-fit marginal value explicit rather than
treating "marginalized" as a name.
-/
def PrintedNuisanceMarginalizationFormulaAt
    (framework : SupernovaCosmologyFramework T)
    (fit : T.Fit) (omegaMatter omegaLambda : Real) : Prop :=
  (∀ hubbleFreeAbsoluteMagnitude widthLuminositySlope,
      0 ≤ framework.jointParameterProbabilityDensityValueAt
        fit omegaMatter omegaLambda hubbleFreeAbsoluteMagnitude
          widthLuminositySlope) ∧
    (∀ widthLuminositySlope,
      MeasureTheory.Integrable
        (fun hubbleFreeAbsoluteMagnitude =>
          framework.jointParameterProbabilityDensityValueAt
            fit omegaMatter omegaLambda hubbleFreeAbsoluteMagnitude
              widthLuminositySlope)
        MeasureTheory.volume) ∧
      MeasureTheory.Integrable
        (fun widthLuminositySlope =>
          MeasureTheory.integral MeasureTheory.volume
            (fun hubbleFreeAbsoluteMagnitude =>
              framework.jointParameterProbabilityDensityValueAt
                fit omegaMatter omegaLambda hubbleFreeAbsoluteMagnitude
                  widthLuminositySlope))
        MeasureTheory.volume ∧
        0 ≤ framework.marginalizedCosmologicalProbabilityDensityValueAt
          fit omegaMatter omegaLambda ∧
          framework.marginalizedCosmologicalProbabilityDensityValueAt
              fit omegaMatter omegaLambda =
            framework.nuisanceMarginalIntegralValueAt
              fit omegaMatter omegaLambda

def AllPrintedPrimaryFitNuisanceMarginalizationFormulae
    (framework : SupernovaCosmologyFramework T) : Prop :=
  ∀ omegaMatter omegaLambda,
    framework.frwParametersAdmissibleAt omegaMatter omegaLambda
        framework.frwModelFamily framework.observationalRegime →
      framework.PrintedNuisanceMarginalizationFormulaAt
        framework.primaryFitC omegaMatter omegaLambda

def posteriorParameterDomain
    (framework : SupernovaCosmologyFramework T) : Set StandardCandlePosterior.Parameters :=
  {parameters | framework.frwParametersAdmissibleAt parameters.1 parameters.2
    framework.frwModelFamily framework.observationalRegime}

noncomputable def posteriorParameterReference
    (framework : SupernovaCosmologyFramework T) :
    MeasureTheory.Measure StandardCandlePosterior.Parameters :=
  MeasureTheory.volume.restrict framework.posteriorParameterDomain

/-- Nuisance coordinates are (alpha, cal M_B), so the product integral has
the printed inner cal M_B and outer alpha order. No independent-error
Gaussian replacement is made for the paper's correlated-error joint fit. -/
noncomputable def primaryJointDensity
    (framework : SupernovaCosmologyFramework T)
    (parameters : StandardCandlePosterior.Parameters × (Real × Real)) : ENNReal :=
  ENNReal.ofReal (framework.jointParameterProbabilityDensityValueAt
    framework.primaryFitC parameters.1.1 parameters.1.2 parameters.2.2 parameters.2.1)

noncomputable def primaryJointPosterior
    (framework : SupernovaCosmologyFramework T) :
    MeasureTheory.Measure (StandardCandlePosterior.Parameters × (Real × Real)) :=
  (framework.posteriorParameterReference.prod MeasureTheory.volume).withDensity
    framework.primaryJointDensity

noncomputable def primaryCosmologicalPosterior
    (framework : SupernovaCosmologyFramework T) :
    MeasureTheory.Measure StandardCandlePosterior.Parameters :=
  StandardCandlePosterior.NuisanceMarginalization.marginal framework.primaryJointPosterior

/-
Only the same joint probability law is transported. This theorem does not
replace the source prior with a newly uniform prior in other coordinates.
The stored nuisance order is (alpha, cal M_B); author TeX 461-474.
-/
def shiftMagnitudeNuisance (shift : Real)
    (point : StandardCandlePosterior.Parameters × (Real × Real)) :
    StandardCandlePosterior.Parameters × (Real × Real) :=
  (point.1, (point.2.1, point.2.2 + shift))

theorem magnitude_nuisance_pushforward_retains_the_cosmological_posterior
    (framework : SupernovaCosmologyFramework T) (shift : Real) :
    StandardCandlePosterior.NuisanceMarginalization.marginal
        (framework.primaryJointPosterior.map (shiftMagnitudeNuisance shift)) =
      framework.primaryCosmologicalPosterior := by
  apply StandardCandlePosterior.NuisanceMarginalization.nuisance_only_pushforward_preserves_cosmological_marginal
  · unfold shiftMagnitudeNuisance
    fun_prop
  · intro point
    rfl

def PrimaryPosteriorModelSetup
    (framework : SupernovaCosmologyFramework T) : Prop :=
  MeasurableSet framework.posteriorParameterDomain ∧
    (∀ parameters ∈ framework.posteriorParameterDomain, 0 ≤ parameters.1) ∧
    Measurable framework.primaryJointDensity

/-- Fit C's quoted 99.8-percent positive-Lambda probability and its
acceleration-region calculation are separate inputs. The latter has a
declared threshold above one half, not an invented numerical probability
attributed to the paper. Identified-systematic refits remain a later route. -/
def PrimaryPosteriorCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.PrimaryPosteriorModelSetup ∧
    framework.primaryJointPosterior Set.univ = 1 ∧
    (998 / 1000 : ENNReal) ≤ framework.primaryJointPosterior
      (StandardCandlePosterior.positiveLambda ×ˢ Set.univ) ∧
    (1 / 2 : ENNReal) < framework.accelerationConfidenceThreshold ∧
    framework.accelerationConfidenceThreshold ≤ framework.primaryJointPosterior
      (StandardCandlePosterior.accelerating ×ˢ Set.univ)

def PrimaryPosteriorEvidence
    (framework : SupernovaCosmologyFramework T) : Prop :=
  StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      framework.primaryCosmologicalPosterior framework.accelerationConfidenceThreshold ∧
    (998 / 1000 : ENNReal) ≤
      framework.primaryCosmologicalPosterior StandardCandlePosterior.positiveLambda ∧
    (∀ event, MeasurableSet event →
      framework.primaryCosmologicalPosterior event =
        ∫⁻ parameters in event,
          ENNReal.ofReal (framework.marginalizedCosmologicalProbabilityDensityValueAt
            framework.primaryFitC parameters.1 parameters.2)
          ∂framework.posteriorParameterReference) ∧
    framework.PrimaryPosteriorModelSetup

theorem the_printed_nested_integral_is_the_actual_nuisance_density_integral
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.PrimaryPosteriorModelSetup)
    (formulae : framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae)
    (parameters : StandardCandlePosterior.Parameters)
    (allowed : parameters ∈ framework.posteriorParameterDomain) :
    (∫⁻ nuisance : Real × Real, framework.primaryJointDensity (parameters, nuisance)) =
      ENNReal.ofReal (framework.marginalizedCosmologicalProbabilityDensityValueAt
        framework.primaryFitC parameters.1 parameters.2) := by
  have formula := formulae parameters.1 parameters.2 allowed
  have measurable : Measurable (fun nuisance => framework.primaryJointDensity (parameters, nuisance)) :=
    setup.2.2.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ nuisance, framework.primaryJointDensity (parameters, nuisance)
    ∂(MeasureTheory.volume : MeasureTheory.Measure Real).prod MeasureTheory.volume) = _
  rw [MeasureTheory.lintegral_prod _ measurable.aemeasurable, formula.2.2.2.2]
  unfold nuisanceMarginalIntegralValueAt
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal formula.2.2.1
    (MeasureTheory.ae_of_all _ (fun slope =>
      MeasureTheory.integral_nonneg (fun magnitude => formula.1 magnitude slope)))]
  apply MeasureTheory.lintegral_congr
  intro slope
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (formula.2.1 slope)
    (MeasureTheory.ae_of_all _ (fun magnitude => formula.1 magnitude slope))).symm

theorem the_actual_fit_c_marginal_uses_the_printed_two_nuisance_integrals
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.PrimaryPosteriorModelSetup)
    (formulae : framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae)
    (event : Set StandardCandlePosterior.Parameters) (measurable : MeasurableSet event) :
    framework.primaryCosmologicalPosterior event =
      ∫⁻ parameters in event,
        ENNReal.ofReal (framework.marginalizedCosmologicalProbabilityDensityValueAt
          framework.primaryFitC parameters.1 parameters.2)
        ∂framework.posteriorParameterReference := by
  letI : MeasureTheory.SFinite framework.posteriorParameterReference := by
    unfold posteriorParameterReference
    infer_instance
  rw [primaryCosmologicalPosterior, primaryJointPosterior,
    StandardCandlePosterior.NuisanceMarginalization.an_actual_joint_density_gives_the_iterated_nuisance_integral
      _ _ _ setup.2.2 event measurable]
  apply MeasureTheory.lintegral_congr_ae
  have allowed : ∀ᵐ parameters ∂framework.posteriorParameterReference,
      parameters ∈ framework.posteriorParameterDomain := MeasureTheory.ae_restrict_mem setup.1
  filter_upwards [MeasureTheory.ae_restrict_of_ae allowed] with parameters member
  exact framework.the_printed_nested_integral_is_the_actual_nuisance_density_integral
    setup formulae parameters member

theorem the_primary_joint_density_retains_the_nonnegative_matter_prior
    (framework : SupernovaCosmologyFramework T) (setup : framework.PrimaryPosteriorModelSetup) :
    ∀ᵐ parameters ∂framework.primaryJointPosterior, 0 ≤ parameters.1.1 := by
  have support : ∀ᵐ parameters ∂framework.posteriorParameterReference, 0 ≤ parameters.1 := by
    filter_upwards [MeasureTheory.ae_restrict_mem setup.1] with parameters allowed
    exact setup.2.1 parameters allowed
  have jointSupport : ∀ᵐ pair ∂framework.posteriorParameterReference.prod
      (MeasureTheory.volume : MeasureTheory.Measure (Real × Real)), 0 ≤ pair.1.1 := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst))).mpr
    filter_upwards [support] with parameters matter
    exact MeasureTheory.ae_of_all _ (fun _ => matter)
  exact MeasureTheory.ae_iff.mpr
    (MeasureTheory.withDensity_absolutelyContinuous _ _ (MeasureTheory.ae_iff.mp jointSupport))

theorem separate_fit_c_region_calculations_establish_actual_posterior_evidence
    (framework : SupernovaCosmologyFramework T)
    (calculation : framework.PrimaryPosteriorCalculation)
    (formulae : framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae) :
    framework.PrimaryPosteriorEvidence := by
  refine ⟨StandardCandlePosterior.NuisanceMarginalization.a_normalized_joint_acceleration_calculation_establishes_nonvacuous_evidence
    _ calculation.2.1 (framework.the_primary_joint_density_retains_the_nonnegative_matter_prior
      calculation.1) _ calculation.2.2.2.1 calculation.2.2.2.2, ?_,
    framework.the_actual_fit_c_marginal_uses_the_printed_two_nuisance_integrals calculation.1 formulae,
    calculation.1⟩
  simpa only [primaryCosmologicalPosterior,
    StandardCandlePosterior.NuisanceMarginalization.marginalization_retains_the_same_parameter_event
      _ _ StandardCandlePosterior.the_positive_lambda_region_is_measurable] using calculation.2.2.1

theorem fit_c_calculation_exhibits_nonvacuous_shared_acceleration_posterior
    (framework : SupernovaCosmologyFramework T)
    (calculation : framework.PrimaryPosteriorCalculation)
    (formulae : framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae) :
    StandardCandlePosterior.NonvacuousAccelerationPosteriorAt
      framework.primaryCosmologicalPosterior framework.accelerationConfidenceThreshold :=
  (framework.separate_fit_c_region_calculations_establish_actual_posterior_evidence
    calculation formulae).1

/-
The definitions following the FRW equation (author TeX 450-458) have a
universal, not existential-input, H0 quantifier. No physical H0 or absolute
magnitude is added to the fitted data. Distances and H0 are numerical values
in Mpc and km/s/Mpc, respectively.
-/
noncomputable def magnitudeCalibrationAt
    (framework : SupernovaCosmologyFramework T)
    (supernova : T.Supernova) (omegaMatter omegaLambda hubbleScale : Real) :
    StandardCandleCalibration.Calibration :=
  StandardCandleCalibration.Calibration.fromHubbleFree hubbleScale
    framework.hubbleFreeAbsoluteBMagnitudeValue
    (framework.hubbleFreeLuminosityDistanceValueAt
      (framework.redshiftValueAt supernova) omegaMatter omegaLambda)

def HubbleFreeCalibrationFreedom
    (framework : SupernovaCosmologyFramework T) : Prop :=
  ∀ supernova omegaMatter omegaLambda,
    framework.supernovaInSampleAt supernova framework.primaryFitSample
      framework.observationalRegime →
    framework.frwParametersAdmissibleAt omegaMatter omegaLambda
      framework.frwModelFamily framework.observationalRegime →
    ∀ hubbleScale : Real, 0 < hubbleScale →
      let calibration := framework.magnitudeCalibrationAt
        supernova omegaMatter omegaLambda hubbleScale
      calibration.Domain ∧
        calibration.hubbleFreeDistance =
          framework.hubbleFreeLuminosityDistanceValueAt
            (framework.redshiftValueAt supernova) omegaMatter omegaLambda ∧
        calibration.hubbleFreeIntercept = framework.hubbleFreeAbsoluteBMagnitudeValue ∧
        calibration.apparentMagnitude =
          framework.frwPredictedEffectiveBMagnitudeValueAt supernova omegaMatter omegaLambda ∧
        framework.magnitudeResidualValueAt supernova omegaMatter omegaLambda =
          framework.effectiveBMagnitudeValueAt supernova - calibration.apparentMagnitude ∧
        calibration.NonvacuousHubbleCalibrationDegeneracy

theorem printed_frw_relation_realizes_every_positive_hubble_normalization
    (framework : SupernovaCosmologyFramework T)
    (formulae : framework.AllPrintedFRWMagnitudeRedshiftRelations) :
    framework.HubbleFreeCalibrationFreedom := by
  intro supernova omegaMatter omegaLambda member admissible hubbleScale positive
  have printed := formulae supernova omegaMatter omegaLambda member admissible
  have realized :=
    StandardCandleCalibration.Calibration.positive_hubble_scale_realizes_the_same_hubble_free_data
      hubbleScale framework.hubbleFreeAbsoluteBMagnitudeValue _ positive printed.2.1
  have magnitude :=
    StandardCandleCalibration.Calibration.reconstruction_retains_the_fitted_apparent_magnitude
      hubbleScale framework.hubbleFreeAbsoluteBMagnitudeValue _ positive printed.2.1
  have predicted :
      (framework.magnitudeCalibrationAt supernova omegaMatter omegaLambda hubbleScale).apparentMagnitude =
        framework.frwPredictedEffectiveBMagnitudeValueAt supernova omegaMatter omegaLambda :=
    magnitude.trans printed.2.2.1.symm
  refine ⟨realized.1, realized.2.1, realized.2.2, predicted, ?_, ?_⟩
  · exact printed.2.2.2.trans (congrArg
      (fun value => framework.effectiveBMagnitudeValueAt supernova - value) predicted.symm)
  · exact StandardCandleCalibration.Calibration.positive_calibration_has_an_indistinguishable_different_hubble_scale
      _ realized.1

theorem printed_frw_inputs_exhibit_nonvacuous_shared_calibration
    (framework : SupernovaCosmologyFramework T)
    (formulae : framework.AllPrintedFRWMagnitudeRedshiftRelations)
    (supernova : T.Supernova) (omegaMatter omegaLambda hubbleScale : Real)
    (member : framework.supernovaInSampleAt supernova framework.primaryFitSample framework.observationalRegime)
    (admissible : framework.frwParametersAdmissibleAt omegaMatter omegaLambda
      framework.frwModelFamily framework.observationalRegime)
    (positive : 0 < hubbleScale) :
    (framework.magnitudeCalibrationAt supernova omegaMatter omegaLambda hubbleScale).NonvacuousHubbleCalibrationDegeneracy :=
  (framework.printed_frw_relation_realizes_every_positive_hubble_normalization
    formulae supernova omegaMatter omegaLambda member admissible hubbleScale positive).2.2.2.2.2

def PrintedMagnitudeRelations
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.AllPrintedEquationOneCorrectedMagnitudes ∧
    framework.AllPrintedFRWMagnitudeRedshiftRelations ∧
      framework.HubbleFreeCalibrationFreedom

def StandardizationCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.ObservationalSampleSetup →
    framework.crossFilterCorrectionsCalculatedAt
        framework.standardization framework.photometry
          framework.highRedshiftSample framework.observationalRegime ∧
      framework.galacticExtinctionCorrectedAt
          framework.standardization framework.highRedshiftSample
            framework.observationalRegime ∧
        framework.cosmologicalTimeDilationAppliedAt
            framework.standardization framework.highRedshiftSample
              framework.observationalRegime ∧
          framework.widthLuminosityStandardizationAppliedAt
              framework.standardization framework.lowRedshiftSample
                framework.highRedshiftSample framework.observationalRegime ∧
            framework.correctedEffectiveMagnitudesConstructedAt
                framework.correctedMagnitudeData framework.standardization
                  framework.lowRedshiftSample framework.highRedshiftSample
                    framework.observationalRegime ∧
              framework.AllPrintedEquationOneCorrectedMagnitudes ∧
              framework.correlatedAndIntrinsicUncertaintiesAssignedAt
                framework.correctedMagnitudeData framework.observationalRegime

def EstablishedStandardizedMagnitudeData
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.ObservationalSampleSetup ∧
    framework.crossFilterCorrectionsCalculatedAt
          framework.standardization framework.photometry
            framework.highRedshiftSample framework.observationalRegime ∧
        framework.galacticExtinctionCorrectedAt
            framework.standardization framework.highRedshiftSample
              framework.observationalRegime ∧
          framework.cosmologicalTimeDilationAppliedAt
              framework.standardization framework.highRedshiftSample
                framework.observationalRegime ∧
            framework.widthLuminosityStandardizationAppliedAt
                framework.standardization framework.lowRedshiftSample
                  framework.highRedshiftSample framework.observationalRegime ∧
              framework.correctedEffectiveMagnitudesConstructedAt
                  framework.correctedMagnitudeData framework.standardization
                    framework.lowRedshiftSample framework.highRedshiftSample
                      framework.observationalRegime ∧
                framework.AllPrintedEquationOneCorrectedMagnitudes ∧
                framework.correlatedAndIntrinsicUncertaintiesAssignedAt
                  framework.correctedMagnitudeData
                    framework.observationalRegime

theorem cross_filter_stretch_and_extinction_reductions_establish_corrected_data
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.ObservationalSampleSetup)
    (calculation : framework.StandardizationCalculation) :
    framework.EstablishedStandardizedMagnitudeData :=
  ⟨setup, calculation setup⟩

theorem established_standardized_data_retains_printed_equation_one
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData) :
    framework.AllPrintedEquationOneCorrectedMagnitudes := by
  rcases standardized with
    ⟨_setup, _crossFilter, _extinction, _timeDilation, _width,
      _corrected, equationOne, _uncertainties⟩
  exact equationOne

def FitModelSetup
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.frwMagnitudeRedshiftFamilySelectedAt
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
            framework.hubbleConstantFreeDistanceUsedAt
                framework.frwModelFamily framework.observationalRegime ∧
              framework.AllPrintedFRWMagnitudeRedshiftRelations ∧
              framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae ∧
                framework.nuisanceParametersFitSimultaneouslyAt
                    framework.nuisanceParameters framework.primaryFitC
                      framework.correctedMagnitudeData
                        framework.observationalRegime ∧
                  framework.bayesianAndFrequentistProceduresComparedAt
                      framework.primaryFitC framework.observationalRegime ∧
                    framework.magnitudeAndFluxResidualFitsComparedAt
                      framework.primaryFitC framework.observationalRegime

theorem fit_model_setup_retains_printed_frw_magnitude_relation
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.FitModelSetup) :
    framework.AllPrintedFRWMagnitudeRedshiftRelations := by
  rcases setup with
    ⟨_family, _valid, _reference, _nonaccelerating, _distance,
      formula, _marginalization, _nuisance, _bayesian, _residuals⟩
  exact formula

theorem fit_model_setup_retains_printed_nuisance_marginalization_formulae
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.FitModelSetup) :
    framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae := by
  rcases setup with
    ⟨_family, _valid, _reference, _nonaccelerating, _distance,
      _frwFormula, marginalization, _nuisance, _bayesian, _residuals⟩
  exact marginalization

def SimultaneousFitSetup
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedStandardizedMagnitudeData ∧ framework.FitModelSetup

theorem standardized_data_and_fit_model_retain_printed_magnitude_relations
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (modelSetup : framework.FitModelSetup) :
    framework.PrintedMagnitudeRelations :=
  ⟨framework.established_standardized_data_retains_printed_equation_one
      standardized,
    framework.fit_model_setup_retains_printed_frw_magnitude_relation
      modelSetup,
    framework.printed_frw_relation_realizes_every_positive_hubble_normalization
      (framework.fit_model_setup_retains_printed_frw_magnitude_relation modelSetup)⟩

def FitProgressionCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.SimultaneousFitSetup →
    framework.inclusiveFitCalculatedAt
        framework.inclusiveFitA framework.correctedMagnitudeData
          framework.frwModelFamily framework.observationalRegime ∧
      framework.outlierControlledFitCalculatedAt
          framework.outlierControlledFitB framework.inclusiveFitA
            framework.observationalRegime ∧
        framework.reddeningRobustPrimaryFitCalculatedAt
            framework.primaryFitC framework.outlierControlledFitB
              framework.primaryFitSample framework.observationalRegime ∧
          framework.sampleHasCountAt
              framework.primaryFitSample 54 framework.observationalRegime ∧
            framework.likelihoodCalculatedAt
              framework.primaryFitC framework.correctedMagnitudeData
                framework.frwModelFamily framework.observationalRegime ∧
              framework.jointOmegaConstraintAt
                  framework.primaryFitC (4 / 5 : ℚ) (3 / 5 : ℚ)
                    (-1 / 5 : ℚ) (1 / 10 : ℚ)
                      framework.observationalRegime ∧
                framework.flatMatterEstimateAt
                  framework.primaryFitC (7 / 25 : ℚ) (9 / 100 : ℚ)
                    (2 / 25 : ℚ) (1 / 20 : ℚ) (1 / 25 : ℚ)
                      framework.observationalRegime

def CosmologicalInterpretationCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.SimultaneousFitSetup →
    framework.likelihoodCalculatedAt
        framework.primaryFitC framework.correctedMagnitudeData
          framework.frwModelFamily framework.observationalRegime →
      framework.PrimaryPosteriorEvidence →
      framework.lambdaZeroReferenceDisfavoredAt
          framework.primaryFitC framework.lambdaZeroReference
            framework.observationalRegime ∧
        framework.positiveLambdaRegionPreferredAt
            framework.primaryFitC framework.frwModelFamily
              framework.observationalRegime ∧
          framework.positiveLambdaConfidenceAtLeastAt
              framework.primaryFitC (99 / 100 : ℚ)
                framework.observationalRegime ∧
            framework.fitRegionPredominantlyAcceleratingAt
              framework.primaryFitC framework.accelerationInterpretation
                framework.observationalRegime ∧
            framework.fitPreferenceInterpretedAsCurrentAccelerationAt
              framework.accelerationInterpretation framework.primaryFitC
                framework.frwModelFamily framework.observationalRegime

def EstablishedPrimaryCosmologicalFit
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.SimultaneousFitSetup ∧
    framework.PrintedMagnitudeRelations ∧
      framework.inclusiveFitCalculatedAt
            framework.inclusiveFitA framework.correctedMagnitudeData
              framework.frwModelFamily framework.observationalRegime ∧
          framework.outlierControlledFitCalculatedAt
              framework.outlierControlledFitB framework.inclusiveFitA
                framework.observationalRegime ∧
            framework.reddeningRobustPrimaryFitCalculatedAt
                framework.primaryFitC framework.outlierControlledFitB
                  framework.primaryFitSample framework.observationalRegime ∧
              framework.sampleHasCountAt
                  framework.primaryFitSample 54 framework.observationalRegime ∧
                framework.likelihoodCalculatedAt
                  framework.primaryFitC framework.correctedMagnitudeData
                    framework.frwModelFamily framework.observationalRegime ∧
                  framework.jointOmegaConstraintAt
                      framework.primaryFitC (4 / 5 : ℚ) (3 / 5 : ℚ)
                        (-1 / 5 : ℚ) (1 / 10 : ℚ)
                          framework.observationalRegime ∧
                    framework.flatMatterEstimateAt
                        framework.primaryFitC (7 / 25 : ℚ)
                          (9 / 100 : ℚ) (2 / 25 : ℚ) (1 / 20 : ℚ)
                            (1 / 25 : ℚ) framework.observationalRegime ∧
                      framework.lambdaZeroReferenceDisfavoredAt
                    framework.primaryFitC framework.lambdaZeroReference
                      framework.observationalRegime ∧
                  framework.positiveLambdaRegionPreferredAt
                      framework.primaryFitC framework.frwModelFamily
                        framework.observationalRegime ∧
                    framework.positiveLambdaConfidenceAtLeastAt
                        framework.primaryFitC (99 / 100 : ℚ)
                          framework.observationalRegime ∧
                      framework.fitRegionPredominantlyAcceleratingAt
                        framework.primaryFitC
                          framework.accelerationInterpretation
                            framework.observationalRegime ∧
                      framework.fitPreferenceInterpretedAsCurrentAccelerationAt
                        framework.accelerationInterpretation
                          framework.primaryFitC framework.frwModelFamily
                            framework.observationalRegime ∧
                        framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae ∧
                          framework.PrimaryPosteriorEvidence

theorem established_primary_fit_retains_hubble_free_calibration_freedom
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit) :
    framework.HubbleFreeCalibrationFreedom := fit.2.1.2.2

theorem fit_progression_and_scoped_interpretation_establish_primary_result
    (framework : SupernovaCosmologyFramework T)
    (setup : framework.SimultaneousFitSetup)
    (formulae : framework.PrintedMagnitudeRelations)
    (marginalizationFormulae :
      framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae)
    (progression : framework.FitProgressionCalculation)
    (posteriorCalculation : framework.PrimaryPosteriorCalculation)
    (interpretation : framework.CosmologicalInterpretationCalculation) :
    framework.EstablishedPrimaryCosmologicalFit := by
  have posteriorEvidence :=
    framework.separate_fit_c_region_calculations_establish_actual_posterior_evidence
      posteriorCalculation marginalizationFormulae
  have fits := progression setup
  have conclusions := interpretation setup fits.2.2.2.2.1 posteriorEvidence
  exact
    ⟨setup, formulae, fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1,
      fits.2.2.2.2.1, fits.2.2.2.2.2.1, fits.2.2.2.2.2.2,
      conclusions.1, conclusions.2.1, conclusions.2.2.1,
      conclusions.2.2.2.1, conclusions.2.2.2.2,
      marginalizationFormulae, posteriorEvidence⟩

theorem established_fit_retains_actual_marginal_posterior_evidence
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit) :
    framework.PrimaryPosteriorEvidence := by
  rcases fit with
    ⟨_setup, _formulae, _inclusive, _outlier, _primary, _count, _likelihood,
      _joint, _flat, _reference, _positive, _confidence, _accelerating,
      _interpretation, _marginalization, posterior⟩
  exact posterior

theorem established_fit_retains_the_joint_density_and_parameter_domain
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit) :
    framework.PrimaryPosteriorModelSetup :=
  (framework.established_fit_retains_actual_marginal_posterior_evidence fit).2.2.2

def SystematicAssessmentCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedPrimaryCosmologicalFit →
    framework.reddeningSubsetsAssessedAt
        framework.systematicAssessment framework.primaryFitSample
          framework.primaryFitC framework.observationalRegime ∧
      framework.malmquistDifferenceBoundedAt
          framework.systematicAssessment framework.lowRedshiftSample
            framework.highRedshiftSample framework.observationalRegime ∧
        framework.crossFilterAndMetallicityErrorsBoundedAt
            framework.systematicAssessment framework.standardization
              framework.observationalRegime ∧
          framework.identifiedErrorBudgetCombinedAt
              framework.systematicAssessment framework.observationalRegime ∧
            framework.identifiedSystematicRefitPreservesPositiveLambdaAt
                framework.systematicAssessment framework.primaryFitC
                  framework.observationalRegime ∧
              framework.conclusionRobustToAssessedSystematicsAt
                  framework.systematicAssessment
                    framework.accelerationInterpretation
                      framework.observationalRegime ∧
                framework.zeroLambdaAlternativeRequiresDimmingAt
                      framework.systematicAssessment
                        (3 / 20 : ℚ) (3 / 20 : ℚ)
                          framework.observationalRegime ∧
                  framework.greyDustLoopholeUnquantifiedAt
                      framework.systematicAssessment
                        framework.observationalRegime ∧
                    framework.luminosityEvolutionLoopholeUnquantifiedAt
                        framework.systematicAssessment
                          framework.observationalRegime ∧
                      ¬framework.allPossibleSystematicsExcludedAt
                        framework.systematicAssessment
                          framework.observationalRegime

def EstablishedSystematicAssessment
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedPrimaryCosmologicalFit ∧
    framework.reddeningSubsetsAssessedAt
          framework.systematicAssessment framework.primaryFitSample
            framework.primaryFitC framework.observationalRegime ∧
        framework.malmquistDifferenceBoundedAt
            framework.systematicAssessment framework.lowRedshiftSample
              framework.highRedshiftSample framework.observationalRegime ∧
          framework.crossFilterAndMetallicityErrorsBoundedAt
              framework.systematicAssessment framework.standardization
                framework.observationalRegime ∧
            framework.identifiedErrorBudgetCombinedAt
                framework.systematicAssessment framework.observationalRegime ∧
              framework.identifiedSystematicRefitPreservesPositiveLambdaAt
                  framework.systematicAssessment framework.primaryFitC
                    framework.observationalRegime ∧
                framework.conclusionRobustToAssessedSystematicsAt
                    framework.systematicAssessment
                      framework.accelerationInterpretation
                        framework.observationalRegime ∧
                  framework.zeroLambdaAlternativeRequiresDimmingAt
                        framework.systematicAssessment
                          (3 / 20 : ℚ) (3 / 20 : ℚ)
                            framework.observationalRegime ∧
                    framework.greyDustLoopholeUnquantifiedAt
                        framework.systematicAssessment
                          framework.observationalRegime ∧
                      framework.luminosityEvolutionLoopholeUnquantifiedAt
                          framework.systematicAssessment
                            framework.observationalRegime ∧
                        ¬framework.allPossibleSystematicsExcludedAt
                          framework.systematicAssessment
                            framework.observationalRegime

theorem identified_error_budget_preserves_result_with_loopholes_visible
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (calculation : framework.SystematicAssessmentCalculation) :
    framework.EstablishedSystematicAssessment :=
  ⟨fit, calculation fit⟩


theorem established_systematics_bound_the_actual_relative_selection_shift
    (framework : SupernovaCosmologyFramework T) (assessment : framework.EstablishedSystematicAssessment) :
    let comparison := framework.malmquistBiasReadout framework.systematicAssessment
      framework.lowRedshiftSample framework.highRedshiftSample framework.observationalRegime;
    -(1 / 100 : Real) ≤ comparison.observedContrast - comparison.referenceContrast ∧
      comparison.observedContrast - comparison.referenceContrast ≤ 3 / 100 := by
  dsimp only []
  rw [StandardCandleSelection.the_observed_contrast_retains_only_the_difference_of_biases]
  exact assessment.2.2.1


theorem established_systematics_retain_zero_lambda_dimming_requirement
    (framework : SupernovaCosmologyFramework T)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.zeroLambdaAlternativeRequiresDimmingAt
      framework.systematicAssessment (3 / 20 : ℚ) (3 / 20 : ℚ)
        framework.observationalRegime := by
  rcases systematics with
    ⟨_fit, _reddening, _malmquist, _crossFilterMetallicity,
      _identifiedBudget, _refit, _robust, dimming, _greyDust,
      _evolution, _notExhaustive⟩
  exact dimming

def ConsequenceAndComparisonCalculation
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedPrimaryCosmologicalFit →
    framework.ageCalculatedFromFitAt
        framework.ageEstimate framework.primaryFitC
          framework.frwModelFamily framework.observationalRegime ∧
      framework.hubbleTimeAgeEstimateAt
          framework.ageEstimate (93 / 100 : ℚ) (3 / 50 : ℚ)
            (3 / 50 : ℚ) framework.observationalRegime ∧
        framework.flatHubbleTimeAgeEstimateAt
            framework.ageEstimate (24 / 25 : ℚ) (9 / 100 : ℚ)
              (7 / 100 : ℚ) framework.observationalRegime ∧
          framework.flatnessAndZeroLambdaJointlyRejectedAt
              framework.primaryFitC framework.lambdaZeroReference
              framework.observationalRegime ∧
            framework.positiveLambdaDoesNotUniquelyIdentifyOntologyAt
                framework.primaryFitC framework.accelerationInterpretation
                  framework.observationalRegime ∧
              framework.separateHighRedshiftSearchAndAnalysisAt
                  framework.description framework.observationalRegime ∧
                framework.lowRedshiftAndTwoHighRedshiftInputsOverlapAt
                    framework.description framework.observationalRegime ∧
                  framework.independentCrossCheckQualifiedAt
                    framework.description framework.observationalRegime

def EstablishedConsequencesAndComparison
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedPrimaryCosmologicalFit ∧
    framework.ageCalculatedFromFitAt
          framework.ageEstimate framework.primaryFitC
            framework.frwModelFamily framework.observationalRegime ∧
      framework.hubbleTimeAgeEstimateAt
          framework.ageEstimate (93 / 100 : ℚ) (3 / 50 : ℚ)
            (3 / 50 : ℚ) framework.observationalRegime ∧
        framework.flatHubbleTimeAgeEstimateAt
            framework.ageEstimate (24 / 25 : ℚ) (9 / 100 : ℚ)
              (7 / 100 : ℚ) framework.observationalRegime ∧
          framework.flatnessAndZeroLambdaJointlyRejectedAt
              framework.primaryFitC framework.lambdaZeroReference
                framework.observationalRegime ∧
            framework.positiveLambdaDoesNotUniquelyIdentifyOntologyAt
                framework.primaryFitC framework.accelerationInterpretation
                  framework.observationalRegime ∧
              framework.separateHighRedshiftSearchAndAnalysisAt
                  framework.description framework.observationalRegime ∧
                framework.lowRedshiftAndTwoHighRedshiftInputsOverlapAt
                    framework.description framework.observationalRegime ∧
                  framework.independentCrossCheckQualifiedAt
                    framework.description framework.observationalRegime

theorem fit_yields_age_and_qualified_independent_comparison
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (calculation : framework.ConsequenceAndComparisonCalculation) :
    framework.EstablishedConsequencesAndComparison :=
  ⟨fit, calculation fit⟩

theorem established_primary_fit_retains_reported_quantitative_results
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit) :
    framework.sampleHasCountAt
          framework.primaryFitSample 54 framework.observationalRegime ∧
      framework.jointOmegaConstraintAt
          framework.primaryFitC (4 / 5 : ℚ) (3 / 5 : ℚ)
            (-1 / 5 : ℚ) (1 / 10 : ℚ) framework.observationalRegime ∧
        framework.flatMatterEstimateAt
            framework.primaryFitC (7 / 25 : ℚ) (9 / 100 : ℚ)
              (2 / 25 : ℚ) (1 / 20 : ℚ) (1 / 25 : ℚ)
                framework.observationalRegime ∧
          framework.positiveLambdaConfidenceAtLeastAt
            framework.primaryFitC (99 / 100 : ℚ)
              framework.observationalRegime := by
  rcases fit with
    ⟨_setup, _formulae, _inclusive, _outlier, _primary, count, _likelihood,
      jointConstraint, flatEstimate, _referenceDisfavored, _positiveLambda,
      confidence, _acceleratingRegion, _accelerationInterpretation,
      _marginalizationFormulae, _posteriorEvidence⟩
  exact ⟨count, jointConstraint, flatEstimate, confidence⟩

theorem established_primary_fit_retains_printed_nuisance_marginalization_formulae
    (framework : SupernovaCosmologyFramework T)
    (fit : framework.EstablishedPrimaryCosmologicalFit) :
    framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae := by
  rcases fit with
    ⟨_setup, _formulae, _inclusive, _outlier, _primary, _count,
      _likelihood, _jointConstraint, _flatEstimate, _referenceDisfavored,
      _positiveLambda, _confidence, _acceleratingRegion,
      _accelerationInterpretation, marginalizationFormulae, _posteriorEvidence⟩
  exact marginalizationFormulae

theorem established_consequences_retain_reported_hubble_time_ages
    (framework : SupernovaCosmologyFramework T)
    (consequences : framework.EstablishedConsequencesAndComparison) :
    framework.hubbleTimeAgeEstimateAt
          framework.ageEstimate (93 / 100 : ℚ) (3 / 50 : ℚ)
            (3 / 50 : ℚ) framework.observationalRegime ∧
      framework.flatHubbleTimeAgeEstimateAt
        framework.ageEstimate (24 / 25 : ℚ) (9 / 100 : ℚ)
          (7 / 100 : ℚ) framework.observationalRegime :=
  ⟨consequences.2.2.1, consequences.2.2.2.1⟩

def CompletePaperResult
    (framework : SupernovaCosmologyFramework T) : Prop :=
  framework.EstablishedStandardizedMagnitudeData ∧
    framework.EstablishedPrimaryCosmologicalFit ∧
      framework.EstablishedSystematicAssessment ∧
        framework.EstablishedConsequencesAndComparison

theorem paper_conclusions_from_distinct_standardization_fit_systematics_and_comparison_routes
    (framework : SupernovaCosmologyFramework T)
    (data : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment)
    (comparison : framework.EstablishedConsequencesAndComparison) :
    framework.CompletePaperResult :=
  ⟨data, fit, systematics, comparison⟩

/-! ## Shared standard-candle acceleration-inference adapter -/

def toSharedStandardCandleAccelerationContext
    (framework : SupernovaCosmologyFramework T) :
    StandardCandleAccelerationInferenceContext
      T.Description T.Sample T.Standardization T.CorrectedData T.Cosmology
        T.Fit T.SystematicAssessment T.Interpretation T.Regime where
  selectedDescription := framework.description
  selectedSample := framework.highRedshiftSample
  selectedCalibration := framework.standardization
  selectedObservation := framework.correctedMagnitudeData
  selectedModelFamily := framework.frwModelFamily
  selectedReferenceModel := framework.lambdaZeroReference
  selectedFit := framework.primaryFitC
  selectedSystematicAssessment := framework.systematicAssessment
  selectedAccelerationInterpretation := framework.accelerationInterpretation
  selectedRegime := framework.observationalRegime
  descriptionValidAt := framework.descriptionValidAt
  sampleSelectedAt := fun sample regime =>
    framework.observationalSamplesConstructedAt
      framework.lowRedshiftSample sample framework.spectra
        framework.photometry regime
  standardCandleCalibrationAppliedAt :=
    fun standardization sample regime =>
      framework.crossFilterCorrectionsCalculatedAt
          standardization framework.photometry sample regime ∧
        framework.widthLuminosityStandardizationAppliedAt
          standardization framework.lowRedshiftSample sample regime
  magnitudeRedshiftDataConstructedAt :=
    fun observation standardization sample regime =>
      framework.correctedEffectiveMagnitudesConstructedAt
          observation standardization framework.lowRedshiftSample sample
            regime ∧
        framework.correlatedAndIntrinsicUncertaintiesAssignedAt
          observation regime
  evidenceAccessibleAt :=
    framework.correlatedAndIntrinsicUncertaintiesAssignedAt
  evidenceObtainsAt := fun observation regime =>
    framework.correctedEffectiveMagnitudesConstructedAt
      observation framework.standardization framework.lowRedshiftSample
        framework.highRedshiftSample regime
  modelFamilyValidAt := fun model regime =>
    framework.frwMagnitudeRedshiftFamilySelectedAt model regime ∧
      framework.modelFamilyValidForSelectedRedshiftsAt
        model framework.highRedshiftWindow regime
  referenceModelSelectedAt := framework.lambdaZeroReferenceModelAt
  referenceModelNonacceleratingAt :=
    framework.referenceModelNonacceleratingAt
  modelFamilyFitCalculatedAt := framework.likelihoodCalculatedAt
  evidenceSupportsModelFamilyAt := fun observation model regime =>
    framework.likelihoodCalculatedAt
        framework.primaryFitC observation model regime ∧
      framework.positiveLambdaRegionPreferredAt
        framework.primaryFitC model regime
  referenceModelDisfavoredAt := framework.lambdaZeroReferenceDisfavoredAt
  preferredFitRegionCalculatedAt := fun fit model regime =>
    framework.positiveLambdaRegionPreferredAt fit model regime ∧
      framework.PrimaryPosteriorEvidence
  fitRegionSupportsAccelerationAt := fun fit model interpretation regime =>
    framework.fitRegionPredominantlyAcceleratingAt
        fit interpretation regime ∧
      framework.PrimaryPosteriorEvidence ∧
      framework.fitPreferenceInterpretedAsCurrentAccelerationAt
        interpretation fit model regime
  evidenceIndicatesAccelerationAt := fun _ interpretation regime =>
    framework.PrimaryPosteriorEvidence ∧
    framework.fitPreferenceInterpretedAsCurrentAccelerationAt
      interpretation framework.primaryFitC framework.frwModelFamily regime
  identifiedSystematicsAssessedAt :=
    fun assessment _ fit regime =>
      framework.identifiedErrorBudgetCombinedAt assessment regime ∧
        framework.identifiedSystematicRefitPreservesPositiveLambdaAt
          assessment fit regime
  resultRobustToAssessedSystematicsAt :=
    framework.conclusionRobustToAssessedSystematicsAt
  unquantifiedAlternativesRemainAt := fun assessment regime =>
    framework.greyDustLoopholeUnquantifiedAt assessment regime ∧
      framework.luminosityEvolutionLoopholeUnquantifiedAt
          assessment regime ∧
        ¬framework.allPossibleSystematicsExcludedAt assessment regime

def selectedStandardCandleAccelerationModel
    (framework : SupernovaCosmologyFramework T) :
    StandardCandleAccelerationInferenceModel
      T.Description T.Sample T.Standardization T.CorrectedData T.Cosmology
        T.Fit T.SystematicAssessment T.Interpretation T.Regime :=
  framework.toSharedStandardCandleAccelerationContext.modelAt

theorem shared_standard_candle_model_retains_paper_semantics
    (framework : SupernovaCosmologyFramework T) :
    framework.toSharedStandardCandleAccelerationContext
      |>.SelectedStandardCandleSemanticsAt
        framework.selectedStandardCandleAccelerationModel :=
  rfl

theorem perlmutter_inputs_realize_selected_standard_candle_setup
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (modelSetup : framework.FitModelSetup) :
    framework.toSharedStandardCandleAccelerationContext
      |>.SelectedStandardCandleSetupAt
        framework.selectedStandardCandleAccelerationModel := by
  rcases standardized with
    ⟨observationalSetup, crossFilter, _galacticExtinction,
      _timeDilation, widthLuminosity,
      correctedMagnitudes, _equationOne, assignedUncertainties⟩
  rcases observationalSetup with
    ⟨valid, _highCount, _lowCount, _window, _classified, _redshifts,
      _calibratedPhotometry, _matchedProcedures, samplesConstructed⟩
  rcases modelSetup with
    ⟨familySelected, familyValid, referenceSelected,
      referenceNonaccelerating, _hubbleFreeDistance, _frwFormula,
      _marginalizationFormulae, _simultaneousNuisance,
      _bayesianFrequentist, _magnitudeFlux⟩
  exact
    ⟨framework.shared_standard_candle_model_retains_paper_semantics,
      ⟨⟨valid, samplesConstructed, ⟨crossFilter, widthLuminosity⟩,
          ⟨correctedMagnitudes, assignedUncertainties⟩,
          assignedUncertainties, correctedMagnitudes⟩,
        ⟨⟨familySelected, familyValid⟩, referenceSelected,
          referenceNonaccelerating⟩⟩⟩

theorem paper_results_make_shared_standard_candle_route_applicable
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.StandardCandleAccelerationRouteApplicableAt
        framework.selectedStandardCandleAccelerationModel := by
  let context := framework.toSharedStandardCandleAccelerationContext
  let model := framework.selectedStandardCandleAccelerationModel
  have selectedSetup :=
    framework.perlmutter_inputs_realize_selected_standard_candle_setup
      standardized fit.1.2
  rcases fit with
    ⟨_fitSetup, _formulae, _inclusiveFit, _outlierFit, _primaryFit,
      _primaryCount,
      likelihood, _jointConstraint, _flatMatterEstimate,
      referenceDisfavored, preferredRegion, _positiveLambdaConfidence,
      acceleratingRegion, accelerationInterpretation,
      _marginalizationFormulae, posteriorEvidence⟩
  rcases systematics with
    ⟨_fitAgain, _reddeningSubsets, _malmquistBound,
      _crossFilterMetallicity, identifiedBudget, refitPreserves,
      robustToAssessed, _zeroLambdaDimming, greyDust,
      luminosityEvolution, alternativesNotExcluded⟩
  have fitCalculation : context.CosmologicalFitCalculationAt model := by
    intro _
    exact
      ⟨likelihood, ⟨likelihood, preferredRegion⟩,
        referenceDisfavored, ⟨preferredRegion, posteriorEvidence⟩⟩
  have acceleration :
      context.AccelerationInterpretationCalculationAt model := by
    intro _
    exact
      ⟨⟨acceleratingRegion, posteriorEvidence, accelerationInterpretation⟩,
        ⟨posteriorEvidence, accelerationInterpretation⟩⟩
  have systematicAssessment :
      context.RobustnessAssessmentCalculationAt model := by
    intro _
    exact
      ⟨⟨identifiedBudget, refitPreserves⟩, robustToAssessed,
        ⟨greyDust, luminosityEvolution, alternativesNotExcluded⟩⟩
  exact context.inputs_make_standard_candle_acceleration_route_applicable
    selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2 fitCalculation
      acceleration systematicAssessment

/-!
Execute the Perlmutter route from raw sample, standardization, fit-progression,
interpretation, and systematic-refit premises. No established corrected data,
primary fit, or terminal shared inference is accepted as an input.
-/
theorem
    perlmutter_calculation_stages_make_shared_standard_candle_route_applicable
    (framework : SupernovaCosmologyFramework T)
    (observationalSetup : framework.ObservationalSampleSetup)
    (standardizationCalculation : framework.StandardizationCalculation)
    (modelSetup : framework.FitModelSetup)
    (fitProgression : framework.FitProgressionCalculation)
    (posteriorCalculation : framework.PrimaryPosteriorCalculation)
    (interpretation : framework.CosmologicalInterpretationCalculation)
    (systematicCalculation : framework.SystematicAssessmentCalculation) :
    framework.toSharedStandardCandleAccelerationContext
      |>.StandardCandleAccelerationRouteApplicableAt
        framework.selectedStandardCandleAccelerationModel := by
  have standardized :=
    framework.cross_filter_stretch_and_extinction_reductions_establish_corrected_data
      observationalSetup standardizationCalculation
  have simultaneousSetup : framework.SimultaneousFitSetup :=
    ⟨standardized, modelSetup⟩
  have formulae :=
    framework.standardized_data_and_fit_model_retain_printed_magnitude_relations
      standardized modelSetup
  have marginalizationFormulae :=
    framework.fit_model_setup_retains_printed_nuisance_marginalization_formulae
      modelSetup
  have fit :=
    framework.fit_progression_and_scoped_interpretation_establish_primary_result
      simultaneousSetup formulae marginalizationFormulae fitProgression
        posteriorCalculation interpretation
  have systematics :=
    framework.identified_error_budget_preserves_result_with_loopholes_visible
      fit systematicCalculation
  exact framework.paper_results_make_shared_standard_candle_route_applicable
    standardized fit systematics

/-- The raw Perlmutter route retained by the source-sensitive explanation. -/
def perlmutterStandardCandleAccelerationDerivationObtains
    (framework : SupernovaCosmologyFramework T) :
    PerlmutterStandardCandleAccelerationDerivation -> Prop
  | .stretchStandardizationFitABCSystematicRefitAndOpenLoopholes =>
      framework.ObservationalSampleSetup ∧
        framework.StandardizationCalculation ∧
          framework.FitModelSetup ∧
            framework.FitProgressionCalculation ∧
              framework.PrimaryPosteriorCalculation ∧
              framework.CosmologicalInterpretationCalculation ∧
                framework.SystematicAssessmentCalculation

/-!
Perlmutter's source route begins with the low/high-redshift samples and
executes cross-filter and stretch standardization, the A/B/C fit progression,
the accelerating-region interpretation, and identified-systematic refits
while retaining grey-dust and luminosity-evolution loopholes.
-/
theorem
    stretch_fit_progression_realizes_source_structural_acceleration_explanation
    (framework : SupernovaCosmologyFramework T)
    (observationalSetup : framework.ObservationalSampleSetup)
    (standardizationCalculation : framework.StandardizationCalculation)
    (modelSetup : framework.FitModelSetup)
    (fitProgression : framework.FitProgressionCalculation)
    (posteriorCalculation : framework.PrimaryPosteriorCalculation)
    (interpretation : framework.CosmologicalInterpretationCalculation)
    (systematicCalculation : framework.SystematicAssessmentCalculation) :
    framework.toSharedStandardCandleAccelerationContext
      |>.RouteSourceStructuralStandardCandleAccelerationExplanationAt
        framework.selectedStandardCandleAccelerationModel
          .stretchStandardizationFitABCSystematicRefitAndOpenLoopholes
            framework.perlmutterStandardCandleAccelerationDerivationObtains := by
  have applicable :=
    framework
      |>.perlmutter_calculation_stages_make_shared_standard_candle_route_applicable
        observationalSetup standardizationCalculation modelSetup
          fitProgression posteriorCalculation interpretation systematicCalculation
  have sourceRealized :
      framework.perlmutterStandardCandleAccelerationDerivationObtains
        .stretchStandardizationFitABCSystematicRefitAndOpenLoopholes :=
    ⟨observationalSetup, standardizationCalculation, modelSetup,
      fitProgression, posteriorCalculation, interpretation, systematicCalculation⟩
  exact
    framework.toSharedStandardCandleAccelerationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_standard_candle_acceleration_explanation
        .stretchStandardizationFitABCSystematicRefitAndOpenLoopholes
          framework.perlmutterStandardCandleAccelerationDerivationObtains
            sourceRealized applicable

theorem paper_results_realize_shared_standard_candle_acceleration_inference
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.EstablishedStandardCandleAccelerationInferenceAt
        framework.selectedStandardCandleAccelerationModel :=
  framework.toSharedStandardCandleAccelerationContext
    |>.applicable_route_establishes_standard_candle_acceleration_inference
      (framework.paper_results_make_shared_standard_candle_route_applicable
        standardized fit systematics)

/--
Sections 3-6 of the original author manuscript (PDF pp. 5-11) realize the
direct shared proposition: corrected magnitudes support the selected FRW fit,
the nonaccelerating comparison is disfavored, the preferred region is
interpreted as current acceleration, and identified-systematic robustness
coexists with grey-dust and luminosity-evolution loopholes.
-/
theorem primary_fit_exhibits_nonvacuous_shared_standard_candle_acceleration_inference
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.selectedStandardCandleAccelerationModel
      |>.NonvacuousStandardCandleAccelerationInferenceAt :=
  framework.toSharedStandardCandleAccelerationContext
    |>.established_inference_exhibits_nonvacuous_standard_candle_acceleration_inference
      (framework.paper_results_realize_shared_standard_candle_acceleration_inference
        standardized fit systematics)

def OpenScopedAccelerationUncertaintyAssessment
    (framework : SupernovaCosmologyFramework T) : Prop :=
  let model := framework.selectedStandardCandleAccelerationModel
  model.toUncertaintyAssessmentContext.OpenScopedUncertaintyAssessmentAt
    StandardCandleAccelerationInferenceModel.selectedStandardCandleUncertaintySource
      model.systematicAssessment
        model.systematicAssessment model.accelerationInterpretation model.regime

theorem paper_results_realize_open_scoped_uncertainty_assessment
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.OpenScopedAccelerationUncertaintyAssessment := by
  unfold OpenScopedAccelerationUncertaintyAssessment
  exact
    framework.selectedStandardCandleAccelerationModel
      |>.established_inference_realizes_open_scoped_uncertainty_assessment
        framework.toSharedStandardCandleAccelerationContext
          (framework
            |>.paper_results_realize_shared_standard_candle_acceleration_inference
              standardized fit systematics)

def toStandardCandleAccelerationInterpretation
    (framework : SupernovaCosmologyFramework T) :
    StandardCandleAccelerationInferenceInterpretation
      PerlmutterTheory PerlmutterWorld T.Description T.Sample
        T.Standardization T.CorrectedData T.Cosmology T.Fit
          T.SystematicAssessment T.Interpretation T.Regime where
  theoryUsesStandardCandleModel := fun theory model =>
    theory = .standardizedSupernovaCosmology ∧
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
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (modelSetup : framework.FitModelSetup) :
    framework.toSharedStandardCandleAccelerationContext
      |>.TheoryModelGroundingAt
        framework.toStandardCandleAccelerationInterpretation
        .standardizedSupernovaCosmology .observedSupernovaUniverse
        framework.selectedStandardCandleAccelerationModel := by
  apply framework.toSharedStandardCandleAccelerationContext
    |>.theory_model_inputs_establish_grounding
      framework.toStandardCandleAccelerationInterpretation
  · exact
      framework.perlmutter_inputs_realize_selected_standard_candle_setup
        standardized modelSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem paper_results_establish_grounded_shared_standard_candle_inference
    (framework : SupernovaCosmologyFramework T)
    (standardized : framework.EstablishedStandardizedMagnitudeData)
    (fit : framework.EstablishedPrimaryCosmologicalFit)
    (systematics : framework.EstablishedSystematicAssessment) :
    framework.toSharedStandardCandleAccelerationContext
      |>.TheoryModelGroundedStandardCandleAccelerationInferenceAt
        framework.toStandardCandleAccelerationInterpretation
        .standardizedSupernovaCosmology .observedSupernovaUniverse
        framework.selectedStandardCandleAccelerationModel :=
  framework.toSharedStandardCandleAccelerationContext
    |>.established_and_grounding_establish_grounded_result
      (framework
        |>.paper_results_realize_shared_standard_candle_acceleration_inference
          standardized fit systematics)
      (framework.standard_candle_model_inputs_establish_theory_model_grounding
        standardized fit.1.2)

theorem grounded_standard_candle_result_transfers_every_shared_claim
    (framework : SupernovaCosmologyFramework T)
    (grounded :
      framework.toSharedStandardCandleAccelerationContext
        |>.TheoryModelGroundedStandardCandleAccelerationInferenceAt
          framework.toStandardCandleAccelerationInterpretation
          .standardizedSupernovaCosmology .observedSupernovaUniverse
          framework.selectedStandardCandleAccelerationModel) :
    forall claim,
      (framework.toSharedStandardCandleAccelerationContext
        |>.toTheoryModelContext
          framework.toStandardCandleAccelerationInterpretation
        |>.theoryEntails
          (StandardCandleAccelerationInferenceContext.standardCandleTheoryAt
            PerlmutterTheory.standardizedSupernovaCosmology
            framework.selectedStandardCandleAccelerationModel)
          claim ()) ∧
      (framework.toSharedStandardCandleAccelerationContext
        |>.toTheoryModelContext
          framework.toStandardCandleAccelerationInterpretation
        |>.trueIn
          (StandardCandleAccelerationInferenceContext.standardCandleWorldAt
            PerlmutterWorld.observedSupernovaUniverse
            framework.selectedStandardCandleAccelerationModel)
          claim ()) :=
  framework.toSharedStandardCandleAccelerationContext
    |>.grounded_inference_transfers_every_shared_claim grounded

namespace Countermodels

noncomputable def uncalibratedMagnitudeModel : StandardCandleCalibration.Calibration where
  hubbleScale := 60
  absoluteMagnitude := -19
  distanceMpc := 100

noncomputable def rescaledMagnitudeModel : StandardCandleCalibration.Calibration :=
  uncalibratedMagnitudeModel.rescale 3

theorem relative_magnitudes_do_not_identify_the_hubble_scale :
    (uncalibratedMagnitudeModel.Domain ∧ rescaledMagnitudeModel.Domain ∧
      rescaledMagnitudeModel.hubbleFreeDistance = uncalibratedMagnitudeModel.hubbleFreeDistance ∧
      rescaledMagnitudeModel.hubbleFreeIntercept = uncalibratedMagnitudeModel.hubbleFreeIntercept ∧
      rescaledMagnitudeModel.apparentMagnitude = uncalibratedMagnitudeModel.apparentMagnitude) ∧
    rescaledMagnitudeModel.hubbleScale ≠ uncalibratedMagnitudeModel.hubbleScale := by
  have domain : uncalibratedMagnitudeModel.Domain := by
    norm_num [uncalibratedMagnitudeModel, StandardCandleCalibration.Calibration.Domain]
  refine ⟨⟨domain,
    uncalibratedMagnitudeModel.positive_rescaling_preserves_the_physical_domain domain 3 (by norm_num),
    uncalibratedMagnitudeModel.positive_rescaling_preserves_hubble_free_distance 3 (by norm_num),
    uncalibratedMagnitudeModel.positive_rescaling_preserves_the_fitted_intercept domain 3 (by norm_num),
    uncalibratedMagnitudeModel.positive_rescaling_preserves_every_apparent_magnitude domain 3 (by norm_num)⟩, ?_⟩
  norm_num [rescaledMagnitudeModel, uncalibratedMagnitudeModel, StandardCandleCalibration.Calibration.rescale]

def vacuousStandardCandleContext :
    StandardCandleAccelerationInferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  PhysicsLogic.Framework.StandardCandleAccelerationInferenceCountermodels.outputsWithoutSelectedSetupContext

def vacuousStandardCandleModel := vacuousStandardCandleContext.modelAt

/--
The shared standard-candle model makes all three Perlmutter-style fit,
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

structure ReducedMagnitudeRelationModel where
  effectiveMagnitude : Real
  observedRMagnitude : Real
  widthCorrection : Real
  crossFilterCorrection : Real
  extinction : Real
  widthSlope : Real
  stretch : Real
  predictedMagnitude : Real
  hubbleFreeAbsoluteMagnitude : Real
  loggedLuminosityDistance : Real
  residual : Real

def hasNamedCorrectedMagnitudeAndFRWFit
    (model : ReducedMagnitudeRelationModel) : Prop :=
  0 < model.stretch ∧ 0 ≤ model.extinction

def realizesPrintedMagnitudeRelations
    (model : ReducedMagnitudeRelationModel) : Prop :=
  model.effectiveMagnitude =
      model.observedRMagnitude + model.widthCorrection -
        model.crossFilterCorrection - model.extinction ∧
    model.widthCorrection =
      model.widthSlope * (model.stretch - 1) ∧
      model.predictedMagnitude =
        model.hubbleFreeAbsoluteMagnitude +
          5 * model.loggedLuminosityDistance ∧
        model.residual =
          model.effectiveMagnitude - model.predictedMagnitude

def wrongPrintedMagnitudeRelationModel : ReducedMagnitudeRelationModel where
  effectiveMagnitude := 0
  observedRMagnitude := 0
  widthCorrection := 1
  crossFilterCorrection := 0
  extinction := 0
  widthSlope := 0
  stretch := 1
  predictedMagnitude := 0
  hubbleFreeAbsoluteMagnitude := 0
  loggedLuminosityDistance := 0
  residual := 0

theorem named_corrected_magnitude_and_frw_fit_do_not_supply_printed_relations :
    hasNamedCorrectedMagnitudeAndFRWFit
        wrongPrintedMagnitudeRelationModel ∧
      ¬realizesPrintedMagnitudeRelations
        wrongPrintedMagnitudeRelationModel := by
  norm_num [hasNamedCorrectedMagnitudeAndFRWFit,
    realizesPrintedMagnitudeRelations, wrongPrintedMagnitudeRelationModel]

structure ReducedNuisanceMarginalizationModel where
  selectedNuisanceParameterCount : Nat
  marginalizedProbability : Real
  jointProbabilityDensity : Real → Real → Real

def hasNamedNuisanceParameterFit
    (model : ReducedNuisanceMarginalizationModel) : Prop :=
  model.selectedNuisanceParameterCount = 2 ∧
    0 ≤ model.marginalizedProbability

noncomputable def realizesPrintedNuisanceMarginalization
    (model : ReducedNuisanceMarginalizationModel) : Prop :=
  (∀ widthLuminositySlope,
      MeasureTheory.Integrable
        (fun hubbleFreeAbsoluteMagnitude =>
          model.jointProbabilityDensity hubbleFreeAbsoluteMagnitude
            widthLuminositySlope)
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable
      (fun widthLuminositySlope =>
        MeasureTheory.integral MeasureTheory.volume
          (fun hubbleFreeAbsoluteMagnitude =>
            model.jointProbabilityDensity hubbleFreeAbsoluteMagnitude
              widthLuminositySlope))
      MeasureTheory.volume ∧
      model.marginalizedProbability =
        MeasureTheory.integral MeasureTheory.volume
          (fun widthLuminositySlope =>
            MeasureTheory.integral MeasureTheory.volume
              (fun hubbleFreeAbsoluteMagnitude =>
                model.jointProbabilityDensity hubbleFreeAbsoluteMagnitude
                  widthLuminositySlope))

def wrongPrintedNuisanceMarginalization :
    ReducedNuisanceMarginalizationModel where
  selectedNuisanceParameterCount := 2
  marginalizedProbability := 1
  jointProbabilityDensity := fun _ _ => 0

theorem named_nuisance_fit_does_not_supply_printed_marginalization :
    hasNamedNuisanceParameterFit wrongPrintedNuisanceMarginalization ∧
      ¬realizesPrintedNuisanceMarginalization
        wrongPrintedNuisanceMarginalization := by
  norm_num [hasNamedNuisanceParameterFit,
    realizesPrintedNuisanceMarginalization,
    wrongPrintedNuisanceMarginalization]

structure ReducedPerlmutterInferenceRouteModel where
  standardizedMagnitudeCount : Nat
  positiveDistanceCount : Nat
  admissibleFRWModelCount : Nat
  fitEvaluationCount : Nat
  preferredFitCount : Nat
  preferredLambdaDensityValue : Real
  compatibleOntologyCount : Nat
  identifiedSystematicCount : Nat
  unmodeledAlternativeCount : Nat
  separateHighRedshiftAnalysisCount : Nat
  sharedLowRedshiftInputCount : Nat
  sharedHighRedshiftInputCount : Nat
  sharedKCorrectionCount : Nat

def standardizedMagnitudeDataAvailable
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  0 < model.standardizedMagnitudeCount ∧
    model.standardizedMagnitudeCount ≤ model.positiveDistanceCount

def preferredCosmologyFitAvailable
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  0 < model.admissibleFRWModelCount ∧
    0 < model.fitEvaluationCount ∧ 0 < model.preferredFitCount

def uniqueCosmologicalOntology
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  model.compatibleOntologyCount = 1

def positiveLambdaPreference
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  preferredCosmologyFitAvailable model ∧
    0 < model.preferredLambdaDensityValue

def identifiedSystematicBudgetAvailable
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  0 < model.identifiedSystematicCount

def unmodeledLoopholesClosed
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  model.unmodeledAlternativeCount = 0

def separateHighRedshiftAnalysisAvailable
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  1 < model.separateHighRedshiftAnalysisCount

def statisticallyDisjointInputs
    (model : ReducedPerlmutterInferenceRouteModel) : Prop :=
  model.sharedLowRedshiftInputCount = 0 ∧
    model.sharedHighRedshiftInputCount = 0 ∧
      model.sharedKCorrectionCount = 0

def standardizedWithoutFit : ReducedPerlmutterInferenceRouteModel :=
  { standardizedMagnitudeCount := 54
    positiveDistanceCount := 54
    admissibleFRWModelCount := 1
    fitEvaluationCount := 0
    preferredFitCount := 0
    preferredLambdaDensityValue := 0
    compatibleOntologyCount := 2
    identifiedSystematicCount := 0
    unmodeledAlternativeCount := 2
    separateHighRedshiftAnalysisCount := 1
    sharedLowRedshiftInputCount := 0
    sharedHighRedshiftInputCount := 0
    sharedKCorrectionCount := 0 }

theorem corrected_magnitudes_do_not_select_a_cosmology_without_a_fit :
    standardizedMagnitudeDataAvailable standardizedWithoutFit ∧
      ¬preferredCosmologyFitAvailable standardizedWithoutFit := by
  norm_num [standardizedMagnitudeDataAvailable,
    preferredCosmologyFitAvailable, standardizedWithoutFit]

def preferenceWithoutOntology : ReducedPerlmutterInferenceRouteModel :=
  { standardizedMagnitudeCount := 54
    positiveDistanceCount := 54
    admissibleFRWModelCount := 1
    fitEvaluationCount := 1
    preferredFitCount := 1
    preferredLambdaDensityValue := 1
    compatibleOntologyCount := 2
    identifiedSystematicCount := 0
    unmodeledAlternativeCount := 2
    separateHighRedshiftAnalysisCount := 1
    sharedLowRedshiftInputCount := 0
    sharedHighRedshiftInputCount := 0
    sharedKCorrectionCount := 0 }

theorem positive_lambda_preference_does_not_identify_unique_ontology :
    standardizedMagnitudeDataAvailable preferenceWithoutOntology ∧
      positiveLambdaPreference preferenceWithoutOntology ∧
        ¬uniqueCosmologicalOntology preferenceWithoutOntology := by
  norm_num [standardizedMagnitudeDataAvailable,
    preferredCosmologyFitAvailable, positiveLambdaPreference,
    uniqueCosmologicalOntology, preferenceWithoutOntology]

def boundedButNotExhaustive : ReducedPerlmutterInferenceRouteModel :=
  { standardizedMagnitudeCount := 54
    positiveDistanceCount := 54
    admissibleFRWModelCount := 1
    fitEvaluationCount := 1
    preferredFitCount := 1
    preferredLambdaDensityValue := 1
    compatibleOntologyCount := 2
    identifiedSystematicCount := 6
    unmodeledAlternativeCount := 2
    separateHighRedshiftAnalysisCount := 1
    sharedLowRedshiftInputCount := 0
    sharedHighRedshiftInputCount := 0
    sharedKCorrectionCount := 0 }

theorem an_identified_error_budget_does_not_close_unmodeled_loopholes :
    preferredCosmologyFitAvailable boundedButNotExhaustive ∧
      identifiedSystematicBudgetAvailable boundedButNotExhaustive ∧
        ¬unmodeledLoopholesClosed boundedButNotExhaustive := by
  norm_num [preferredCosmologyFitAvailable,
    identifiedSystematicBudgetAvailable, unmodeledLoopholesClosed,
    boundedButNotExhaustive]

def separateAnalysisWithSharedInputs :
    ReducedPerlmutterInferenceRouteModel :=
  { standardizedMagnitudeCount := 54
    positiveDistanceCount := 54
    admissibleFRWModelCount := 1
    fitEvaluationCount := 1
    preferredFitCount := 1
    preferredLambdaDensityValue := 1
    compatibleOntologyCount := 2
    identifiedSystematicCount := 6
    unmodeledAlternativeCount := 2
    separateHighRedshiftAnalysisCount := 2
    sharedLowRedshiftInputCount := 1
    sharedHighRedshiftInputCount := 2
    sharedKCorrectionCount := 1 }

theorem a_separate_high_redshift_analysis_need_not_have_disjoint_inputs :
    separateHighRedshiftAnalysisAvailable separateAnalysisWithSharedInputs ∧
      ¬statisticallyDisjointInputs separateAnalysisWithSharedInputs := by
  norm_num [separateHighRedshiftAnalysisAvailable,
    statisticallyDisjointInputs, separateAnalysisWithSharedInputs]

end Countermodels

end SupernovaCosmologyFramework

end PhysicsLogic.Papers.PerlmutterEtAl1999
