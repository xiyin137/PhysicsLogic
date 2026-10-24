import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Framework.PowerSpectrumSamplingVariance
import PhysicsLogic.Paradigm.CosmologicalInference

/-!
# Formal Logic of Knox's 1995 CMB Forecast Paper

This module parses the logical structure of Knox's original CMB parameter
forecast. Boltzmann evolution, estimator-distribution calculations,
foreground separation, and Monte Carlo likelihood calculations remain
explicit proposition-valued hypotheses with their exact downstream outputs.

The central logical distinctions are retained:

* an ensemble angular spectrum is not the spectrum of every possible sky;
* eliminating detector noise does not eliminate cosmic variance;
* angular resolution and total detector weight play different roles;
* a conditional statistical forecast is not a total error budget;
* an inflationary consistency relation can hold while remaining hard to test;
* a cosmological constant changes the relation inferred from CMB quadrupoles.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Knox1995

open PhysicsLogic.Philosophy.Observability
open MeasureTheory ProbabilityTheory PhysicsLogic.Framework
open scoped BigOperators

universe u

structure CMBTypes where
  Model : Type u
  Sky : Type u
  Multipole : Type u
  Estimate : Type u
  Spectrum : Type u
  Experiment : Type u
  Beam : Type u
  NoiseModel : Type u
  DetectorNoise : Type u
  Parameter : Type u
  Likelihood : Type u
  ForegroundModel : Type u
  CosmologicalParameter : Type u

/-- The physical sky and detector-noise realization are distinct. The sky
ensemble is the first marginal of this joint experiment ensemble. -/
structure HarmonicSkyMap (Sky Noise : Type u) (n : Nat)
    [MeasurableSpace Sky] [MeasurableSpace Noise] where
  ensembleMeasure : Measure (Sky × Noise)
  signalAmplitude : Fin n → Sky → Real
  noiseAmplitude : Fin n → Noise → Real

namespace HarmonicSkyMap

variable {Sky Noise : Type u} {n : Nat} [MeasurableSpace Sky] [MeasurableSpace Noise]

local instance : MeasurableSpace (Fin n) := ⊤

noncomputable section

def noiseFreeReadout (skyMap : HarmonicSkyMap Sky Noise n) :
    QuadraticFieldSampling.Readout Sky (Fin n) where
  ensembleMeasure := skyMap.ensembleMeasure.map Prod.fst
  observationMeasure := Measure.count
  amplitude := skyMap.signalAmplitude
  gain := 1
  noisePower := 0

/-- Appendix equations (26)-(30): beam-smoothed signal plus detector noise,
followed by subtraction of the noise mean power and beam deconvolution. -/
def measuredReadout (skyMap : HarmonicSkyMap Sky Noise n)
    (beamExponent noisePower : Real) :
    QuadraticFieldSampling.Readout (Sky × Noise) (Fin n) where
  ensembleMeasure := skyMap.ensembleMeasure
  observationMeasure := Measure.count
  amplitude := fun mode sample =>
    Real.exp (-beamExponent / 2) * skyMap.signalAmplitude mode sample.1 +
      skyMap.noiseAmplitude mode sample.2
  gain := Real.exp beamExponent
  noisePower := noisePower

def gaussianModeMeasure (n : Nat) (totalPower : Real) : Measure (Fin n → Real) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 totalPower.toNNReal)

def calibratedQuadraticStatistic (gain noisePower : Real) (values : Fin n → Real) : Real :=
  gain * ((n : Real)⁻¹ * ∑ mode, values mode ^ 2 - noisePower)

/-- This is an affine Gaussian-square law, not a bare chi-square law. -/
def affineGaussianSquareLaw (n : Nat) (gain noisePower totalPower : Real) : Measure Real :=
  (gaussianModeMeasure n totalPower).map (calibratedQuadraticStatistic gain noisePower)

def GaussianModeLawAt {Sample : Type u} [MeasurableSpace Sample]
    (readout : QuadraticFieldSampling.Readout Sample (Fin n)) (totalPower : Real) : Prop :=
  readout.ensembleMeasure.map (fun sample mode => readout.amplitude mode sample) =
    gaussianModeMeasure n totalPower

theorem gaussian_mode_law_determines_affine_estimator_distribution
    {Sample : Type u} [MeasurableSpace Sample]
    (readout : QuadraticFieldSampling.Readout Sample (Fin n))
    (counting : readout.observationMeasure = Measure.count) (totalPower : Real)
    (measurableModes : ∀ mode, Measurable (readout.amplitude mode))
    (law : GaussianModeLawAt readout totalPower) :
    readout.ensembleMeasure.map readout.estimator =
      affineGaussianSquareLaw n readout.gain readout.noisePower totalPower := by
  have mass : readout.observationMass = (n : Real) := by
    simpa only [Fintype.card_fin] using readout.counting_observation_mass counting
  have statistic : readout.estimator = fun sample =>
      calibratedQuadraticStatistic readout.gain readout.noisePower
        (fun mode => readout.amplitude mode sample) := by
    funext sample
    simp [QuadraticFieldSampling.Readout.estimator, QuadraticFieldSampling.Readout.power,
      QuadraticFieldSampling.Readout.rawPower, calibratedQuadraticStatistic, mass, counting]
  have vectorMeasurable : Measurable (fun sample mode => readout.amplitude mode sample) :=
    measurable_pi_iff.mpr measurableModes
  have statisticMeasurable : Measurable
      (calibratedQuadraticStatistic (n := n) readout.gain readout.noisePower) := by
    unfold calibratedQuadraticStatistic
    fun_prop
  rw [statistic]
  calc
    _ = (readout.ensembleMeasure.map (fun sample mode => readout.amplitude mode sample)).map
        (calibratedQuadraticStatistic readout.gain readout.noisePower) :=
      (Measure.map_map statisticMeasurable vectorMeasurable).symm
    _ = _ := congrArg (fun distribution : Measure (Fin n → Real) => distribution.map
      (calibratedQuadraticStatistic readout.gain readout.noisePower)) law

end

end HarmonicSkyMap

/-- The paper-local stochastic route used for the shared variance result. -/
inductive KnoxSamplingVarianceDerivation where
  | fullSkyChiSquareNoiseFreeVariance
deriving DecidableEq, Repr

noncomputable def forecastScalarTiltUncertainty : ℝ := 16 / 1000

noncomputable def forecastTensorRatioUncertainty : ℝ := 11 / 100

noncomputable def forecastPivotAmplitudeRelativeUncertainty : ℝ := 3 / 1000

def consistencyTestTensorRatio : ℝ := 1

noncomputable def consistencyTestTensorTilt : ℝ := -(1 / 7)

def lowestOrderConsistencyRelation
    (tensorRatio tensorTilt : ℝ) : Prop :=
  tensorRatio = -7 * tensorTilt

def correctedConsistencyRelation
    (tensorRatio tensorTilt scalarCorrection tensorCorrection : ℝ) : Prop :=
  tensorRatio = -7 * (tensorCorrection / scalarCorrection) * tensorTilt

/--
Paper-local value readout for Knox's author-manuscript p. 8 equations
(4)-(5). The multipole remains an integer index, while the angular power,
weight per solid angle, Gaussian beam width, estimator variance, relative
uncertainty, and explicit noise-free limiting variance are real-valued
readouts. The full estimator distribution and map construction remain
separate imported calculations.
-/
structure EstimatorVarianceFormulaReadout
    (Experiment Multipole Beam : Type u) where
  experiment : Experiment
  multipole : Multipole
  beam : Beam
  multipoleIndexValue : Nat
  angularPowerValue : Real
  weightPerSolidAngleValue : Real
  beamWidthValue : Real
  estimatorVarianceValue : Real
  relativeUncertaintyValue : Real
  noiseFreeVarianceValue : Real

namespace EstimatorVarianceFormulaReadout

variable {Experiment Multipole Beam : Type u}

/--
The source works with physical multipoles `l >= 2`, positive angular power,
positive finite detector weight, and a nonnegative Gaussian beam width.
-/
def FormulaDomainAt
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam) :
    Prop :=
  2 <= readout.multipoleIndexValue /\
    0 < readout.angularPowerValue /\
      0 < readout.weightPerSolidAngleValue /\
        0 <= readout.beamWidthValue

/--
Author manuscript p. 8, equation (4): the diagonal estimator variance is the
sampling factor `2/(2l+1)` times the square of angular power plus the
beam-deconvolved noise term.
-/
def EquationFourEstimatorVarianceAt
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam) :
    Prop :=
  readout.estimatorVarianceValue =
    (2 / (2 * (readout.multipoleIndexValue : Real) + 1)) *
      (readout.angularPowerValue +
          readout.weightPerSolidAngleValue⁻¹ *
            Real.exp
              ((readout.multipoleIndexValue : Real) ^ 2 *
                readout.beamWidthValue ^ 2)) ^ 2

/--
Author manuscript p. 8, equation (5): the relative uncertainty rewrites the
same variance using the printed `l^2 C_l` form. The duplicated `l^2` factors
are retained instead of silently simplifying the source expression.
-/
def EquationFiveRelativeUncertaintyAt
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam) :
    Prop :=
  readout.relativeUncertaintyValue =
    Real.sqrt
        (2 / (2 * (readout.multipoleIndexValue : Real) + 1)) *
      (1 +
        (((readout.multipoleIndexValue : Real) ^ 2 *
              readout.weightPerSolidAngleValue⁻¹ *
              Real.exp
                ((readout.multipoleIndexValue : Real) ^ 2 *
                  readout.beamWidthValue ^ 2)) /
          ((readout.multipoleIndexValue : Real) ^ 2 *
            readout.angularPowerValue)))

/--
The explicit `w = infinity` (`sigma_pix = 0`) limit stated immediately after
equation (4). It is a selected noise-free source value, not a claim that a
finite real detector weight equals infinity.
-/
def EquationFourNoiseFreeLimitAt
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam) :
    Prop :=
  readout.noiseFreeVarianceValue =
    (2 / (2 * (readout.multipoleIndexValue : Real) + 1)) *
      readout.angularPowerValue ^ 2

/-- The complete selected equation-(4)/(5) source formula package. -/
def SourceFormulaAt
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam) :
    Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourEstimatorVarianceAt /\
      readout.EquationFiveRelativeUncertaintyAt /\
        readout.EquationFourNoiseFreeLimitAt

theorem equation_four_noise_free_limit_is_positive
    (readout : EstimatorVarianceFormulaReadout Experiment Multipole Beam)
    (domain : readout.FormulaDomainAt)
    (noiseFree : readout.EquationFourNoiseFreeLimitAt) :
    0 < readout.noiseFreeVarianceValue := by
  rw [noiseFree]
  have angularPowerPositive := domain.2.1
  positivity

/-- An inhabited full-sky quadrupole with unit power and detector weight. -/
noncomputable def physicalQuadrupoleVarianceReadout :
    EstimatorVarianceFormulaReadout Unit Unit Unit where
  experiment := ()
  multipole := ()
  beam := ()
  multipoleIndexValue := 2
  angularPowerValue := 1
  weightPerSolidAngleValue := 1
  beamWidthValue := 0
  estimatorVarianceValue := 8 / 5
  relativeUncertaintyValue := 2 * Real.sqrt (2 / 5)
  noiseFreeVarianceValue := 2 / 5

theorem physical_quadrupole_realizes_printed_variance_and_cosmic_variance :
    physicalQuadrupoleVarianceReadout.SourceFormulaAt ∧
      physicalQuadrupoleVarianceReadout.estimatorVarianceValue = 8 / 5 ∧
        physicalQuadrupoleVarianceReadout.noiseFreeVarianceValue = 2 / 5 := by
  constructor
  · norm_num [SourceFormulaAt, FormulaDomainAt,
      EquationFourEstimatorVarianceAt,
      EquationFiveRelativeUncertaintyAt,
      EquationFourNoiseFreeLimitAt, physicalQuadrupoleVarianceReadout]
    ring
  · norm_num [physicalQuadrupoleVarianceReadout]

namespace Countermodels

def wrongNamedEstimatorVarianceReadout :
    EstimatorVarianceFormulaReadout Unit Unit Unit where
  experiment := ()
  multipole := ()
  beam := ()
  multipoleIndexValue := 2
  angularPowerValue := 1
  weightPerSolidAngleValue := 1
  beamWidthValue := 0
  estimatorVarianceValue := 0
  relativeUncertaintyValue := 0
  noiseFreeVarianceValue := 0

def NamedEstimatorVarianceOutputAt
    (readout : EstimatorVarianceFormulaReadout Unit Unit Unit) : Prop :=
  readout.FormulaDomainAt

/--
A named estimator-variance output does not supply the printed equation-(4)
and equation-(5) source package or its positive noise-free limit.
-/
theorem named_estimator_output_does_not_supply_printed_formula_package :
    NamedEstimatorVarianceOutputAt wrongNamedEstimatorVarianceReadout /\
      Not wrongNamedEstimatorVarianceReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedEstimatorVarianceOutputAt, FormulaDomainAt,
      wrongNamedEstimatorVarianceReadout]
  · intro formulas
    have noiseFree := formulas.2.2.2
    norm_num [EquationFourNoiseFreeLimitAt,
      wrongNamedEstimatorVarianceReadout] at noiseFree

end Countermodels

end EstimatorVarianceFormulaReadout

/-- Equations (2)-(3): full-sky isotropic harmonic covariance and mode count. -/
structure HarmonicSamplingReadout where
  multipoleIndexValue : Nat
  independentModeCountValue : Nat
  angularPowerValue : Real
  modeCovarianceValueAt : Fin (2 * multipoleIndexValue + 1) →
    Fin (2 * multipoleIndexValue + 1) → Real
  fullSkyCoverageFractionValue : Real
  temperatureVarianceContributionValue : Real
  gaussianWindowValue : Real

namespace HarmonicSamplingReadout

def RetainsPrintedFullSkyHarmonicSampling
    (readout : HarmonicSamplingReadout) : Prop :=
  2 ≤ readout.multipoleIndexValue ∧
    readout.independentModeCountValue =
        2 * readout.multipoleIndexValue + 1 ∧
      0 < readout.angularPowerValue ∧
        readout.fullSkyCoverageFractionValue = 1 ∧
          0 < readout.gaussianWindowValue ∧
            (∀ first second,
              readout.modeCovarianceValueAt first second =
                if first = second then readout.angularPowerValue else 0) ∧
              readout.temperatureVarianceContributionValue =
                ((readout.independentModeCountValue : Real) / (4 * Real.pi)) *
                  readout.angularPowerValue * readout.gaussianWindowValue

def AppliesFullSkyEstimator
    (readout : HarmonicSamplingReadout) : Prop :=
  readout.fullSkyCoverageFractionValue = 1 ∧
    readout.independentModeCountValue =
      2 * readout.multipoleIndexValue + 1

theorem printed_full_sky_sampling_retains_real_mode_count
    (readout : HarmonicSamplingReadout)
    (source : readout.RetainsPrintedFullSkyHarmonicSampling) :
    readout.independentModeCountValue = 2 * readout.multipoleIndexValue + 1 ∧
      readout.AppliesFullSkyEstimator :=
  ⟨source.2.1, source.2.2.2.1, source.2.1⟩

theorem printed_full_sky_sampling_retains_five_quadrupole_modes
    (readout : HarmonicSamplingReadout)
    (source : readout.RetainsPrintedFullSkyHarmonicSampling)
    (quadrupole : readout.multipoleIndexValue = 2) :
    readout.independentModeCountValue = 5 ∧ readout.AppliesFullSkyEstimator := by
  have general := readout.printed_full_sky_sampling_retains_real_mode_count source
  exact ⟨by simpa only [quadrupole] using general.1, general.2⟩

end HarmonicSamplingReadout

/-- Manuscript p. 7: pixel noise and detector weight have different scaling. -/
structure DetectorWeightReadout where
  detectorSensitivitySquaredValue : Real
  totalObservationTimeValue : Real
  pixelSolidAngleValue : Real
  pixelObservationTimeValue : Real
  pixelNoiseVarianceValue : Real
  weightPerSolidAngleValue : Real

namespace DetectorWeightReadout

def RetainsPrintedDetectorWeightEquations
    (readout : DetectorWeightReadout) : Prop :=
  0 < readout.detectorSensitivitySquaredValue ∧
    0 < readout.totalObservationTimeValue ∧
      0 < readout.pixelSolidAngleValue ∧
        readout.pixelObservationTimeValue =
            readout.totalObservationTimeValue *
              readout.pixelSolidAngleValue ∧
          readout.pixelNoiseVarianceValue =
              readout.detectorSensitivitySquaredValue /
                readout.pixelObservationTimeValue ∧
            readout.weightPerSolidAngleValue =
              1 / (readout.pixelNoiseVarianceValue *
                readout.pixelSolidAngleValue)

end DetectorWeightReadout

/-- Equation (4) evaluated for two beam widths at genuinely fixed weight. -/
structure BeamComparisonReadout where
  multipoleIndexValue : Nat
  angularPowerValue : Real
  sharedDetectorWeightValue : Real
  narrowerBeamWidthValue : Real
  widerBeamWidthValue : Real
  narrowerVarianceValue : Real
  widerVarianceValue : Real

namespace BeamComparisonReadout

noncomputable def varianceAt
    (readout : BeamComparisonReadout) (beamWidth : Real) : Real :=
  (2 / (2 * (readout.multipoleIndexValue : Real) + 1)) *
    (readout.angularPowerValue +
      readout.sharedDetectorWeightValue⁻¹ *
        Real.exp
          ((readout.multipoleIndexValue : Real) ^ 2 * beamWidth ^ 2)) ^ 2

def RetainsPrintedFixedWeightBeamComparison
    (readout : BeamComparisonReadout) : Prop :=
  2 ≤ readout.multipoleIndexValue ∧
    0 < readout.angularPowerValue ∧
      0 < readout.sharedDetectorWeightValue ∧
        0 ≤ readout.narrowerBeamWidthValue ∧
          readout.narrowerBeamWidthValue < readout.widerBeamWidthValue ∧
            readout.narrowerVarianceValue =
                readout.varianceAt readout.narrowerBeamWidthValue ∧
              readout.widerVarianceValue =
                readout.varianceAt readout.widerBeamWidthValue

end BeamComparisonReadout

/-- Equations (6), (25), (31), and (32): the actual chi-square likelihood. -/
structure ChiSquareLikelihoodReadout where
  multipoleIndexValue : Nat
  degreeOfFreedomValue : Nat
  angularPowerValue : Real
  estimatedAngularPowerValue : Real
  weightPerSolidAngleValue : Real
  beamWidthValue : Real
  chiSquareVariableValue : Real
  likelihoodNormalizationValue : Real
  likelihoodDensityValue : Real

namespace ChiSquareLikelihoodReadout

noncomputable def beamDeconvolvedNoiseValue
    (readout : ChiSquareLikelihoodReadout) : Real :=
  readout.weightPerSolidAngleValue⁻¹ *
    Real.exp
      ((readout.multipoleIndexValue : Real) ^ 2 *
        readout.beamWidthValue ^ 2)

/-- Appendix (31)-(32) for any physical multipole. Noise subtraction moves
the lower endpoint to minus the beam-deconvolved noise, not to zero. The
normalization includes the change-of-variable Jacobian. -/
def RetainsPrintedEstimatorLikelihood
    (readout : ChiSquareLikelihoodReadout) : Prop :=
  2 ≤ readout.multipoleIndexValue ∧
    readout.degreeOfFreedomValue = 2 * readout.multipoleIndexValue + 1 ∧
    0 < readout.angularPowerValue ∧ 0 < readout.weightPerSolidAngleValue ∧
    -readout.beamDeconvolvedNoiseValue ≤ readout.estimatedAngularPowerValue ∧
    readout.likelihoodNormalizationValue =
      (readout.degreeOfFreedomValue : Real) /
        ((readout.angularPowerValue + readout.beamDeconvolvedNoiseValue) *
          (2 : Real) ^ ((readout.degreeOfFreedomValue : Real) / 2) *
            Real.Gamma ((readout.degreeOfFreedomValue : Real) / 2)) ∧
    readout.chiSquareVariableValue =
      (readout.degreeOfFreedomValue : Real) *
        (readout.estimatedAngularPowerValue + readout.beamDeconvolvedNoiseValue) /
          (readout.angularPowerValue + readout.beamDeconvolvedNoiseValue) ∧
    readout.likelihoodDensityValue =
      if 0 < readout.chiSquareVariableValue then
        readout.likelihoodNormalizationValue *
          readout.chiSquareVariableValue ^ ((readout.degreeOfFreedomValue : Real) / 2 - 1) *
            Real.exp (-readout.chiSquareVariableValue / 2)
      else 0

/-- A restricted nonnegative quadrupole diagnostic, not the general
estimator law used by the primary route. -/
def RetainsPrintedQuadrupoleLikelihood
    (readout : ChiSquareLikelihoodReadout) : Prop :=
  readout.multipoleIndexValue = 2 ∧
    readout.degreeOfFreedomValue =
        2 * readout.multipoleIndexValue + 1 ∧
      0 < readout.angularPowerValue ∧
        0 < readout.weightPerSolidAngleValue ∧
          0 ≤ readout.estimatedAngularPowerValue ∧
            0 < readout.likelihoodNormalizationValue ∧
              readout.chiSquareVariableValue =
                  (readout.degreeOfFreedomValue : Real) *
                    (readout.estimatedAngularPowerValue +
                      readout.beamDeconvolvedNoiseValue) /
                    (readout.angularPowerValue +
                      readout.beamDeconvolvedNoiseValue) ∧
                readout.likelihoodDensityValue =
                  readout.likelihoodNormalizationValue *
                    Real.sqrt (readout.chiSquareVariableValue ^ 3) *
                      Real.exp (-readout.chiSquareVariableValue / 2)

theorem printed_quadrupole_likelihood_has_five_degrees_of_freedom
    (readout : ChiSquareLikelihoodReadout)
    (source : readout.RetainsPrintedQuadrupoleLikelihood) :
    readout.degreeOfFreedomValue = 5 := by
  simpa [source.1] using source.2.1

end ChiSquareLikelihoodReadout

/-- Foreground cleaning increases variance and can create pixel correlations. -/
structure ForegroundCorrelationReadout where
  cleanPixelNoiseVarianceValue : Real
  foregroundDegradedVarianceValue : Real
  actualCrossPixelCovarianceValue : Real
  simplifiedCrossPixelCovarianceValue : Real

namespace ForegroundCorrelationReadout

def RetainsPrintedForegroundScope
    (readout : ForegroundCorrelationReadout) : Prop :=
  0 < readout.cleanPixelNoiseVarianceValue ∧
    readout.cleanPixelNoiseVarianceValue <
      readout.foregroundDegradedVarianceValue ∧
      readout.actualCrossPixelCovarianceValue ≠ 0 ∧
        readout.simplifiedCrossPixelCovarianceValue = 0

def ForegroundPixelsAreUncorrelated
    (readout : ForegroundCorrelationReadout) : Prop :=
  readout.actualCrossPixelCovarianceValue = 0

end ForegroundCorrelationReadout

/-- Manuscript p. 21: both correction factors are squared quadrupole ratios. -/
structure QuadrupoleCorrectionReadout where
  scalarQuadrupoleWithoutLambdaValue : Real
  scalarQuadrupoleWithLambdaValue : Real
  tensorQuadrupoleWithoutLambdaValue : Real
  tensorQuadrupoleWithLambdaValue : Real
  scalarCorrectionFactorValue : Real
  tensorCorrectionFactorValue : Real
  tensorTiltValue : Real
  tensorRatioValue : Real

namespace QuadrupoleCorrectionReadout

def RetainsPrintedScalarTensorCorrections
    (readout : QuadrupoleCorrectionReadout) : Prop :=
  0 < readout.scalarQuadrupoleWithoutLambdaValue ∧
    0 < readout.tensorQuadrupoleWithoutLambdaValue ∧
      readout.scalarCorrectionFactorValue =
          (readout.scalarQuadrupoleWithLambdaValue /
            readout.scalarQuadrupoleWithoutLambdaValue) ^ 2 ∧
        readout.tensorCorrectionFactorValue =
            (readout.tensorQuadrupoleWithLambdaValue /
              readout.tensorQuadrupoleWithoutLambdaValue) ^ 2 ∧
          readout.tensorRatioValue =
            -7 * (readout.tensorCorrectionFactorValue /
              readout.scalarCorrectionFactorValue) * readout.tensorTiltValue

def UncorrectedConsistencyRelation
    (readout : QuadrupoleCorrectionReadout) : Prop :=
  readout.tensorRatioValue = -7 * readout.tensorTiltValue

end QuadrupoleCorrectionReadout

/-- Equations (17)-(18): baryon uncertainty induces different parameter shifts. -/
structure BaryonNuisanceResponseReadout where
  fractionalBaryonDensityUncertaintyValue : Real
  scalarTiltShiftValue : Real
  tensorRatioShiftValue : Real
  conditionalScalarTiltUncertaintyValue : Real
  conditionalTensorRatioUncertaintyValue : Real

namespace BaryonNuisanceResponseReadout

def RetainsPrintedBaryonResponseEquations
    (readout : BaryonNuisanceResponseReadout) : Prop :=
  0 < readout.fractionalBaryonDensityUncertaintyValue ∧
    readout.scalarTiltShiftValue =
        (1 / 4 : Real) *
          readout.fractionalBaryonDensityUncertaintyValue ∧
      readout.tensorRatioShiftValue =
          (13 / 10 : Real) *
            readout.fractionalBaryonDensityUncertaintyValue ∧
        0 < readout.conditionalScalarTiltUncertaintyValue ∧
          0 < readout.conditionalTensorRatioUncertaintyValue

def BothNuisanceShiftsAreSubdominant
    (readout : BaryonNuisanceResponseReadout) : Prop :=
  readout.scalarTiltShiftValue ≤
      readout.conditionalScalarTiltUncertaintyValue ∧
    readout.tensorRatioShiftValue ≤
      readout.conditionalTensorRatioUncertaintyValue

end BaryonNuisanceResponseReadout

/--
Paper-local physical data and relations. Proposition fields describe
physical or inferential relations; they do not contain proofs of the paper's
desired conclusions.
-/
structure CMBInferenceFramework (T : CMBTypes) where
  selectedModel : T.Model
  observedSky : T.Sky
  selectedMultipole : T.Multipole
  scalarSpectrum : T.Spectrum
  tensorSpectrum : T.Spectrum
  scalarAmplitude : T.Parameter
  tensorRatio : T.Parameter
  scalarTilt : T.Parameter
  tensorTilt : T.Parameter
  pivotAmplitude : T.Parameter
  cosmologicalConstant : T.CosmologicalParameter
  estimatorVarianceFormulaReadout :
    EstimatorVarianceFormulaReadout T.Experiment T.Multipole T.Beam
  skyMeasurableSpace : MeasurableSpace T.Sky
  detectorMeasurableSpace : MeasurableSpace T.DetectorNoise
  harmonicSkyMap : @HarmonicSkyMap T.Sky T.DetectorNoise
    (2 * estimatorVarianceFormulaReadout.multipoleIndexValue + 1)
    skyMeasurableSpace detectorMeasurableSpace
  estimateValue : T.Estimate → Real
  harmonicSamplingReadout : HarmonicSamplingReadout
  narrowerDetectorWeightReadout : DetectorWeightReadout
  widerDetectorWeightReadout : DetectorWeightReadout
  beamComparisonReadout : BeamComparisonReadout
  chiSquareLikelihoodReadout : ChiSquareLikelihoodReadout
  foregroundCorrelationReadout : ForegroundCorrelationReadout
  quadrupoleCorrectionReadout : QuadrupoleCorrectionReadout
  baryonNuisanceResponseReadout : BaryonNuisanceResponseReadout

  angularPowerValueRepresentsAt :
    Real -> T.Model -> T.Multipole -> Prop
  weightPerSolidAngleValueRepresentsAt : Real -> T.Experiment -> Prop
  beamWidthValueRepresentsAt : Real -> T.Beam -> Prop
  estimatorVarianceValueRepresentsAt :
    Real -> T.Experiment -> T.Multipole -> Prop
  relativeUncertaintyValueRepresentsAt :
    Real -> T.Experiment -> T.Multipole -> Prop
  noiseFreeVarianceValueRepresentsAt :
    Real -> T.Experiment -> T.Multipole -> Prop

  possibleSky : T.Sky → T.Model → Prop
  multipoleAccessibleOn : T.Multipole → T.Sky → Prop
  estimateOn : T.Sky → T.Multipole → T.Estimate
  ensemblePrediction : T.Model → T.Multipole → T.Estimate
  isObservedSky : T.Sky → Prop
  noiseFreeAt : T.Sky → T.Multipole → Prop
  gaussianPerturbationsIn : T.Model → Prop

  inflationaryModel : T.Model → Prop
  scalarSpectrumSelectedFor : T.Spectrum → T.Model → Prop
  tensorSpectrumSelectedFor : T.Spectrum → T.Model → Prop
  approximatelyPowerLaw : T.Spectrum → Prop
  nearlyScaleInvariant : T.Spectrum → Prop
  observableParameterFor : T.Parameter → T.Model → Prop
  ensembleQuadrupoleParameter : T.Parameter → Prop
  actualSkyQuadrupoleParameter : T.Parameter → Prop
  cosmologicalParametersFixedInForecast : T.Model → Prop

  fullSkyExperiment : T.Experiment → Prop
  gaussianBeamOf : T.Experiment → T.Beam
  gaussianBeam : T.Beam → Prop
  noiseModelOf : T.Experiment → T.NoiseModel
  uncorrelatedUniformPixelNoise : T.NoiseModel → Prop
  fixedDetectorWeight : T.Experiment → T.Experiment → Prop
  beamNarrowerThan : T.Beam → T.Beam → Prop
  highMultipole : T.Multipole → Prop
  residualSamplingVarianceCalledCosmicVarianceIn :
    T.Experiment → T.Multipole → Prop
  precisionNoWorseAt :
    T.Experiment → T.Experiment → T.Multipole → Prop
  precisionStrictlyBetterAt :
    T.Experiment → T.Experiment → T.Multipole → Prop
  largerBeamSynthesizableFrom :
    T.Experiment → T.Experiment → Prop

  foregroundModelFor : T.ForegroundModel → T.Experiment → Prop
  multifrequencySeparationApplied :
    T.ForegroundModel → T.Experiment → Prop
  effectiveNoiseDegradedByForegrounds :
    T.ForegroundModel → T.Experiment → Prop
  realisticForegroundCorrelationsIncluded :
    T.ForegroundModel → Prop

  likelihoodFor : T.Likelihood → T.Experiment → T.Model → Prop
  maximumLikelihoodRecoveryPerformed :
    T.Likelihood → T.Experiment → Prop
  forecastUncertainty :
    T.Experiment → T.Parameter → ℝ → Prop
  pivotAmplitudeUncorrelatedWithTilt :
    T.Experiment → T.Parameter → T.Parameter → Prop
  forecastConditionalOnFixedCosmology :
    T.Experiment → T.Model → Prop

  parameterValue : T.Model → T.Parameter → ℝ
  relationAssessedAt :
    T.Experiment → T.Parameter → T.Parameter → Prop
  tensorLeverArmLimitedIn : T.Experiment → Prop
  distinguishesFromZeroTilt :
    T.Experiment → T.Model → Prop
  significantDeviationNeededToFalsify :
    T.Experiment → T.Model → Prop

  cosmologicalConstantNonzeroIn : T.Model → Prop
  lateIntegratedSachsWolfeAffectsScalarLowMultipoles :
    T.Model → Prop
  tensorLowMultipolesWeaklyAffectedByCosmologicalConstant :
    T.Model → Prop
  scalarCorrectionFactor : T.Model → ℝ
  tensorCorrectionFactor : T.Model → ℝ
  correctionFactorsNumericallyComputed : T.Model → Prop

  nuisanceParameterUncertain :
    T.CosmologicalParameter → T.Model → Prop
  nuisanceParameterShiftsForecast :
    T.CosmologicalParameter → T.Experiment → T.Parameter → Prop
  nuisanceUncertaintyDominatesStatisticalForecast :
    T.CosmologicalParameter → T.Experiment → T.Parameter → Prop
  higherMultipolesMayLiftDegeneracy :
    T.Experiment → T.CosmologicalParameter → Prop

namespace CMBInferenceFramework

variable {T : CMBTypes}

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.CosmologicalInference

def harmonicModeCount (framework : CMBInferenceFramework T) : Nat :=
  2 * framework.estimatorVarianceFormulaReadout.multipoleIndexValue + 1

def beamExponent (framework : CMBInferenceFramework T) : Real :=
  (framework.estimatorVarianceFormulaReadout.multipoleIndexValue : Real) ^ 2 *
    framework.estimatorVarianceFormulaReadout.beamWidthValue ^ 2

noncomputable def measuredModePower (framework : CMBInferenceFramework T) : Real :=
  framework.estimatorVarianceFormulaReadout.angularPowerValue * Real.exp (-framework.beamExponent) +
    framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹

noncomputable def noiseFreeHarmonics (framework : CMBInferenceFramework T) :
    @QuadraticFieldSampling.Readout T.Sky (Fin framework.harmonicModeCount)
      framework.skyMeasurableSpace ⊤ :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  framework.harmonicSkyMap.noiseFreeReadout

noncomputable def measuredHarmonics (framework : CMBInferenceFramework T) :
    @QuadraticFieldSampling.Readout (T.Sky × T.DetectorNoise) (Fin framework.harmonicModeCount)
      (@Prod.instMeasurableSpace T.Sky T.DetectorNoise
        framework.skyMeasurableSpace framework.detectorMeasurableSpace) ⊤ :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  framework.harmonicSkyMap.measuredReadout framework.beamExponent
    framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹

/-- The zero-noise sky is a marginal, not a noisy detector realization. The
variance readouts refer to the corresponding actual quadratic statistics. -/
def HarmonicObservationAt (framework : CMBInferenceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  (∀ sky, framework.estimateValue (framework.estimateOn sky framework.selectedMultipole) =
    framework.noiseFreeHarmonics.estimator sky) ∧
    framework.estimateValue
      (framework.ensemblePrediction framework.selectedModel framework.selectedMultipole) =
        framework.estimatorVarianceFormulaReadout.angularPowerValue ∧
    (∀ᵐ sky ∂framework.noiseFreeHarmonics.ensembleMeasure,
      framework.possibleSky sky framework.selectedModel ∧
        framework.multipoleAccessibleOn framework.selectedMultipole sky) ∧
    framework.estimatorVarianceFormulaReadout.estimatorVarianceValue =
      variance framework.measuredHarmonics.estimator framework.measuredHarmonics.ensembleMeasure ∧
    framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue =
      variance framework.noiseFreeHarmonics.estimator framework.noiseFreeHarmonics.ensembleMeasure

/-- Imported harmonic projection and Gaussian moment calculations, including
the real-sky identification of `2*l+1` real, not independent complex, modes.
Neither estimator variance nor sampling variation occurs among the inputs. -/
def HarmonicMomentCalculationAt (framework : CMBInferenceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  framework.noiseFreeHarmonics.Regular ∧ framework.measuredHarmonics.Regular ∧
    framework.noiseFreeHarmonics.Centered ∧ framework.measuredHarmonics.Centered ∧
    framework.noiseFreeHarmonics.WickFourthMoments ∧ framework.measuredHarmonics.WickFourthMoments ∧
    (∀ first second, framework.noiseFreeHarmonics.correlation first second =
      if first = second then framework.estimatorVarianceFormulaReadout.angularPowerValue else 0) ∧
    (∀ first second, framework.measuredHarmonics.correlation first second =
      if first = second then framework.measuredModePower else 0)

/-- Joint Gaussian mode law is stronger than a fourth-moment identity and
is required separately for the full estimator distribution. -/
def GaussianMapModeLawAt (framework : CMBInferenceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  (∀ mode, Measurable (framework.measuredHarmonics.amplitude mode)) ∧
    HarmonicSkyMap.GaussianModeLawAt framework.measuredHarmonics framework.measuredModePower

def estimateUnbiasedIn (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (multipole : T.Multipole) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  experiment = framework.estimatorVarianceFormulaReadout.experiment ∧
    multipole = framework.selectedMultipole ∧
    (∫ sample, framework.measuredHarmonics.estimator sample
      ∂framework.measuredHarmonics.ensembleMeasure) =
      framework.estimatorVarianceFormulaReadout.angularPowerValue ∧
    (∫ sky, framework.noiseFreeHarmonics.estimator sky
      ∂framework.noiseFreeHarmonics.ensembleMeasure) =
      framework.estimateValue
        (framework.ensemblePrediction framework.selectedModel framework.selectedMultipole)

def estimatorHasChiSquareDistributionIn (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (multipole : T.Multipole) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  experiment = framework.estimatorVarianceFormulaReadout.experiment ∧
    multipole = framework.selectedMultipole ∧
    framework.measuredHarmonics.ensembleMeasure.map framework.measuredHarmonics.estimator =
      HarmonicSkyMap.affineGaussianSquareLaw framework.harmonicModeCount
        (Real.exp framework.beamExponent)
        framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹
        framework.measuredModePower

def estimatorVarianceComputedIn (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (multipole : T.Multipole) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  experiment = framework.estimatorVarianceFormulaReadout.experiment ∧
    multipole = framework.selectedMultipole ∧
    framework.estimatorVarianceFormulaReadout.estimatorVarianceValue =
      variance framework.measuredHarmonics.estimator framework.measuredHarmonics.ensembleMeasure ∧
    framework.estimatorVarianceFormulaReadout.EquationFourEstimatorVarianceAt ∧
    framework.estimatorVarianceFormulaReadout.EquationFourNoiseFreeLimitAt

def positiveResidualSamplingVarianceIn (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (multipole : T.Multipole) : Prop :=
  letI := framework.skyMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  experiment = framework.estimatorVarianceFormulaReadout.experiment ∧
    multipole = framework.selectedMultipole ∧
    0 < variance framework.noiseFreeHarmonics.estimator framework.noiseFreeHarmonics.ensembleMeasure

/--
The selected formula readout must belong to the same experiment, multipole,
Gaussian beam, model power spectrum, and physical variance readouts used by
the paper-local estimator route.
-/
def EstimatorVarianceFormulaReadoutRepresentsSelectionAt
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.estimatorVarianceFormulaReadout.experiment = experiment /\
    framework.estimatorVarianceFormulaReadout.multipole =
        framework.selectedMultipole /\
      framework.estimatorVarianceFormulaReadout.beam =
          framework.gaussianBeamOf experiment /\
        framework.angularPowerValueRepresentsAt
            framework.estimatorVarianceFormulaReadout.angularPowerValue
            framework.selectedModel framework.selectedMultipole /\
          framework.weightPerSolidAngleValueRepresentsAt
              framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue
              experiment /\
            framework.beamWidthValueRepresentsAt
                framework.estimatorVarianceFormulaReadout.beamWidthValue
                (framework.gaussianBeamOf experiment) /\
              framework.estimatorVarianceValueRepresentsAt
                  framework.estimatorVarianceFormulaReadout.estimatorVarianceValue
                  experiment framework.selectedMultipole /\
                framework.relativeUncertaintyValueRepresentsAt
                    framework.estimatorVarianceFormulaReadout.relativeUncertaintyValue
                    experiment framework.selectedMultipole /\
                  framework.noiseFreeVarianceValueRepresentsAt
                      framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue
                      experiment framework.selectedMultipole

/--
The source formula package ties the printed equations to the selected
physical experiment before a named estimator calculation may consume them.
-/
def SelectedEstimatorVarianceFormulaPackageAt
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.EstimatorVarianceFormulaReadoutRepresentsSelectionAt experiment /\
    framework.estimatorVarianceFormulaReadout.SourceFormulaAt

/-- The appendix's harmonic modes belong to the same selected power spectrum. -/
def SelectedHarmonicSamplingFormulaAt
    (framework : CMBInferenceFramework T) : Prop :=
  (framework.harmonicSamplingReadout
    |>.RetainsPrintedFullSkyHarmonicSampling) ∧
    framework.harmonicSamplingReadout.multipoleIndexValue =
        framework.estimatorVarianceFormulaReadout.multipoleIndexValue ∧
      framework.harmonicSamplingReadout.angularPowerValue =
        framework.estimatorVarianceFormulaReadout.angularPowerValue

/-- The likelihood variable uses the selected multipole, beam, and weight. -/
def SelectedChiSquareLikelihoodFormulaAt
    (framework : CMBInferenceFramework T) : Prop :=
  (framework.chiSquareLikelihoodReadout
    |>.RetainsPrintedEstimatorLikelihood) ∧
    framework.chiSquareLikelihoodReadout.multipoleIndexValue =
        framework.estimatorVarianceFormulaReadout.multipoleIndexValue ∧
      framework.chiSquareLikelihoodReadout.angularPowerValue =
          framework.estimatorVarianceFormulaReadout.angularPowerValue ∧
        framework.chiSquareLikelihoodReadout.weightPerSolidAngleValue =
            framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue ∧
          framework.chiSquareLikelihoodReadout.beamWidthValue =
            framework.estimatorVarianceFormulaReadout.beamWidthValue

/-- Both beam experiments obey the printed detector-weight equations. -/
def SelectedFixedDetectorWeightComparison
    (framework : CMBInferenceFramework T) : Prop :=
  (framework.narrowerDetectorWeightReadout
    |>.RetainsPrintedDetectorWeightEquations) ∧
    (framework.widerDetectorWeightReadout
      |>.RetainsPrintedDetectorWeightEquations) ∧
      framework.narrowerDetectorWeightReadout.weightPerSolidAngleValue =
          framework.widerDetectorWeightReadout.weightPerSolidAngleValue ∧
        framework.beamComparisonReadout.sharedDetectorWeightValue =
          framework.narrowerDetectorWeightReadout.weightPerSolidAngleValue

/-- Equation (16) uses the same selected correction factors and observables. -/
def SelectedQuadrupoleCorrectionFormulaAt
    (framework : CMBInferenceFramework T) : Prop :=
  (framework.quadrupoleCorrectionReadout
    |>.RetainsPrintedScalarTensorCorrections) ∧
    framework.quadrupoleCorrectionReadout.scalarCorrectionFactorValue =
        framework.scalarCorrectionFactor framework.selectedModel ∧
      framework.quadrupoleCorrectionReadout.tensorCorrectionFactorValue =
          framework.tensorCorrectionFactor framework.selectedModel ∧
        framework.quadrupoleCorrectionReadout.tensorRatioValue =
            framework.parameterValue framework.selectedModel
              framework.tensorRatio ∧
          framework.quadrupoleCorrectionReadout.tensorTiltValue =
            framework.parameterValue framework.selectedModel
              framework.tensorTilt

theorem selected_estimator_formula_package_exposes_positive_noise_free_variance
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (package : framework.SelectedEstimatorVarianceFormulaPackageAt experiment) :
    0 < framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue :=
  EstimatorVarianceFormulaReadout.equation_four_noise_free_limit_is_positive
    framework.estimatorVarianceFormulaReadout package.2.1 package.2.2.2.2

def selectedEnsembleSamplingContext
    (framework : CMBInferenceFramework T) :
    EnsembleSamplingContext T.Model T.Sky T.Multipole T.Estimate where
  possibleUnder := framework.possibleSky
  observableIn := framework.multipoleAccessibleOn
  estimateFrom := framework.estimateOn
  ensembleTarget := framework.ensemblePrediction

/--
Knox's multipole-access relation is a sky-scoped availability claim, not an
observer/procedure claim. A sky is included only when it is a possible
realization of the selected model regime.
-/
def skyMultipoleAvailabilityContext
    (framework : CMBInferenceFramework T) :
    ObservableAvailabilityContext T.Sky T.Multipole T.Model where
  availableOn := fun multipole sky model =>
    framework.possibleSky sky model ∧
      framework.multipoleAccessibleOn multipole sky

def selectedMultipoleSector
    (framework : CMBInferenceFramework T) : T.Multipole → Prop :=
  fun multipole => multipole = framework.selectedMultipole

def selectedSamplingVarianceContext
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) :
    PowerSpectrumSamplingVarianceContext
      T.Model T.Sky T.Multipole T.Estimate T.Experiment where
  selectedEnsembleModel := framework.selectedModel
  selectedRealization := framework.observedSky
  selectedObservable := framework.selectedMultipole
  selectedExperiment := experiment
  possibleRealization := fun sky model =>
    model = framework.selectedModel ∧ framework.possibleSky sky model
  observableAccessibleOn := fun multipole sky =>
    multipole = framework.selectedMultipole ∧
      framework.multipoleAccessibleOn multipole sky
  estimateFrom := framework.estimateOn
  ensembleTarget := framework.ensemblePrediction
  observedRealization := fun sky =>
    sky = framework.observedSky ∧ framework.isObservedSky sky
  instrumentalNoiseExcludedAt := fun sky multipole =>
    sky = framework.observedSky ∧
      multipole = framework.selectedMultipole ∧
        framework.noiseFreeAt sky multipole
  estimatorUnbiasedIn := fun selectedExperiment multipole =>
    selectedExperiment = experiment ∧
      multipole = framework.selectedMultipole ∧
        framework.estimateUnbiasedIn selectedExperiment multipole
  estimatorLawCalculatedIn := fun selectedExperiment multipole =>
    selectedExperiment = experiment ∧
      multipole = framework.selectedMultipole ∧
        framework.estimatorHasChiSquareDistributionIn
          selectedExperiment multipole
  estimatorVarianceCalculatedIn := fun selectedExperiment multipole =>
    selectedExperiment = experiment ∧
      multipole = framework.selectedMultipole ∧
        framework.estimatorVarianceComputedIn selectedExperiment multipole
  positiveSamplingVarianceIn := fun selectedExperiment multipole =>
    selectedExperiment = experiment ∧
      multipole = framework.selectedMultipole ∧
        framework.positiveResidualSamplingVarianceIn
          selectedExperiment multipole

def samplingVarianceModel
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) :
    PowerSpectrumSamplingVarianceCalculationModel
      T.Model T.Sky T.Multipole T.Estimate T.Experiment :=
  (framework.selectedSamplingVarianceContext experiment).selectedCalculation

theorem sampling_variance_model_retains_exact_paper_semantics
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        (framework.samplingVarianceModel experiment) :=
  rfl

/-- The noise-free full-sky estimator's first and raw second moments, attached
to an actual normalized sky measure. The `C_l^2 + variance` second moment is
the precise mathematical output needed from the Gaussian mode calculation. -/
def ActualNoiseFreeHarmonicMomentsAt [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real) : Prop :=
  (framework.samplingVarianceModel experiment).ActualEstimatorMomentsAt measure valueOf
      framework.estimatorVarianceFormulaReadout.angularPowerValue
      (framework.estimatorVarianceFormulaReadout.angularPowerValue ^ 2 +
        framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue) ∧
    (framework.samplingVarianceModel experiment).EstimatorMeasureSupportedAt measure ∧
      valueOf (framework.ensemblePrediction framework.selectedModel framework.selectedMultipole) =
        framework.estimatorVarianceFormulaReadout.angularPowerValue

theorem actual_noise_free_harmonic_moments_determine_variance
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (actual : framework.ActualNoiseFreeHarmonicMomentsAt experiment measure valueOf) :
    ProbabilityTheory.variance
        ((framework.samplingVarianceModel experiment).realEstimator valueOf) measure =
      framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue := by
  rw [(framework.samplingVarianceModel experiment).actual_moments_determine_sampling_variance
    measure valueOf _ _ actual.1]
  ring

theorem actual_noise_free_harmonic_moments_are_unbiased
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (actual : framework.ActualNoiseFreeHarmonicMomentsAt experiment measure valueOf) :
    (∫ sky, (framework.samplingVarianceModel experiment).realEstimator valueOf sky ∂measure) =
      valueOf (framework.ensemblePrediction framework.selectedModel framework.selectedMultipole) :=
  actual.1.2.2.1.symm.trans actual.2.2.symm

theorem actual_noise_free_variance_realizes_sampling_variation
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (formulas : framework.SelectedEstimatorVarianceFormulaPackageAt experiment)
    (actual : framework.ActualNoiseFreeHarmonicMomentsAt experiment measure valueOf) :
    framework.selectedEnsembleSamplingContext.SamplingVariationAt
      framework.selectedModel framework.selectedMultipole := by
  have positive : 0 < ProbabilityTheory.variance
      ((framework.samplingVarianceModel experiment).realEstimator valueOf) measure := by
    rw [framework.actual_noise_free_harmonic_moments_determine_variance
      experiment measure valueOf actual]
    exact framework.selected_estimator_formula_package_exposes_positive_noise_free_variance
      experiment formulas
  obtain ⟨first, second, firstPossible, secondPossible, firstAccessible,
    secondAccessible, different⟩ :=
    (framework.samplingVarianceModel experiment)
      |>.actual_positive_variance_gives_distinct_possible_estimates
        measure valueOf actual.1.1 actual.2.1 positive
  exact ⟨first, second, firstPossible.2, secondPossible.2,
    firstAccessible.2, secondAccessible.2, different⟩

theorem actual_noise_free_variance_excludes_exact_ensemble_recovery
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (formulas : framework.SelectedEstimatorVarianceFormulaPackageAt experiment)
    (actual : framework.ActualNoiseFreeHarmonicMomentsAt experiment measure valueOf) :
    ¬framework.selectedEnsembleSamplingContext.RecoversEnsembleTargetFromEveryRealization
      framework.selectedModel framework.selectedMultipole :=
  sampling_variation_excludes_exact_recovery_from_every_realization
    framework.selectedEnsembleSamplingContext framework.selectedModel framework.selectedMultipole
    (framework.actual_noise_free_variance_realizes_sampling_variation
      experiment measure valueOf formulas actual)

def toPowerSpectrumSamplingVarianceInterpretation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) :
    PowerSpectrumSamplingVarianceInterpretation
      T.Model T.Sky T.Model T.Sky T.Multipole T.Estimate T.Experiment where
  theoryUsesSamplingVarianceModel := fun theory calculation =>
    theory = framework.selectedModel ∧
      calculation = framework.samplingVarianceModel experiment ∧
        framework.fullSkyExperiment experiment ∧
          framework.gaussianPerturbationsIn theory
  samplingVarianceModelRepresentsWorld := fun calculation sky =>
    sky = framework.observedSky ∧
      calculation = framework.samplingVarianceModel experiment ∧
        framework.isObservedSky sky ∧
          framework.possibleSky sky framework.selectedModel ∧
            framework.multipoleAccessibleOn
              framework.selectedMultipole sky ∧
              framework.noiseFreeAt sky framework.selectedMultipole
  theoryClaim := fun _ calculation claim =>
    (framework.selectedSamplingVarianceContext experiment)
      |>.PowerSpectrumSamplingVarianceClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    (framework.selectedSamplingVarianceContext experiment)
      |>.PowerSpectrumSamplingVarianceClaimHoldsAt calculation claim

def InflationaryObservableSetup
    (framework : CMBInferenceFramework T) : Prop :=
  framework.inflationaryModel framework.selectedModel ∧
    framework.scalarSpectrumSelectedFor
        framework.scalarSpectrum framework.selectedModel ∧
      framework.tensorSpectrumSelectedFor
          framework.tensorSpectrum framework.selectedModel ∧
        framework.cosmologicalParametersFixedInForecast
          framework.selectedModel

def InflationarySpectrumCalculation
    (framework : CMBInferenceFramework T) : Prop :=
  framework.InflationaryObservableSetup →
    framework.approximatelyPowerLaw framework.scalarSpectrum ∧
      framework.approximatelyPowerLaw framework.tensorSpectrum ∧
        framework.nearlyScaleInvariant framework.scalarSpectrum ∧
          framework.nearlyScaleInvariant framework.tensorSpectrum ∧
            framework.observableParameterFor
                framework.scalarAmplitude framework.selectedModel ∧
              framework.observableParameterFor
                  framework.tensorRatio framework.selectedModel ∧
                framework.observableParameterFor
                    framework.scalarTilt framework.selectedModel ∧
                  framework.observableParameterFor
                    framework.tensorTilt framework.selectedModel ∧
                    framework.ensembleQuadrupoleParameter
                      framework.scalarAmplitude ∧
                      framework.ensembleQuadrupoleParameter
                        framework.tensorRatio ∧
                        ¬framework.actualSkyQuadrupoleParameter
                          framework.scalarAmplitude

def PowerLawObservableDescription
    (framework : CMBInferenceFramework T) : Prop :=
  framework.approximatelyPowerLaw framework.scalarSpectrum ∧
    framework.approximatelyPowerLaw framework.tensorSpectrum ∧
      framework.observableParameterFor
          framework.scalarAmplitude framework.selectedModel ∧
        framework.observableParameterFor
            framework.tensorRatio framework.selectedModel ∧
          framework.observableParameterFor
              framework.scalarTilt framework.selectedModel ∧
            framework.observableParameterFor
              framework.tensorTilt framework.selectedModel

theorem spectrum_calculation_yields_power_law_observables
    (framework : CMBInferenceFramework T)
    (setup : framework.InflationaryObservableSetup)
    (calculation : framework.InflationarySpectrumCalculation) :
    framework.PowerLawObservableDescription ∧
      framework.ensembleQuadrupoleParameter framework.scalarAmplitude ∧
        framework.ensembleQuadrupoleParameter framework.tensorRatio ∧
          ¬framework.actualSkyQuadrupoleParameter
            framework.scalarAmplitude := by
  have result := calculation setup
  exact
    ⟨⟨result.1, result.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.1⟩,
      result.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.2⟩

def SingleSkyEstimatorSetup
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.fullSkyExperiment experiment ∧
    framework.isObservedSky framework.observedSky ∧
      framework.possibleSky
          framework.observedSky framework.selectedModel ∧
        framework.multipoleAccessibleOn
          framework.selectedMultipole framework.observedSky ∧
          framework.noiseFreeAt
              framework.observedSky framework.selectedMultipole ∧
            framework.gaussianPerturbationsIn framework.selectedModel ∧
              framework.SelectedHarmonicSamplingFormulaAt

theorem single_sky_setup_retains_printed_harmonic_covariance_and_mode_count
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment) :
    (framework.harmonicSamplingReadout
      |>.RetainsPrintedFullSkyHarmonicSampling) ∧
      framework.harmonicSamplingReadout.independentModeCountValue =
        2 * framework.estimatorVarianceFormulaReadout.multipoleIndexValue + 1 ∧
        framework.harmonicSamplingReadout.angularPowerValue =
          framework.estimatorVarianceFormulaReadout.angularPowerValue := by
  have selected := setup.2.2.2.2.2.2
  exact
    ⟨selected.1,
      by simpa only [selected.2.1] using selected.1.2.1,
      selected.2.2⟩

theorem observed_sky_realizes_nonvacuous_available_multipole_sector
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment) :
    framework.skyMultipoleAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        framework.observedSky framework.selectedModel
          framework.selectedMultipoleSector := by
  constructor
  · exact ⟨framework.selectedMultipole, rfl⟩
  · intro multipole selected
    subst multipole
    exact ⟨setup.2.2.1, setup.2.2.2.1⟩

/-- Positive angular power activates the same correlation-based sampling
contract for the physical sky and for the separately calibrated noisy map. -/
theorem harmonic_moments_exhibit_nonvacuous_sky_and_map_sampling
    (framework : CMBInferenceFramework T)
    (domain : framework.estimatorVarianceFormulaReadout.FormulaDomainAt)
    (moments : framework.HarmonicMomentCalculationAt) :
    letI := framework.skyMeasurableSpace
    letI := framework.detectorMeasurableSpace
    letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
    framework.noiseFreeHarmonics.NonvacuousQuadraticSampling ∧
      framework.measuredHarmonics.NonvacuousQuadraticSampling := by
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  obtain ⟨skyRegular, mapRegular, skyCentered, mapCentered, skyWick, mapWick,
    skyCorrelation, mapCorrelation⟩ := moments
  have positiveMapPower : 0 < framework.measuredModePower :=
    add_pos (mul_pos domain.2.1 (Real.exp_pos _)) (inv_pos.mpr domain.2.2.1)
  constructor
  · exact framework.noiseFreeHarmonics.counting_positive_diagonal_exhibits_nonvacuous_sampling
      skyRegular skyCentered skyWick (by norm_num [noiseFreeHarmonics, HarmonicSkyMap.noiseFreeReadout])
      (by norm_num [noiseFreeHarmonics, HarmonicSkyMap.noiseFreeReadout]) rfl
      framework.estimatorVarianceFormulaReadout.angularPowerValue domain.2.1 skyCorrelation
  · exact framework.measuredHarmonics.counting_positive_diagonal_exhibits_nonvacuous_sampling
      mapRegular mapCentered mapWick (Real.exp_pos _) (inv_nonneg.mpr domain.2.2.1.le) rfl
      framework.measuredModePower positiveMapPower mapCorrelation

theorem harmonic_moments_derive_unbiased_sky_and_map_estimators
    (framework : CMBInferenceFramework T)
    (moments : framework.HarmonicMomentCalculationAt) :
    letI := framework.skyMeasurableSpace
    letI := framework.detectorMeasurableSpace
    letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
    (∫ sky, framework.noiseFreeHarmonics.estimator sky
      ∂framework.noiseFreeHarmonics.ensembleMeasure) =
        framework.estimatorVarianceFormulaReadout.angularPowerValue ∧
    (∫ sample, framework.measuredHarmonics.estimator sample
      ∂framework.measuredHarmonics.ensembleMeasure) =
        framework.estimatorVarianceFormulaReadout.angularPowerValue := by
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  obtain ⟨skyRegular, mapRegular, _skyCentered, _mapCentered, _skyWick, _mapWick,
    skyCorrelation, mapCorrelation⟩ := moments
  have skyMean := framework.noiseFreeHarmonics.uniform_diagonal_correlation_determines_estimator_mean
    skyRegular framework.estimatorVarianceFormulaReadout.angularPowerValue
      (fun mode => by simpa only [if_pos rfl] using skyCorrelation mode mode)
  have mapMean := framework.measuredHarmonics.uniform_diagonal_correlation_determines_estimator_mean
    mapRegular framework.measuredModePower
      (fun mode => by simpa only [if_pos rfl] using mapCorrelation mode mode)
  have cancel : Real.exp framework.beamExponent * Real.exp (-framework.beamExponent) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · simpa only [noiseFreeHarmonics, HarmonicSkyMap.noiseFreeReadout, sub_zero, one_mul] using skyMean
  · calc
      _ = Real.exp framework.beamExponent *
          (framework.measuredModePower -
            framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹) := mapMean
      _ = framework.estimatorVarianceFormulaReadout.angularPowerValue *
          (Real.exp framework.beamExponent * Real.exp (-framework.beamExponent)) := by
        unfold measuredModePower
        ring
      _ = _ := by rw [cancel, mul_one]

/-- Appendix (28)-(30) and the Wick mode calculation give both equation
(4) and its separate noise-free limit. Neither variance is assumed. -/
theorem harmonic_moments_derive_equation_four_and_noise_free_limit
    (framework : CMBInferenceFramework T)
    (observation : framework.HarmonicObservationAt)
    (moments : framework.HarmonicMomentCalculationAt) :
    framework.estimatorVarianceFormulaReadout.EquationFourEstimatorVarianceAt ∧
      framework.estimatorVarianceFormulaReadout.EquationFourNoiseFreeLimitAt := by
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  obtain ⟨skyRegular, mapRegular, _skyCentered, _mapCentered, skyWick, mapWick,
    skyCorrelation, mapCorrelation⟩ := moments
  have skyVariance := framework.noiseFreeHarmonics.counting_wick_variance_retains_mode_count
    skyRegular skyWick rfl framework.estimatorVarianceFormulaReadout.angularPowerValue skyCorrelation
  have mapVariance := framework.measuredHarmonics.counting_wick_variance_retains_mode_count
    mapRegular mapWick rfl framework.measuredModePower mapCorrelation
  have cancel : Real.exp framework.beamExponent * Real.exp (-framework.beamExponent) = 1 := by
    rw [← Real.exp_add]
    simp
  have calibrated : Real.exp framework.beamExponent * framework.measuredModePower =
      framework.estimatorVarianceFormulaReadout.angularPowerValue +
        framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹ *
          Real.exp framework.beamExponent := by
    calc
      _ = framework.estimatorVarianceFormulaReadout.angularPowerValue *
          (Real.exp framework.beamExponent * Real.exp (-framework.beamExponent)) +
          framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹ *
            Real.exp framework.beamExponent := by unfold measuredModePower; ring
      _ = _ := by rw [cancel, mul_one]
  constructor
  · change framework.estimatorVarianceFormulaReadout.estimatorVarianceValue = _
    rw [observation.2.2.2.1]
    calc
      _ = (2 / (framework.harmonicModeCount : Real)) *
          (Real.exp framework.beamExponent * framework.measuredModePower) ^ 2 := by
        rw [mapVariance]
        simp only [Fintype.card_fin, measuredHarmonics, HarmonicSkyMap.measuredReadout]
        ring
      _ = _ := by
        rw [calibrated]
        simp only [harmonicModeCount, beamExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
  · change framework.estimatorVarianceFormulaReadout.noiseFreeVarianceValue = _
    rw [observation.2.2.2.2, skyVariance]
    change (2 * (1 : Real) ^ 2 / (Fintype.card (Fin framework.harmonicModeCount) : Real)) *
      framework.estimatorVarianceFormulaReadout.angularPowerValue ^ 2 = _
    rw [Fintype.card_fin]
    simp only [one_pow, mul_one, harmonicModeCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]

theorem gaussian_map_modes_derive_the_affine_estimator_law
    (framework : CMBInferenceFramework T)
    (law : framework.GaussianMapModeLawAt) :
    letI := framework.skyMeasurableSpace
    letI := framework.detectorMeasurableSpace
    letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
    framework.measuredHarmonics.ensembleMeasure.map framework.measuredHarmonics.estimator =
      HarmonicSkyMap.affineGaussianSquareLaw framework.harmonicModeCount
        (Real.exp framework.beamExponent)
        framework.estimatorVarianceFormulaReadout.weightPerSolidAngleValue⁻¹
        framework.measuredModePower := by
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  exact HarmonicSkyMap.gaussian_mode_law_determines_affine_estimator_distribution
    framework.measuredHarmonics rfl framework.measuredModePower law.1 law.2

def EstimatorVarianceOutputs
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.estimateUnbiasedIn
        experiment framework.selectedMultipole ∧
      framework.estimatorHasChiSquareDistributionIn
          experiment framework.selectedMultipole ∧
        framework.estimatorVarianceComputedIn
            experiment framework.selectedMultipole ∧
          framework.positiveResidualSamplingVarianceIn
              experiment framework.selectedMultipole ∧
            framework.residualSamplingVarianceCalledCosmicVarianceIn
              experiment framework.selectedMultipole ∧
              framework.selectedEnsembleSamplingContext.SamplingVariationAt
                  framework.selectedModel framework.selectedMultipole ∧
                framework.SelectedEstimatorVarianceFormulaPackageAt
                  experiment ∧
                  framework.SelectedChiSquareLikelihoodFormulaAt

/-- Original appendix inputs: harmonic field moments, the separate full
Gaussian mode law, physical readout identification, and the other source
calculations. Estimator variances and variation are derived downstream. -/
def EstimatorVarianceCalculation
    (framework : CMBInferenceFramework T) (experiment : T.Experiment) : Prop :=
  framework.SingleSkyEstimatorSetup experiment →
    framework.HarmonicObservationAt ∧ framework.HarmonicMomentCalculationAt ∧
    framework.GaussianMapModeLawAt ∧
    framework.EstimatorVarianceFormulaReadoutRepresentsSelectionAt experiment ∧
    framework.estimatorVarianceFormulaReadout.FormulaDomainAt ∧
    framework.estimatorVarianceFormulaReadout.EquationFiveRelativeUncertaintyAt ∧
    framework.SelectedChiSquareLikelihoodFormulaAt ∧
    framework.residualSamplingVarianceCalledCosmicVarianceIn experiment framework.selectedMultipole

theorem harmonic_field_calculation_derives_estimator_outputs
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    framework.EstimatorVarianceOutputs experiment := by
  letI := framework.skyMeasurableSpace
  letI := framework.detectorMeasurableSpace
  letI : MeasurableSpace (Fin framework.harmonicModeCount) := ⊤
  obtain ⟨observation, moments, gaussianLaw, selection, domain, relativeUncertainty,
    likelihood, cosmic⟩ := calculation setup
  have nonvacuous := framework.harmonic_moments_exhibit_nonvacuous_sky_and_map_sampling domain moments
  have means := framework.harmonic_moments_derive_unbiased_sky_and_map_estimators moments
  have formulas := framework.harmonic_moments_derive_equation_four_and_noise_free_limit observation moments
  have distribution := framework.gaussian_map_modes_derive_the_affine_estimator_law gaussianLaw
  have positive := framework.noiseFreeHarmonics.nonvacuous_quadratic_sampling_has_positive_variance
    nonvacuous.1
  obtain ⟨first, second, firstPossible, secondPossible, unequal⟩ :=
    framework.noiseFreeHarmonics.nonvacuous_quadratic_sampling_gives_distinct_supported_samples
      nonvacuous.1 (fun sky => framework.possibleSky sky framework.selectedModel ∧
        framework.multipoleAccessibleOn framework.selectedMultipole sky) observation.2.2.1
  have different : framework.estimateOn first framework.selectedMultipole ≠
      framework.estimateOn second framework.selectedMultipole := by
    intro sameEstimate
    apply unequal
    rw [← observation.1 first, ← observation.1 second, sameEstimate]
  exact ⟨⟨selection.1.symm, rfl, means.2, means.1.trans observation.2.1.symm⟩,
    ⟨selection.1.symm, rfl, distribution⟩,
    ⟨selection.1.symm, rfl, observation.2.2.2.1, formulas.1, formulas.2⟩,
    ⟨selection.1.symm, rfl, positive⟩, cosmic,
    ⟨first, second, firstPossible.1, secondPossible.1, firstPossible.2, secondPossible.2, different⟩,
    ⟨selection, domain, formulas.1, relativeUncertainty, formulas.2⟩, likelihood⟩

/-!
Original pp. 6-8 and equation (4): a Gaussian, full-sky estimator has a
chi-square law and retains the positive `2 / (2 l + 1)` sampling term when
instrumental pixel noise is set to zero. No shared endpoint is included.
-/
def knoxSamplingVarianceDerivationObtains
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) :
    KnoxSamplingVarianceDerivation → Prop
  | .fullSkyChiSquareNoiseFreeVariance =>
      framework.SingleSkyEstimatorSetup experiment ∧
        framework.EstimatorVarianceCalculation experiment

def NoiseFreeCosmicVarianceConclusion
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.noiseFreeAt
      framework.observedSky framework.selectedMultipole ∧
    framework.positiveResidualSamplingVarianceIn
        experiment framework.selectedMultipole ∧
      framework.residualSamplingVarianceCalledCosmicVarianceIn
          experiment framework.selectedMultipole ∧
        framework.SelectedEstimatorVarianceFormulaPackageAt experiment

theorem single_sky_setup_realizes_shared_sampling_variance_setup
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.SelectedPowerSpectrumSamplingVarianceSetupAt
        (framework.samplingVarianceModel experiment) := by
  exact
    ⟨framework.sampling_variance_model_retains_exact_paper_semantics experiment,
      ⟨⟨⟨rfl, setup.2.1⟩,
          fun _sky observed => observed.1⟩,
        ⟨rfl, setup.2.2.1⟩,
        ⟨rfl, setup.2.2.2.1⟩,
        ⟨rfl, rfl, setup.2.2.2.2.1⟩⟩⟩

theorem knox_estimator_outputs_make_shared_route_applicable
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (outputs : framework.EstimatorVarianceOutputs experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.SamplingVarianceRouteApplicableAt
        (framework.samplingVarianceModel experiment) := by
  let shared := framework.selectedSamplingVarianceContext experiment
  let model := framework.samplingVarianceModel experiment
  have sharedSetup : model.SingleRealizationEstimatorSetup :=
    (framework
      |>.single_sky_setup_realizes_shared_sampling_variance_setup
        experiment setup).2
  have sharedCalculation :
      model.EstimatorLawAndVarianceCalculation := by
    intro _
    have result := outputs
    refine
      ⟨⟨rfl, rfl, result.1⟩,
        ⟨rfl, rfl, result.2.1⟩,
        ⟨rfl, rfl, result.2.2.1⟩,
        ⟨rfl, rfl, result.2.2.2.1⟩, ?_⟩
    rcases result.2.2.2.2.2.1 with
      ⟨first, second, firstPossible, secondPossible,
        firstAccessible, secondAccessible, different⟩
    exact
      ⟨first, second,
        ⟨rfl, firstPossible⟩, ⟨rfl, secondPossible⟩,
        ⟨rfl, firstAccessible⟩, ⟨rfl, secondAccessible⟩, different⟩
  exact
    shared.setup_and_calculation_make_sampling_variance_route_applicable
      (framework.sampling_variance_model_retains_exact_paper_semantics
        experiment)
      sharedSetup sharedCalculation

theorem knox_estimator_variance_makes_shared_route_applicable
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.SamplingVarianceRouteApplicableAt (framework.samplingVarianceModel experiment) :=
  framework.knox_estimator_outputs_make_shared_route_applicable experiment setup
    (framework.harmonic_field_calculation_derives_estimator_outputs experiment setup calculation)

theorem knox_source_inputs_make_shared_sampling_variance_route_applicable
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (source : framework.knoxSamplingVarianceDerivationObtains experiment
      .fullSkyChiSquareNoiseFreeVariance) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.SamplingVarianceRouteApplicableAt
        (framework.samplingVarianceModel experiment) :=
  framework.knox_estimator_variance_makes_shared_route_applicable
    experiment source.1 source.2

theorem knox_source_inputs_realize_structural_sampling_variance_explanation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (source : framework.knoxSamplingVarianceDerivationObtains experiment
      .fullSkyChiSquareNoiseFreeVariance) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
        (framework.samplingVarianceModel experiment) :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.applicable_route_realizes_structural_power_spectrum_sampling_variance_explanation
      (framework
        |>.knox_source_inputs_make_shared_sampling_variance_route_applicable
          experiment source)

theorem
    knox_source_inputs_realize_source_structural_sampling_variance_explanation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (source : framework.knoxSamplingVarianceDerivationObtains experiment
      .fullSkyChiSquareNoiseFreeVariance) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
        (framework.samplingVarianceModel experiment)
          .fullSkyChiSquareNoiseFreeVariance
            (framework.knoxSamplingVarianceDerivationObtains experiment) :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.source_derivation_and_applicable_route_realize_source_structural_power_spectrum_sampling_variance_explanation
      .fullSkyChiSquareNoiseFreeVariance
      (framework.knoxSamplingVarianceDerivationObtains experiment)
      source
      (framework
        |>.knox_source_inputs_make_shared_sampling_variance_route_applicable
          experiment source)

theorem knox_estimator_variance_realizes_shared_route
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.EstablishedSamplingVarianceAt
        (framework.samplingVarianceModel experiment) :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.applicable_route_establishes_sampling_variance
      (framework.knox_estimator_variance_makes_shared_route_applicable
        experiment setup calculation)

/--
Primary anchors: Knox 1995 pp. 3, 5, 7-8 separates ensemble quadrupoles from
one sky, selects the full-sky Gaussian-beam setup, and computes a nonzero
noise-free estimator variance. The shared direct result retains the actual
full-sky setup, realized estimator outputs, distinct possible sky estimates,
and the resulting exclusion of exact ensemble recovery without importing
Knox's chi-square law as generic physics.
-/
theorem
    knox_estimator_variance_exhibits_nonvacuous_shared_sampling_variance
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    (framework.samplingVarianceModel experiment)
      |>.NonvacuousPowerSpectrumSamplingVarianceAt :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
      (framework.knox_estimator_variance_realizes_shared_route
        experiment setup calculation)

/-- Lower-level realization of already identified estimator outputs. This
moment bridge alone does not reconstruct the source's harmonic sky map. -/
def MeasureGroundedEstimatorVarianceCalculation [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real) : Prop :=
  framework.SingleSkyEstimatorSetup experiment →
    framework.estimateUnbiasedIn experiment framework.selectedMultipole ∧
      framework.estimatorHasChiSquareDistributionIn experiment framework.selectedMultipole ∧
        framework.estimatorVarianceComputedIn experiment framework.selectedMultipole ∧
          framework.positiveResidualSamplingVarianceIn experiment framework.selectedMultipole ∧
            framework.residualSamplingVarianceCalledCosmicVarianceIn
              experiment framework.selectedMultipole ∧
              framework.SelectedEstimatorVarianceFormulaPackageAt experiment ∧
                framework.SelectedChiSquareLikelihoodFormulaAt ∧
                  framework.ActualNoiseFreeHarmonicMomentsAt experiment measure valueOf

theorem measure_grounded_estimator_moments_reconstruct_estimator_outputs
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (calculation : framework.MeasureGroundedEstimatorVarianceCalculation
      experiment measure valueOf) :
    framework.SingleSkyEstimatorSetup experiment → framework.EstimatorVarianceOutputs experiment := by
  intro setup
  obtain ⟨unbiased, law, variance, positive, cosmic, formulas, likelihood, actual⟩ :=
    calculation setup
  exact ⟨unbiased, law, variance, positive, cosmic,
    framework.actual_noise_free_variance_realizes_sampling_variation
      experiment measure valueOf formulas actual, formulas, likelihood⟩

theorem measure_grounded_estimator_route_exhibits_nonvacuous_sampling_variance
    [MeasurableSpace T.Sky]
    (framework : CMBInferenceFramework T) (experiment : T.Experiment)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.MeasureGroundedEstimatorVarianceCalculation
      experiment measure valueOf) :
    (framework.samplingVarianceModel experiment).NonvacuousPowerSpectrumSamplingVarianceAt :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
      ((framework.selectedSamplingVarianceContext experiment)
        |>.applicable_route_establishes_sampling_variance
          (framework.knox_estimator_outputs_make_shared_route_applicable experiment setup
            (framework.measure_grounded_estimator_moments_reconstruct_estimator_outputs
              experiment measure valueOf calculation setup)))

theorem knox_estimator_variance_realizes_every_shared_sampling_variance_claim
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    ∀ claim,
      (framework.selectedSamplingVarianceContext experiment)
        |>.PowerSpectrumSamplingVarianceClaimHoldsAt
          (framework.samplingVarianceModel experiment) claim :=
  (framework.selectedSamplingVarianceContext experiment)
    |>.established_sampling_variance_realizes_every_shared_claim
      (framework.knox_estimator_variance_realizes_shared_route
        experiment setup calculation)

theorem knox_sampling_variance_model_establishes_theory_model_grounding
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.TheoryModelGroundingAt
        (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        framework.selectedModel framework.observedSky
          (framework.samplingVarianceModel experiment) := by
  let shared := framework.selectedSamplingVarianceContext experiment
  let samplingModel := framework.samplingVarianceModel experiment
  have theoryUse :
      (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        |>.theoryUsesSamplingVarianceModel
          framework.selectedModel samplingModel :=
    ⟨rfl, rfl, setup.1, setup.2.2.2.2.2.1⟩
  have represents :
      (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        |>.samplingVarianceModelRepresentsWorld
          samplingModel framework.observedSky :=
    ⟨rfl, rfl, setup.2.1, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1⟩
  exact
    shared.theory_model_inputs_establish_grounding
      (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
      framework.selectedModel framework.observedSky samplingModel
      (framework
        |>.single_sky_setup_realizes_shared_sampling_variance_setup
          experiment setup)
      theoryUse represents
      (fun _claim modelConclusion => modelConclusion)
      (fun _claim modelConclusion => modelConclusion)

theorem knox_estimator_variance_establishes_theory_model_grounded_sampling_variance
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    (framework.selectedSamplingVarianceContext experiment)
      |>.TheoryModelGroundedSamplingVarianceAt
        (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        framework.selectedModel framework.observedSky
          (framework.samplingVarianceModel experiment) := by
  have established :=
    framework.knox_estimator_variance_realizes_shared_route
      experiment setup calculation
  exact
    (framework.selectedSamplingVarianceContext experiment)
      |>.established_variance_and_grounding_establish_grounded_variance
        (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        established
        (framework
          |>.knox_sampling_variance_model_establishes_theory_model_grounding
            experiment setup)

theorem knox_estimator_variance_transfers_every_shared_sampling_variance_claim
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    ∀ claim,
      ((framework.selectedSamplingVarianceContext experiment)
        |>.toTheoryModelContext
          (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
        |>.theoryEntails
          (powerSpectrumSamplingVarianceTheoryAt
            framework.selectedModel
            (framework.samplingVarianceModel experiment))
          claim ()) ∧
        ((framework.selectedSamplingVarianceContext experiment)
          |>.toTheoryModelContext
            (framework.toPowerSpectrumSamplingVarianceInterpretation experiment)
          |>.trueIn
            (powerSpectrumSamplingVarianceWorldAt
              framework.observedSky
              (framework.samplingVarianceModel experiment))
            claim ()) := by
  exact
    (framework.selectedSamplingVarianceContext experiment)
      |>.grounded_sampling_variance_transfers_all_claims
        (framework
          |>.knox_estimator_variance_establishes_theory_model_grounded_sampling_variance
            experiment setup calculation)

theorem noise_free_measurement_retains_cosmic_variance
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    framework.NoiseFreeCosmicVarianceConclusion experiment ∧
      ¬(framework.selectedEnsembleSamplingContext
        |>.RecoversEnsembleTargetFromEveryRealization
          framework.selectedModel framework.selectedMultipole) := by
  let shared := framework.selectedSamplingVarianceContext experiment
  let model := framework.samplingVarianceModel experiment
  have established :
      shared.EstablishedSamplingVarianceAt model :=
    framework.knox_estimator_variance_realizes_shared_route
      experiment setup calculation
  have residual :=
    shared
      |>.established_sampling_variance_exposes_noise_exclusion_and_positive_variance
        established
  have result := framework.harmonic_field_calculation_derives_estimator_outputs
    experiment setup calculation
  refine
    ⟨⟨residual.1.2.2, residual.2.2.2,
      result.2.2.2.2.1, result.2.2.2.2.2.2.1⟩, ?_⟩
  have excluded :=
    shared.established_sampling_variance_excludes_exact_ensemble_recovery
      established
  intro recovery
  apply excluded
  intro sky possible accessible
  exact recovery sky possible.2 accessible.2

theorem noise_free_cosmic_variance_retains_selected_formula_package
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    framework.SelectedEstimatorVarianceFormulaPackageAt experiment :=
  (framework.noise_free_measurement_retains_cosmic_variance
    experiment setup calculation).1.2.2.2

theorem estimator_route_retains_printed_chi_square_likelihood_variable
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.SingleSkyEstimatorSetup experiment)
    (calculation : framework.EstimatorVarianceCalculation experiment) :
    framework.SelectedChiSquareLikelihoodFormulaAt ∧
      framework.chiSquareLikelihoodReadout.degreeOfFreedomValue =
        2 * framework.estimatorVarianceFormulaReadout.multipoleIndexValue + 1 := by
  have selected := (framework.harmonic_field_calculation_derives_estimator_outputs
    experiment setup calculation).2.2.2.2.2.2.2
  exact
    ⟨selected, by simpa only [selected.2.1] using selected.1.2.1⟩

def AngularResolutionSetup
    (framework : CMBInferenceFramework T)
    (narrow wide : T.Experiment) : Prop :=
  framework.fullSkyExperiment narrow ∧
    framework.fullSkyExperiment wide ∧
      framework.fixedDetectorWeight narrow wide ∧
        framework.gaussianBeam
            (framework.gaussianBeamOf narrow) ∧
          framework.gaussianBeam
              (framework.gaussianBeamOf wide) ∧
            framework.beamNarrowerThan
              (framework.gaussianBeamOf narrow)
                (framework.gaussianBeamOf wide) ∧
              framework.SelectedFixedDetectorWeightComparison

def AngularResolutionCalculation
    (framework : CMBInferenceFramework T)
    (narrow wide : T.Experiment)
    (foreground : T.ForegroundModel) : Prop :=
  framework.AngularResolutionSetup narrow wide →
    (∀ multipole,
      framework.precisionNoWorseAt narrow wide multipole) ∧
      (∀ multipole,
        framework.highMultipole multipole →
          framework.precisionStrictlyBetterAt narrow wide multipole) ∧
        framework.largerBeamSynthesizableFrom wide narrow ∧
          framework.foregroundModelFor foreground narrow ∧
            framework.multifrequencySeparationApplied foreground narrow ∧
              framework.effectiveNoiseDegradedByForegrounds
                foreground narrow ∧
                ¬framework.realisticForegroundCorrelationsIncluded
                  foreground ∧
                  (framework.beamComparisonReadout
                    |>.RetainsPrintedFixedWeightBeamComparison) ∧
                    (framework.foregroundCorrelationReadout
                      |>.RetainsPrintedForegroundScope)

theorem fixed_weight_smaller_beam_improves_multipole_precision
    (framework : CMBInferenceFramework T)
    (narrow wide : T.Experiment)
    (foreground : T.ForegroundModel)
    (setup : framework.AngularResolutionSetup narrow wide)
    (calculation :
      framework.AngularResolutionCalculation narrow wide foreground) :
    (∀ multipole,
      framework.precisionNoWorseAt narrow wide multipole) ∧
      (∀ multipole,
        framework.highMultipole multipole →
          framework.precisionStrictlyBetterAt narrow wide multipole) ∧
        framework.largerBeamSynthesizableFrom wide narrow ∧
          framework.effectiveNoiseDegradedByForegrounds foreground narrow ∧
            ¬framework.realisticForegroundCorrelationsIncluded
              foreground := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩

theorem beam_route_retains_detector_weight_beam_and_foreground_equations
    (framework : CMBInferenceFramework T)
    (narrow wide : T.Experiment)
    (foreground : T.ForegroundModel)
    (setup : framework.AngularResolutionSetup narrow wide)
    (calculation :
      framework.AngularResolutionCalculation narrow wide foreground) :
    framework.SelectedFixedDetectorWeightComparison ∧
      (framework.beamComparisonReadout
        |>.RetainsPrintedFixedWeightBeamComparison) ∧
        (framework.foregroundCorrelationReadout
          |>.RetainsPrintedForegroundScope) := by
  obtain ⟨_, _, _, _, _, _, _, beam, foregroundSource⟩ := calculation setup
  exact ⟨setup.2.2.2.2.2.2, beam, foregroundSource⟩

def LikelihoodForecastSetup
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (likelihood : T.Likelihood) : Prop :=
  framework.fullSkyExperiment experiment ∧
    framework.likelihoodFor
        likelihood experiment framework.selectedModel ∧
      framework.forecastConditionalOnFixedCosmology
        experiment framework.selectedModel ∧
        framework.SelectedChiSquareLikelihoodFormulaAt

def LikelihoodRecoveryCalculation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (likelihood : T.Likelihood) : Prop :=
  framework.LikelihoodForecastSetup experiment likelihood →
    framework.maximumLikelihoodRecoveryPerformed likelihood experiment ∧
      framework.forecastUncertainty experiment framework.scalarTilt
        forecastScalarTiltUncertainty ∧
        framework.forecastUncertainty experiment framework.tensorRatio
          forecastTensorRatioUncertainty ∧
          framework.forecastUncertainty experiment framework.pivotAmplitude
            forecastPivotAmplitudeRelativeUncertainty ∧
            framework.pivotAmplitudeUncorrelatedWithTilt
              experiment framework.pivotAmplitude framework.scalarTilt ∧
              framework.SelectedChiSquareLikelihoodFormulaAt

def ScopedParameterPrecision
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.forecastConditionalOnFixedCosmology
      experiment framework.selectedModel ∧
    framework.forecastUncertainty experiment framework.scalarTilt
      forecastScalarTiltUncertainty ∧
      framework.forecastUncertainty experiment framework.tensorRatio
        forecastTensorRatioUncertainty ∧
        framework.forecastUncertainty experiment framework.pivotAmplitude
          forecastPivotAmplitudeRelativeUncertainty

theorem likelihood_calculation_yields_scoped_parameter_precision
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (likelihood : T.Likelihood)
    (setup : framework.LikelihoodForecastSetup experiment likelihood)
    (calculation :
      framework.LikelihoodRecoveryCalculation experiment likelihood) :
    framework.ScopedParameterPrecision experiment ∧
      framework.pivotAmplitudeUncorrelatedWithTilt
        experiment framework.pivotAmplitude framework.scalarTilt := by
  have result := calculation setup
  exact
    ⟨⟨setup.2.2.1, result.2.1, result.2.2.1, result.2.2.2.1⟩,
      result.2.2.2.2.1⟩

theorem likelihood_recovery_retains_original_chi_square_density
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) (likelihood : T.Likelihood)
    (setup : framework.LikelihoodForecastSetup experiment likelihood)
    (calculation :
      framework.LikelihoodRecoveryCalculation experiment likelihood) :
    framework.SelectedChiSquareLikelihoodFormulaAt ∧
      (framework.chiSquareLikelihoodReadout
        |>.RetainsPrintedEstimatorLikelihood) := by
  have source := (calculation setup).2.2.2.2.2
  exact ⟨source, source.1⟩

def ConsistencyTestSetup
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.relationAssessedAt
      experiment framework.tensorRatio framework.tensorTilt ∧
    framework.parameterValue framework.selectedModel framework.tensorRatio =
      consistencyTestTensorRatio ∧
      framework.parameterValue framework.selectedModel framework.tensorTilt =
        consistencyTestTensorTilt ∧
        lowestOrderConsistencyRelation
          (framework.parameterValue
            framework.selectedModel framework.tensorRatio)
          (framework.parameterValue
            framework.selectedModel framework.tensorTilt)

def ConsistencyTestCalculation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment) : Prop :=
  framework.ConsistencyTestSetup experiment →
    framework.tensorLeverArmLimitedIn experiment ∧
      ¬framework.distinguishesFromZeroTilt
          experiment framework.selectedModel ∧
        framework.significantDeviationNeededToFalsify
          experiment framework.selectedModel

theorem limited_tensor_lever_arm_weakens_consistency_test
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (setup : framework.ConsistencyTestSetup experiment)
    (calculation : framework.ConsistencyTestCalculation experiment) :
    lowestOrderConsistencyRelation
        (framework.parameterValue
          framework.selectedModel framework.tensorRatio)
        (framework.parameterValue
          framework.selectedModel framework.tensorTilt) ∧
      framework.tensorLeverArmLimitedIn experiment ∧
        ¬framework.distinguishesFromZeroTilt
            experiment framework.selectedModel ∧
          framework.significantDeviationNeededToFalsify
            experiment framework.selectedModel := by
  have result := calculation setup
  exact ⟨setup.2.2.2, result.1, result.2.1, result.2.2⟩

def CosmologicalConstantCorrectionSetup
    (framework : CMBInferenceFramework T) : Prop :=
  framework.cosmologicalConstantNonzeroIn framework.selectedModel ∧
    framework.lateIntegratedSachsWolfeAffectsScalarLowMultipoles
        framework.selectedModel ∧
      framework.tensorLowMultipolesWeaklyAffectedByCosmologicalConstant
        framework.selectedModel ∧
        framework.quadrupoleCorrectionReadout.scalarCorrectionFactorValue =
            framework.scalarCorrectionFactor framework.selectedModel ∧
          framework.quadrupoleCorrectionReadout.tensorCorrectionFactorValue =
            framework.tensorCorrectionFactor framework.selectedModel

def CosmologicalConstantCorrectionCalculation
    (framework : CMBInferenceFramework T) : Prop :=
  framework.CosmologicalConstantCorrectionSetup →
    framework.correctionFactorsNumericallyComputed
        framework.selectedModel ∧
      correctedConsistencyRelation
        (framework.parameterValue
          framework.selectedModel framework.tensorRatio)
        (framework.parameterValue
          framework.selectedModel framework.tensorTilt)
        (framework.scalarCorrectionFactor framework.selectedModel)
        (framework.tensorCorrectionFactor framework.selectedModel) ∧
        framework.SelectedQuadrupoleCorrectionFormulaAt

theorem cosmological_constant_requires_corrected_consistency_relation
    (framework : CMBInferenceFramework T)
    (setup : framework.CosmologicalConstantCorrectionSetup)
    (calculation :
      framework.CosmologicalConstantCorrectionCalculation) :
    framework.lateIntegratedSachsWolfeAffectsScalarLowMultipoles
        framework.selectedModel ∧
      framework.tensorLowMultipolesWeaklyAffectedByCosmologicalConstant
        framework.selectedModel ∧
        framework.correctionFactorsNumericallyComputed
          framework.selectedModel ∧
          correctedConsistencyRelation
            (framework.parameterValue
              framework.selectedModel framework.tensorRatio)
            (framework.parameterValue
              framework.selectedModel framework.tensorTilt)
            (framework.scalarCorrectionFactor framework.selectedModel)
            (framework.tensorCorrectionFactor framework.selectedModel) := by
  have result := calculation setup
  exact ⟨setup.2.1, setup.2.2.1, result.1, result.2.1⟩

theorem cosmological_correction_retains_both_squared_quadrupole_ratios
    (framework : CMBInferenceFramework T)
    (setup : framework.CosmologicalConstantCorrectionSetup)
    (calculation : framework.CosmologicalConstantCorrectionCalculation) :
    framework.SelectedQuadrupoleCorrectionFormulaAt ∧
      (framework.quadrupoleCorrectionReadout
        |>.RetainsPrintedScalarTensorCorrections) := by
  have selected := (calculation setup).2.2
  exact ⟨selected, selected.1⟩

def CosmicConfusionSetup
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (nuisance : T.CosmologicalParameter) : Prop :=
  framework.forecastConditionalOnFixedCosmology
      experiment framework.selectedModel ∧
    framework.nuisanceParameterUncertain nuisance framework.selectedModel ∧
      framework.nuisanceParameterShiftsForecast
        nuisance experiment framework.scalarTilt ∧
        framework.nuisanceParameterShiftsForecast
          nuisance experiment framework.tensorRatio

def CosmicConfusionCalculation
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (nuisance : T.CosmologicalParameter) : Prop :=
  framework.CosmicConfusionSetup experiment nuisance →
    framework.nuisanceUncertaintyDominatesStatisticalForecast
        nuisance experiment framework.scalarTilt ∧
      framework.nuisanceUncertaintyDominatesStatisticalForecast
        nuisance experiment framework.tensorRatio ∧
        framework.higherMultipolesMayLiftDegeneracy experiment nuisance ∧
          (framework.baryonNuisanceResponseReadout
            |>.RetainsPrintedBaryonResponseEquations)

def ConditionalSatelliteCapability
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (nuisance : T.CosmologicalParameter) : Prop :=
  framework.ScopedParameterPrecision experiment ∧
    framework.nuisanceUncertaintyDominatesStatisticalForecast
        nuisance experiment framework.scalarTilt ∧
      framework.nuisanceUncertaintyDominatesStatisticalForecast
          nuisance experiment framework.tensorRatio ∧
        framework.higherMultipolesMayLiftDegeneracy experiment nuisance ∧
          (framework.baryonNuisanceResponseReadout
            |>.RetainsPrintedBaryonResponseEquations)

theorem nuisance_uncertainty_can_dominate_statistical_precision
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (nuisance : T.CosmologicalParameter)
    (precision : framework.ScopedParameterPrecision experiment)
    (setup : framework.CosmicConfusionSetup experiment nuisance)
    (calculation :
      framework.CosmicConfusionCalculation experiment nuisance) :
    framework.ConditionalSatelliteCapability experiment nuisance := by
  have result := calculation setup
  exact
    ⟨precision, result.1, result.2.1, result.2.2.1,
      result.2.2.2⟩

theorem cosmic_confusion_retains_printed_baryon_response_coefficients
    (framework : CMBInferenceFramework T)
    (experiment : T.Experiment)
    (nuisance : T.CosmologicalParameter)
    (setup : framework.CosmicConfusionSetup experiment nuisance)
    (calculation : framework.CosmicConfusionCalculation experiment nuisance) :
    framework.baryonNuisanceResponseReadout
      |>.RetainsPrintedBaryonResponseEquations :=
  (calculation setup).2.2.2

namespace Countermodels

/-- The full-sky quadrupole has exactly five independent harmonic modes. -/
noncomputable def physicalFullSkyQuadrupole : HarmonicSamplingReadout where
  multipoleIndexValue := 2
  independentModeCountValue := 5
  angularPowerValue := 1
  modeCovarianceValueAt := fun first second =>
    if first = second then 1 else 0
  fullSkyCoverageFractionValue := 1
  temperatureVarianceContributionValue := 5 / (4 * Real.pi)
  gaussianWindowValue := 1

section CalibratedFieldBoundary

local instance (n : Nat) : MeasurableSpace (Fin n) := ⊤

noncomputable def finiteSignalNoiseDistribution : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    norm_num [Fin.sum_univ_succ]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

def finiteSignalNoiseAmplitude (state : Fin 2) : Real := if state = 0 then -1 else 1

/-- An independent binary signal and binary detector, used only as a
calibration diagnostic, not as a Gaussian full-sky CMB ensemble. -/
noncomputable def finiteSignalNoiseMap : HarmonicSkyMap (Fin 2) (Fin 2) 1 where
  ensembleMeasure := finiteSignalNoiseDistribution.toMeasure.prod
    finiteSignalNoiseDistribution.toMeasure
  signalAmplitude := fun _ => finiteSignalNoiseAmplitude
  noiseAmplitude := fun _ => finiteSignalNoiseAmplitude

noncomputable def calibratedFiniteMap : QuadraticFieldSampling.Readout (Fin 2 × Fin 2) (Fin 1) :=
  finiteSignalNoiseMap.measuredReadout 0 1

local instance : IsProbabilityMeasure calibratedFiniteMap.ensembleMeasure := by
  change IsProbabilityMeasure (finiteSignalNoiseDistribution.toMeasure.prod
    finiteSignalNoiseDistribution.toMeasure)
  infer_instance

local instance : IsFiniteMeasure calibratedFiniteMap.observationMeasure := by
  change IsFiniteMeasure (Measure.count : Measure (Fin 1))
  infer_instance

theorem finite_signal_plus_noise_estimator_retains_actual_calibration :
    calibratedFiniteMap.Regular ∧
    (∫ state, finiteSignalNoiseAmplitude state ∂finiteSignalNoiseDistribution.toMeasure) = 0 ∧
    (∫ state, finiteSignalNoiseAmplitude state ^ 2 ∂finiteSignalNoiseDistribution.toMeasure) = 1 ∧
    (∫ sample, calibratedFiniteMap.estimator sample ∂calibratedFiniteMap.ensembleMeasure) = 1 ∧
    calibratedFiniteMap.estimator (0, 1) = -1 := by
  have mass : calibratedFiniteMap.observationMass = 1 := by
    simpa only [Fintype.card_fin, Nat.cast_one] using calibratedFiniteMap.counting_observation_mass rfl
  have countTotal : (Measure.count : Measure (Fin 1)).real Set.univ = 1 := mass
  have formula : calibratedFiniteMap.estimator = fun sample =>
      (finiteSignalNoiseAmplitude sample.1 + finiteSignalNoiseAmplitude sample.2) ^ 2 - 1 := by
    funext sample
    unfold QuadraticFieldSampling.Readout.estimator QuadraticFieldSampling.Readout.power
    rw [mass]
    simp [QuadraticFieldSampling.Readout.rawPower, calibratedFiniteMap,
      HarmonicSkyMap.measuredReadout, finiteSignalNoiseMap, countTotal]
  refine ⟨⟨inferInstance, inferInstance, by rw [mass]; norm_num,
    fun _ => MemLp.of_discrete, Integrable.of_finite, Integrable.of_finite,
    MemLp.of_discrete, Integrable.of_finite⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [finiteSignalNoiseAmplitude, finiteSignalNoiseDistribution, PMF.integral_eq_sum,
      Fin.sum_univ_succ, smul_eq_mul]
  · norm_num [finiteSignalNoiseAmplitude, finiteSignalNoiseDistribution, PMF.integral_eq_sum,
      Fin.sum_univ_succ, smul_eq_mul]
    change (1 / 2 : Real) * 1 + 1 / 2 = 1
    norm_num
  · change (∫ sample, calibratedFiniteMap.estimator sample
        ∂finiteSignalNoiseDistribution.toMeasure.prod finiteSignalNoiseDistribution.toMeasure) = 1
    rw [formula, integral_prod _ Integrable.of_finite]
    norm_num [finiteSignalNoiseAmplitude, finiteSignalNoiseDistribution, PMF.integral_eq_sum,
      Fin.sum_univ_succ, smul_eq_mul]
    change (1 / 2 : Real) * (1 / 2 * 3 + -(1 / 2)) +
      1 / 2 * (-(1 / 2) + 1 / 2 * 3) = 1
    norm_num
  · rw [formula]
    norm_num [finiteSignalNoiseAmplitude]

def CalibratedSignalNoiseField : Prop :=
  calibratedFiniteMap.Regular ∧ calibratedFiniteMap.noisePower = 1 ∧
    (∫ state, finiteSignalNoiseAmplitude state ∂finiteSignalNoiseDistribution.toMeasure) = 0 ∧
    (∫ state, finiteSignalNoiseAmplitude state ^ 2 ∂finiteSignalNoiseDistribution.toMeasure) = 1 ∧
    (∫ sample, calibratedFiniteMap.estimator sample ∂calibratedFiniteMap.ensembleMeasure) = 1

def EveryCalibratedEstimateIsNonnegative : Prop :=
  ∀ sample, 0 ≤ calibratedFiniteMap.estimator sample

theorem actual_noise_mean_subtraction_does_not_preserve_pointwise_nonnegativity :
    CalibratedSignalNoiseField ∧ ¬EveryCalibratedEstimateIsNonnegative := by
  have actual := finite_signal_plus_noise_estimator_retains_actual_calibration
  refine ⟨⟨actual.1, rfl, actual.2.1, actual.2.2.1, actual.2.2.2.1⟩, ?_⟩
  intro nonnegative
  have atCancellation := nonnegative (0, 1)
  rw [actual.2.2.2.2] at atCancellation
  norm_num at atCancellation

end CalibratedFieldBoundary

/-- A negative, interior estimator value at `ell=3` obeys the full printed
likelihood with seven real degrees of freedom and its exact Jacobian. -/
noncomputable def negativeOctupoleLikelihood : ChiSquareLikelihoodReadout where
  multipoleIndexValue := 3
  degreeOfFreedomValue := 7
  angularPowerValue := 1
  estimatedAngularPowerValue := -(1 / 2)
  weightPerSolidAngleValue := 1
  beamWidthValue := 0
  chiSquareVariableValue := 7 / 4
  likelihoodNormalizationValue :=
    7 / (2 * (2 : Real) ^ ((7 : Real) / 2) * Real.Gamma ((7 : Real) / 2))
  likelihoodDensityValue :=
    (7 / (2 * (2 : Real) ^ ((7 : Real) / 2) * Real.Gamma ((7 : Real) / 2))) *
      (7 / 4 : Real) ^ ((5 : Real) / 2) * Real.exp (-(7 / 8))

theorem general_estimator_likelihood_allows_negative_nonquadrupole_estimates :
    negativeOctupoleLikelihood.RetainsPrintedEstimatorLikelihood ∧
      negativeOctupoleLikelihood.estimatedAngularPowerValue < 0 ∧
        negativeOctupoleLikelihood.degreeOfFreedomValue ≠ 5 := by
  norm_num [ChiSquareLikelihoodReadout.RetainsPrintedEstimatorLikelihood,
    ChiSquareLikelihoodReadout.beamDeconvolvedNoiseValue, negativeOctupoleLikelihood]

theorem full_sky_quadrupole_realizes_original_five_mode_covariance :
    (physicalFullSkyQuadrupole
      |>.RetainsPrintedFullSkyHarmonicSampling) ∧
      physicalFullSkyQuadrupole.independentModeCountValue = 5 := by
  norm_num [HarmonicSamplingReadout.RetainsPrintedFullSkyHarmonicSampling,
    physicalFullSkyQuadrupole]
  intro first second
  rfl

noncomputable def physicalFullSkyOctupole : HarmonicSamplingReadout where
  multipoleIndexValue := 3
  independentModeCountValue := 7
  angularPowerValue := 1
  modeCovarianceValueAt := fun first second => if first = second then 1 else 0
  fullSkyCoverageFractionValue := 1
  temperatureVarianceContributionValue := 7 / (4 * Real.pi)
  gaussianWindowValue := 1

theorem printed_full_sky_harmonic_sampling_is_not_restricted_to_the_quadrupole :
    physicalFullSkyOctupole.RetainsPrintedFullSkyHarmonicSampling ∧
      physicalFullSkyOctupole.independentModeCountValue ≠ 5 := by
  norm_num [HarmonicSamplingReadout.RetainsPrintedFullSkyHarmonicSampling, physicalFullSkyOctupole]
  intro first second
  rfl

def QuadrupoleHasNoCosmicVariance : Prop :=
  EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout.noiseFreeVarianceValue =
    0

theorem five_exactly_measured_full_sky_modes_do_not_remove_cosmic_variance :
    physicalFullSkyQuadrupole.independentModeCountValue = 5 ∧
      ¬QuadrupoleHasNoCosmicVariance := by
  norm_num [QuadrupoleHasNoCosmicVariance, physicalFullSkyQuadrupole,
    EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout]

def FiniteDetectorVarianceEqualsNoiseFreeVariance : Prop :=
  EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout.estimatorVarianceValue =
    EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout.noiseFreeVarianceValue

theorem finite_detector_weight_does_not_realize_the_zero_noise_limit :
    0 < (EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout
      |>.weightPerSolidAngleValue) ∧
      ¬FiniteDetectorVarianceEqualsNoiseFreeVariance := by
  norm_num [FiniteDetectorVarianceEqualsNoiseFreeVariance,
    EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout]

noncomputable def partialSkyQuadrupole : HarmonicSamplingReadout :=
  { physicalFullSkyQuadrupole with
    fullSkyCoverageFractionValue := 1 / 2 }

theorem partial_sky_power_does_not_supply_full_sky_cosmic_variance_domain :
    0 < partialSkyQuadrupole.angularPowerValue ∧
      partialSkyQuadrupole.independentModeCountValue = 5 ∧
        ¬partialSkyQuadrupole.AppliesFullSkyEstimator := by
  norm_num [HarmonicSamplingReadout.AppliesFullSkyEstimator,
    partialSkyQuadrupole, physicalFullSkyQuadrupole]

noncomputable def wrongQuadrupoleModeCount : HarmonicSamplingReadout :=
  { physicalFullSkyQuadrupole with
    independentModeCountValue := 4 }

theorem full_sky_coverage_does_not_supply_the_printed_mode_count :
    wrongQuadrupoleModeCount.fullSkyCoverageFractionValue = 1 ∧
      ¬wrongQuadrupoleModeCount.AppliesFullSkyEstimator := by
  norm_num [HarmonicSamplingReadout.AppliesFullSkyEstimator,
    wrongQuadrupoleModeCount, physicalFullSkyQuadrupole]

/-- Fine and coarse pixels have equal observing weight but different noise. -/
noncomputable def finePixelDetector : DetectorWeightReadout where
  detectorSensitivitySquaredValue := 4
  totalObservationTimeValue := 4
  pixelSolidAngleValue := 1 / 4
  pixelObservationTimeValue := 1
  pixelNoiseVarianceValue := 4
  weightPerSolidAngleValue := 1

noncomputable def coarsePixelDetector : DetectorWeightReadout where
  detectorSensitivitySquaredValue := 4
  totalObservationTimeValue := 4
  pixelSolidAngleValue := 1 / 2
  pixelObservationTimeValue := 2
  pixelNoiseVarianceValue := 2
  weightPerSolidAngleValue := 1

theorem original_detector_weight_stays_fixed_while_pixel_noise_changes :
    (finePixelDetector |>.RetainsPrintedDetectorWeightEquations) ∧
      (coarsePixelDetector |>.RetainsPrintedDetectorWeightEquations) ∧
        finePixelDetector.weightPerSolidAngleValue =
          coarsePixelDetector.weightPerSolidAngleValue ∧
          finePixelDetector.pixelNoiseVarianceValue ≠
            coarsePixelDetector.pixelNoiseVarianceValue := by
  norm_num [DetectorWeightReadout.RetainsPrintedDetectorWeightEquations,
    finePixelDetector, coarsePixelDetector]
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · change (1 : Real) = (1 : Real)⁻¹
    norm_num
  · change (1 : Real) = (1 : Real)⁻¹
    norm_num

def EqualPixelNoise
    (first second : DetectorWeightReadout) : Prop :=
  first.pixelNoiseVarianceValue = second.pixelNoiseVarianceValue

theorem fixed_detector_weight_does_not_mean_equal_pixel_noise :
    finePixelDetector.weightPerSolidAngleValue =
        coarsePixelDetector.weightPerSolidAngleValue ∧
      ¬EqualPixelNoise finePixelDetector coarsePixelDetector := by
  norm_num [EqualPixelNoise, finePixelDetector, coarsePixelDetector]

/-- Equation (4) compares beam widths zero and one at `l=2,w=C_l=1`. -/
noncomputable def physicalFixedWeightBeamComparison : BeamComparisonReadout where
  multipoleIndexValue := 2
  angularPowerValue := 1
  sharedDetectorWeightValue := 1
  narrowerBeamWidthValue := 0
  widerBeamWidthValue := 1
  narrowerVarianceValue := 8 / 5
  widerVarianceValue := (2 / 5) * (1 + Real.exp 4) ^ 2

theorem original_fixed_weight_beams_realize_both_variance_equations :
    physicalFixedWeightBeamComparison
      |>.RetainsPrintedFixedWeightBeamComparison := by
  norm_num [BeamComparisonReadout.RetainsPrintedFixedWeightBeamComparison,
    BeamComparisonReadout.varianceAt, physicalFixedWeightBeamComparison]

theorem original_narrower_beam_strictly_reduces_quadrupole_variance :
    physicalFixedWeightBeamComparison.narrowerVarianceValue <
      physicalFixedWeightBeamComparison.widerVarianceValue := by
  have growth : (1 : Real) < Real.exp 4 :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  change (8 / 5 : Real) < (2 / 5) * (1 + Real.exp 4) ^ 2
  nlinarith [sq_nonneg (Real.exp 4 - 1)]

theorem equal_detector_weight_does_not_make_distinct_beams_equally_precise :
    0 < physicalFixedWeightBeamComparison.sharedDetectorWeightValue ∧
      physicalFixedWeightBeamComparison.narrowerVarianceValue ≠
        physicalFixedWeightBeamComparison.widerVarianceValue := by
  constructor
  · norm_num [physicalFixedWeightBeamComparison]
  · exact ne_of_lt original_narrower_beam_strictly_reduces_quadrupole_variance

noncomputable def narrowBeamWithoutVarianceCalculation : BeamComparisonReadout :=
  { physicalFixedWeightBeamComparison with
    narrowerVarianceValue := 3
    widerVarianceValue := 2 }

def BeamIsNarrower (readout : BeamComparisonReadout) : Prop :=
  readout.narrowerBeamWidthValue < readout.widerBeamWidthValue

def BeamVarianceIsStrictlyImproved (readout : BeamComparisonReadout) : Prop :=
  readout.narrowerVarianceValue < readout.widerVarianceValue

theorem a_narrower_beam_without_variance_calculation_does_not_improve_precision :
    BeamIsNarrower narrowBeamWithoutVarianceCalculation ∧
      ¬BeamVarianceIsStrictlyImproved
        narrowBeamWithoutVarianceCalculation := by
  norm_num [BeamIsNarrower, BeamVarianceIsStrictlyImproved,
    narrowBeamWithoutVarianceCalculation, physicalFixedWeightBeamComparison]

/-- Appendix equation (31) gives `V=5` when estimate and ensemble power agree. -/
noncomputable def physicalQuadrupoleLikelihood : ChiSquareLikelihoodReadout where
  multipoleIndexValue := 2
  degreeOfFreedomValue := 5
  angularPowerValue := 1
  estimatedAngularPowerValue := 1
  weightPerSolidAngleValue := 1
  beamWidthValue := 0
  chiSquareVariableValue := 5
  likelihoodNormalizationValue := 1
  likelihoodDensityValue := Real.sqrt (5 ^ 3) * Real.exp (-(5 / 2 : Real))

theorem original_quadrupole_likelihood_realizes_five_degree_chi_square :
    (physicalQuadrupoleLikelihood
      |>.RetainsPrintedQuadrupoleLikelihood) ∧
      physicalQuadrupoleLikelihood.degreeOfFreedomValue = 5 ∧
        physicalQuadrupoleLikelihood.chiSquareVariableValue = 5 := by
  norm_num [ChiSquareLikelihoodReadout.RetainsPrintedQuadrupoleLikelihood,
    ChiSquareLikelihoodReadout.beamDeconvolvedNoiseValue,
    physicalQuadrupoleLikelihood]
  rfl

noncomputable def wrongLikelihoodDegreeCount : ChiSquareLikelihoodReadout :=
  { physicalQuadrupoleLikelihood with
    degreeOfFreedomValue := 4 }

def PositiveLikelihoodSetup (readout : ChiSquareLikelihoodReadout) : Prop :=
  0 < readout.angularPowerValue ∧
    0 < readout.weightPerSolidAngleValue ∧
      0 < readout.likelihoodNormalizationValue

theorem a_named_positive_likelihood_does_not_supply_its_chi_square_mode_count :
    PositiveLikelihoodSetup wrongLikelihoodDegreeCount ∧
      ¬wrongLikelihoodDegreeCount.RetainsPrintedQuadrupoleLikelihood := by
  constructor
  · norm_num [PositiveLikelihoodSetup, wrongLikelihoodDegreeCount,
      physicalQuadrupoleLikelihood]
  · intro source
    have count := source.2.1
    norm_num [wrongLikelihoodDegreeCount, physicalQuadrupoleLikelihood] at count

noncomputable def wrongLikelihoodVariable : ChiSquareLikelihoodReadout :=
  { physicalQuadrupoleLikelihood with
    chiSquareVariableValue := 4 }

theorem a_correct_mode_count_does_not_supply_the_printed_likelihood_variable :
    wrongLikelihoodVariable.degreeOfFreedomValue = 5 ∧
      ¬wrongLikelihoodVariable.RetainsPrintedQuadrupoleLikelihood := by
  constructor
  · norm_num [wrongLikelihoodVariable, physicalQuadrupoleLikelihood]
  · intro source
    have chiSquareEquation := source.2.2.2.2.2.2.1
    norm_num [ChiSquareLikelihoodReadout.beamDeconvolvedNoiseValue,
      wrongLikelihoodVariable, physicalQuadrupoleLikelihood] at chiSquareEquation
    change (4 : Real) = 5 at chiSquareEquation
    norm_num at chiSquareEquation

/-- Cleaning increases scalar noise while leaving nonzero cross-pixel noise. -/
noncomputable def correlatedForegroundCleaning : ForegroundCorrelationReadout where
  cleanPixelNoiseVarianceValue := 1
  foregroundDegradedVarianceValue := 4
  actualCrossPixelCovarianceValue := 1 / 2
  simplifiedCrossPixelCovarianceValue := 0

theorem foreground_cleaning_realizes_degradation_and_omitted_pixel_correlation :
    (correlatedForegroundCleaning |>.RetainsPrintedForegroundScope) ∧
      ¬correlatedForegroundCleaning.ForegroundPixelsAreUncorrelated := by
  norm_num [ForegroundCorrelationReadout.RetainsPrintedForegroundScope,
    ForegroundCorrelationReadout.ForegroundPixelsAreUncorrelated,
    correlatedForegroundCleaning]

def ScalarForegroundNoiseDegraded
    (readout : ForegroundCorrelationReadout) : Prop :=
  readout.cleanPixelNoiseVarianceValue <
    readout.foregroundDegradedVarianceValue

theorem scalar_foreground_degradation_does_not_remove_pixel_correlations :
    ScalarForegroundNoiseDegraded correlatedForegroundCleaning ∧
      ¬correlatedForegroundCleaning.ForegroundPixelsAreUncorrelated := by
  norm_num [ScalarForegroundNoiseDegraded,
    ForegroundCorrelationReadout.ForegroundPixelsAreUncorrelated,
    correlatedForegroundCleaning]

def SimplifiedForegroundCovarianceIsZero
    (readout : ForegroundCorrelationReadout) : Prop :=
  readout.simplifiedCrossPixelCovarianceValue = 0

theorem a_zero_simplified_foreground_covariance_does_not_describe_actual_noise :
    SimplifiedForegroundCovarianceIsZero correlatedForegroundCleaning ∧
      ¬correlatedForegroundCleaning.ForegroundPixelsAreUncorrelated := by
  norm_num [SimplifiedForegroundCovarianceIsZero,
    ForegroundCorrelationReadout.ForegroundPixelsAreUncorrelated,
    correlatedForegroundCleaning]

/-- A doubled scalar quadrupole has `f_S=4`, while the tensor keeps `f_T=1`. -/
noncomputable def lambdaCorrectedQuadrupoles : QuadrupoleCorrectionReadout where
  scalarQuadrupoleWithoutLambdaValue := 1
  scalarQuadrupoleWithLambdaValue := 2
  tensorQuadrupoleWithoutLambdaValue := 1
  tensorQuadrupoleWithLambdaValue := 1
  scalarCorrectionFactorValue := 4
  tensorCorrectionFactorValue := 1
  tensorTiltValue := -(4 / 7)
  tensorRatioValue := 1

theorem cosmological_constant_realizes_distinct_squared_quadrupole_corrections :
    (lambdaCorrectedQuadrupoles
      |>.RetainsPrintedScalarTensorCorrections) ∧
      lambdaCorrectedQuadrupoles.scalarCorrectionFactorValue = 4 ∧
        lambdaCorrectedQuadrupoles.tensorCorrectionFactorValue = 1 ∧
          ¬lambdaCorrectedQuadrupoles.UncorrectedConsistencyRelation := by
  norm_num [QuadrupoleCorrectionReadout.RetainsPrintedScalarTensorCorrections,
    QuadrupoleCorrectionReadout.UncorrectedConsistencyRelation,
    lambdaCorrectedQuadrupoles]
  refine ⟨rfl, ?_⟩
  intro impossible
  change (1 : Real) = 4 at impossible
  norm_num at impossible

theorem corrected_inflationary_relation_does_not_imply_uncorrected_relation :
    (lambdaCorrectedQuadrupoles
      |>.RetainsPrintedScalarTensorCorrections) ∧
      ¬lambdaCorrectedQuadrupoles.UncorrectedConsistencyRelation := by
  have witness :=
    cosmological_constant_realizes_distinct_squared_quadrupole_corrections
  exact ⟨witness.1, witness.2.2.2⟩

noncomputable def namedCorrectionsWithoutSquaredRatios :
    QuadrupoleCorrectionReadout :=
  { lambdaCorrectedQuadrupoles with
    scalarQuadrupoleWithLambdaValue := 3 }

def NamedDistinctCorrectionFactors
    (readout : QuadrupoleCorrectionReadout) : Prop :=
  0 < readout.scalarCorrectionFactorValue ∧
    0 < readout.tensorCorrectionFactorValue ∧
      readout.scalarCorrectionFactorValue ≠
        readout.tensorCorrectionFactorValue

theorem named_scalar_tensor_factors_do_not_supply_squared_quadrupole_ratios :
    NamedDistinctCorrectionFactors namedCorrectionsWithoutSquaredRatios ∧
      ¬(namedCorrectionsWithoutSquaredRatios
        |>.RetainsPrintedScalarTensorCorrections) := by
  constructor
  · norm_num [NamedDistinctCorrectionFactors,
      namedCorrectionsWithoutSquaredRatios, lambdaCorrectedQuadrupoles]
  · intro source
    have scalar := source.2.2.1
    norm_num [namedCorrectionsWithoutSquaredRatios,
      lambdaCorrectedQuadrupoles] at scalar

/-- Ten-percent baryon uncertainty exceeds both original conditional errors. -/
noncomputable def tenPercentBaryonUncertainty :
    BaryonNuisanceResponseReadout where
  fractionalBaryonDensityUncertaintyValue := 1 / 10
  scalarTiltShiftValue := 1 / 40
  tensorRatioShiftValue := 13 / 100
  conditionalScalarTiltUncertaintyValue := 16 / 1000
  conditionalTensorRatioUncertaintyValue := 11 / 100

theorem original_baryon_response_exceeds_both_conditional_forecast_errors :
    (tenPercentBaryonUncertainty
      |>.RetainsPrintedBaryonResponseEquations) ∧
      tenPercentBaryonUncertainty.conditionalScalarTiltUncertaintyValue <
        tenPercentBaryonUncertainty.scalarTiltShiftValue ∧
        tenPercentBaryonUncertainty.conditionalTensorRatioUncertaintyValue <
          tenPercentBaryonUncertainty.tensorRatioShiftValue ∧
          ¬tenPercentBaryonUncertainty.BothNuisanceShiftsAreSubdominant := by
  norm_num [BaryonNuisanceResponseReadout.RetainsPrintedBaryonResponseEquations,
    BaryonNuisanceResponseReadout.BothNuisanceShiftsAreSubdominant,
    tenPercentBaryonUncertainty]

/-- Same two-point power can hide different non-Gaussian fourth moments. -/
structure ThreeOutcomeMomentReadout where
  firstWeightValue : Real
  secondWeightValue : Real
  thirdWeightValue : Real
  firstOutcomeValue : Real
  secondOutcomeValue : Real
  thirdOutcomeValue : Real
  secondMomentValue : Real
  fourthMomentValue : Real

def ThreeOutcomeMomentReadout.HasNormalizedCenteredMoments
    (readout : ThreeOutcomeMomentReadout) : Prop :=
  0 ≤ readout.firstWeightValue ∧
    0 ≤ readout.secondWeightValue ∧
      0 ≤ readout.thirdWeightValue ∧
        readout.firstWeightValue + readout.secondWeightValue +
            readout.thirdWeightValue = 1 ∧
          readout.firstWeightValue * readout.firstOutcomeValue +
              readout.secondWeightValue * readout.secondOutcomeValue +
                readout.thirdWeightValue * readout.thirdOutcomeValue = 0 ∧
            readout.secondMomentValue =
                readout.firstWeightValue * readout.firstOutcomeValue ^ 2 +
                  readout.secondWeightValue * readout.secondOutcomeValue ^ 2 +
                    readout.thirdWeightValue * readout.thirdOutcomeValue ^ 2 ∧
              readout.fourthMomentValue =
                readout.firstWeightValue * readout.firstOutcomeValue ^ 4 +
                  readout.secondWeightValue * readout.secondOutcomeValue ^ 4 +
                    readout.thirdWeightValue * readout.thirdOutcomeValue ^ 4

noncomputable def unitAmplitudeModeDistribution : ThreeOutcomeMomentReadout where
  firstWeightValue := 1 / 2
  secondWeightValue := 1 / 2
  thirdWeightValue := 0
  firstOutcomeValue := -1
  secondOutcomeValue := 1
  thirdOutcomeValue := 0
  secondMomentValue := 1
  fourthMomentValue := 1

noncomputable def rareLargeAmplitudeModeDistribution :
    ThreeOutcomeMomentReadout where
  firstWeightValue := 1 / 8
  secondWeightValue := 3 / 4
  thirdWeightValue := 1 / 8
  firstOutcomeValue := -2
  secondOutcomeValue := 0
  thirdOutcomeValue := 2
  secondMomentValue := 1
  fourthMomentValue := 4

theorem identical_angular_power_without_gaussianity_does_not_fix_higher_moments :
    unitAmplitudeModeDistribution.HasNormalizedCenteredMoments ∧
      rareLargeAmplitudeModeDistribution.HasNormalizedCenteredMoments ∧
        unitAmplitudeModeDistribution.secondMomentValue =
          rareLargeAmplitudeModeDistribution.secondMomentValue ∧
          unitAmplitudeModeDistribution.fourthMomentValue ≠
            rareLargeAmplitudeModeDistribution.fourthMomentValue := by
  norm_num [ThreeOutcomeMomentReadout.HasNormalizedCenteredMoments,
    unitAmplitudeModeDistribution, rareLargeAmplitudeModeDistribution]
  constructor
  · field_simp
    change (2 : Real) = 1 + 1
    norm_num
  constructor
  · rfl
  · field_simp
    change (4 : Real) * 8 = 16 + 8 * 2
    norm_num

/-!
Knox's one-sky warning concerns two logically distinct quantities: detector
noise on a realization and the estimator value returned by that realization.
A finite readout keeps both possible skies, their ensemble weights, the
ensemble target, and the two noise variances visible.
-/
structure TwoSkyEstimatorReadout where
  firstSkyWeightValue : Real
  secondSkyWeightValue : Real
  firstEstimateValue : Real
  secondEstimateValue : Real
  ensembleTargetValue : Real
  firstDetectorNoiseVarianceValue : Real
  secondDetectorNoiseVarianceValue : Real

def TwoSkyEstimatorReadout.NoiseFreePossibleSkies
    (readout : TwoSkyEstimatorReadout) : Prop :=
  0 < readout.firstSkyWeightValue /\
    0 < readout.secondSkyWeightValue /\
      readout.firstSkyWeightValue + readout.secondSkyWeightValue = 1 /\
        readout.firstDetectorNoiseVarianceValue = 0 /\
          readout.secondDetectorNoiseVarianceValue = 0

def TwoSkyEstimatorReadout.UnbiasedEnsembleTarget
    (readout : TwoSkyEstimatorReadout) : Prop :=
  readout.ensembleTargetValue =
    readout.firstSkyWeightValue * readout.firstEstimateValue +
      readout.secondSkyWeightValue * readout.secondEstimateValue

def TwoSkyEstimatorReadout.ExactRecoveryOnBothSkies
    (readout : TwoSkyEstimatorReadout) : Prop :=
  readout.firstEstimateValue = readout.ensembleTargetValue /\
    readout.secondEstimateValue = readout.ensembleTargetValue

noncomputable def noiseFreeDistinctSkyEstimates : TwoSkyEstimatorReadout where
  firstSkyWeightValue := 1 / 2
  secondSkyWeightValue := 1 / 2
  firstEstimateValue := 0
  secondEstimateValue := 2
  ensembleTargetValue := 1
  firstDetectorNoiseVarianceValue := 0
  secondDetectorNoiseVarianceValue := 0

theorem noise_free_skies_need_not_identify_ensemble_target :
    noiseFreeDistinctSkyEstimates.NoiseFreePossibleSkies /\
      noiseFreeDistinctSkyEstimates.UnbiasedEnsembleTarget /\
        noiseFreeDistinctSkyEstimates.firstEstimateValue ≠
          noiseFreeDistinctSkyEstimates.secondEstimateValue /\
            ¬noiseFreeDistinctSkyEstimates.ExactRecoveryOnBothSkies := by
  norm_num [TwoSkyEstimatorReadout.NoiseFreePossibleSkies,
    TwoSkyEstimatorReadout.UnbiasedEnsembleTarget,
    TwoSkyEstimatorReadout.ExactRecoveryOnBothSkies,
    noiseFreeDistinctSkyEstimates]

structure ForecastPrecisionReadout where
  conditionalStatisticalUncertaintyValue : Real
  nuisanceInducedShiftValue : Real

def ForecastPrecisionReadout.PositiveConditionalPrecision
    (readout : ForecastPrecisionReadout) : Prop :=
  0 < readout.conditionalStatisticalUncertaintyValue

def ForecastPrecisionReadout.NuisanceSubdominant
    (readout : ForecastPrecisionReadout) : Prop :=
  readout.nuisanceInducedShiftValue ≤
    readout.conditionalStatisticalUncertaintyValue

def nuisanceDominatedForecast : ForecastPrecisionReadout where
  conditionalStatisticalUncertaintyValue := 1
  nuisanceInducedShiftValue := 2

theorem statistical_precision_does_not_exclude_nuisance_dominance :
    nuisanceDominatedForecast.PositiveConditionalPrecision /\
      0 < nuisanceDominatedForecast.nuisanceInducedShiftValue /\
        nuisanceDominatedForecast.conditionalStatisticalUncertaintyValue <
          nuisanceDominatedForecast.nuisanceInducedShiftValue /\
            ¬nuisanceDominatedForecast.NuisanceSubdominant := by
  norm_num [ForecastPrecisionReadout.PositiveConditionalPrecision,
    ForecastPrecisionReadout.NuisanceSubdominant, nuisanceDominatedForecast]

def ExperimentDistinguishes
    (predicted nullValue resolution : ℝ) : Prop :=
  resolution < |predicted - nullValue|

theorem a_consistency_relation_does_not_make_it_distinguishable :
    lowestOrderConsistencyRelation (1 : ℝ) (-(1 / 7)) ∧
      ¬ExperimentDistinguishes (-(1 / 7)) 0 1 := by
  constructor
  · norm_num [lowestOrderConsistencyRelation]
  · norm_num [ExperimentDistinguishes, abs_of_nonpos, div_eq_mul_inv]

end Countermodels

end CMBInferenceFramework

end PhysicsLogic.Papers.Knox1995
