import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PhysicsLogic.Framework.PowerSpectrumSamplingVariance

/-!
# Formal Logic of Scott-Srednicki-White 1993

This module parses the logic of the original paper on sample variance in
small-scale CMB anisotropy experiments. Gaussian moment integrals, angular
correlation calculations, survey-geometry approximations, and numerical
experiment estimates remain explicit proposition-valued hypotheses.

The formalization keeps separate:

* the ensemble prediction from the value on our one realized sky;
* sample variance from instrumental measurement precision;
* the exact Gaussian second-moment integral from its large-area scaling;
* an idealized independent-patch rule from realistic scan strategies;
* squared-temperature uncertainty from the reported temperature-amplitude
  uncertainty;
* calculated conclusions from the authors' qualified interpretive outlook.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ScottSrednickiWhite1993

open PhysicsLogic.Framework
open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u

structure CMBTypes where
  Model : Type u
  Sky : Type u
  Patch : Type u
  Estimate : Type u
  Experiment : Type u
  ScanGeometry : Type u
  CorrelationModel : Type u
  Multipole : Type u
  Direction : Type u

/--
Original author-TeX lines 167-221, equations (3)-(6), as selected
real-valued readouts for one finite CMB patch. The angular integrals and
infinite multipole sum remain imported mathematics; the readout keeps the
printed coefficients and integrands from collapsing into named moment
predicates.
-/
structure GaussianMomentFormulaReadout (Direction : Type u) where
  patchSolidAngleValue : ℝ
  ensembleMeanEstimateValue : ℝ
  zeroLagCorrelationValue : ℝ
  rawSecondMomentValue : ℝ
  sampleVarianceValue : ℝ
  thirdCentralMomentValue : ℝ
  fourPointTemperatureExpectationValueAt : Direction → Direction → ℝ
  twoPointTemperatureExpectationValueAt : Direction → Direction → ℝ
  directionDotProductValue : Direction → Direction → ℝ
  twoPointCorrelationValueAt : ℝ → ℝ
  multipolePowerValueAt : Nat → ℝ
  windowFunctionValueAt : Nat → ℝ → ℝ
  secondAngularIntegralValueAt :
    (Direction → Direction → ℝ) → ℝ
  thirdAngularIntegralValueAt :
    (Direction → Direction → Direction → ℝ) → ℝ

namespace GaussianMomentFormulaReadout

variable {Direction : Type u}

def FormulaDomainAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  Nonempty Direction ∧
    0 < readout.patchSolidAngleValue

/-- Author TeX lines 169-171: `<Delta_A> = C_0`. -/
def MeanZeroLagAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  readout.ensembleMeanEstimateValue = readout.zeroLagCorrelationValue

/--
Author TeX equation (3): the raw four-point temperature expectation is
integrated first, then Gaussianity reduces it to the product of two
self-correlations plus twice the square of the two-point correlation.
-/
def EquationThreeFourthMomentAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  readout.rawSecondMomentValue =
    (1 / readout.patchSolidAngleValue ^ 2) *
      readout.secondAngularIntegralValueAt
        (fun n1 n2 =>
          readout.fourPointTemperatureExpectationValueAt n1 n2) ∧
    readout.rawSecondMomentValue =
      (1 / readout.patchSolidAngleValue ^ 2) *
        readout.secondAngularIntegralValueAt
        (fun n1 n2 =>
          readout.twoPointCorrelationValueAt
              (readout.directionDotProductValue n1 n1) *
            readout.twoPointCorrelationValueAt
              (readout.directionDotProductValue n2 n2) +
              2 *
                readout.twoPointCorrelationValueAt
                    (readout.directionDotProductValue n1 n2) ^ 2)

/--
Author TeX equation (4): sample variance is the second central moment and is
also the `2 / A^2` angular integral of the squared correlation.
-/
def EquationFourSampleVarianceAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  readout.sampleVarianceValue =
      readout.rawSecondMomentValue -
        readout.ensembleMeanEstimateValue ^ 2 ∧
    readout.sampleVarianceValue =
      (2 / readout.patchSolidAngleValue ^ 2) *
        readout.secondAngularIntegralValueAt
          (fun n1 n2 =>
            readout.twoPointCorrelationValueAt
                (readout.directionDotProductValue n1 n2) ^ 2)

/--
Author TeX equation (5): the experiment-convolved correlation function is
first identified with the two-point temperature expectation, then with the
windowed multipole sum beginning at `ell = 2` with the printed
`1 / (4 pi)` normalization.
-/
def EquationFiveCorrelationSeriesAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  ∀ n1 n2 : Direction,
    readout.twoPointCorrelationValueAt
        (readout.directionDotProductValue n1 n2) =
          readout.twoPointTemperatureExpectationValueAt n1 n2 ∧
      readout.twoPointCorrelationValueAt
          (readout.directionDotProductValue n1 n2) =
        (1 / (4 * Real.pi)) *
          (∑' ell : Nat,
            if 2 ≤ ell then
              readout.multipolePowerValueAt ell *
                readout.windowFunctionValueAt ell
                  (readout.directionDotProductValue n1 n2)
            else 0)

/--
Author TeX equation (6): the third central moment is the cyclic three-point
product with the printed `8 / A^3` coefficient.
-/
def EquationSixThirdMomentAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  readout.thirdCentralMomentValue =
    (8 / readout.patchSolidAngleValue ^ 3) *
      readout.thirdAngularIntegralValueAt
        (fun n1 n2 n3 =>
          readout.twoPointCorrelationValueAt
              (readout.directionDotProductValue n1 n2) *
            readout.twoPointCorrelationValueAt
              (readout.directionDotProductValue n2 n3) *
              readout.twoPointCorrelationValueAt
                (readout.directionDotProductValue n3 n1))

def SourceFormulaAt
    (readout : GaussianMomentFormulaReadout Direction) : Prop :=
  readout.FormulaDomainAt ∧
    readout.MeanZeroLagAt ∧
      readout.EquationThreeFourthMomentAt ∧
        readout.EquationFourSampleVarianceAt ∧
          readout.EquationFiveCorrelationSeriesAt ∧
            readout.EquationSixThirdMomentAt

/--
The retained chain rewrites equation (4)'s central moment using the source's
`<Delta_A> = C_0` identification and keeps the separate fourth-moment,
correlation-series, and skewness formulas visible.
-/
theorem equations_three_through_six_retain_variance_and_skewness
    (readout : GaussianMomentFormulaReadout Direction)
    (formulas : readout.SourceFormulaAt) :
    readout.FormulaDomainAt ∧
      readout.MeanZeroLagAt ∧
        readout.sampleVarianceValue =
            readout.rawSecondMomentValue -
              readout.zeroLagCorrelationValue ^ 2 ∧
          readout.EquationThreeFourthMomentAt ∧
            readout.EquationFourSampleVarianceAt ∧
              readout.EquationFiveCorrelationSeriesAt ∧
                readout.EquationSixThirdMomentAt := by
  have variance := formulas.2.2.2.1.1
  rw [formulas.2.1] at variance
  exact
    ⟨formulas.1, formulas.2.1, variance, formulas.2.2.1,
      formulas.2.2.2.1, formulas.2.2.2.2.1,
      formulas.2.2.2.2.2⟩

end GaussianMomentFormulaReadout

/--
Equations (7)-(9) retain the beam-convolved Gaussian autocorrelation, exact
circular-cap integral and its Bessel integrand, and the two distinct limits.
The integral and Bessel evaluation are imported mathematical operations.
-/
structure CircularGaussianVarianceFormulaReadout where
  zeroLagCorrelationValue : Real
  correlationAngleRadians : Real
  capAngleRadians : Real
  capSolidAngleValue : Real
  beamConvolvedCorrelationValueAt : Real -> Real
  unconvolvedCorrelationValueAt : Real -> Real
  modifiedBesselI0ValueAt : Real -> Real
  circularDoubleIntegralValueAt :
    Real -> Real -> (Real -> Real -> Real) -> Real
  exactCircularVarianceValue : Real
  oneMeasurementLimitVarianceValue : Real
  largeAreaApproximateVarianceValue : Real
  fullSkyCosmicVarianceValue : Real

namespace CircularGaussianVarianceFormulaReadout

def FormulaDomainAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  0 < readout.zeroLagCorrelationValue ∧
    0 < readout.correlationAngleRadians ∧
      0 < readout.capAngleRadians ∧
        readout.capAngleRadians ≤ Real.pi ∧
          3 * readout.correlationAngleRadians ≤ readout.capAngleRadians

/-- Original equation (7) applies to the beam-convolved correlation. -/
def EquationSevenConvolvedCorrelationAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  ∀ angle : Real,
    readout.beamConvolvedCorrelationValueAt angle =
      readout.zeroLagCorrelationValue *
        Real.exp ((Real.cos angle - 1) /
          readout.correlationAngleRadians ^ 2)

def BeamConvolutionChangesCorrelationAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  ∃ angle : Real,
    readout.beamConvolvedCorrelationValueAt angle ≠
      readout.unconvolvedCorrelationValueAt angle

def CircularCapAreaAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.capSolidAngleValue =
    2 * Real.pi * (1 - Real.cos readout.capAngleRadians)

/-- Equation (8), including the exact limits and modified-Bessel argument. -/
def EquationEightCircularIntegralAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.exactCircularVarianceValue =
    (2 * readout.zeroLagCorrelationValue ^ 2 /
        (1 - Real.cos readout.capAngleRadians) ^ 2) *
      readout.circularDoubleIntegralValueAt
        (Real.cos readout.capAngleRadians) 1
        (fun c1 c2 =>
          Real.exp
              (2 * (c1 * c2 - 1) /
                readout.correlationAngleRadians ^ 2) *
            readout.modifiedBesselI0ValueAt
              (2 * Real.sqrt (1 - c1 ^ 2) *
                Real.sqrt (1 - c2 ^ 2) /
                  readout.correlationAngleRadians ^ 2))

/-- The one-measurement and large-area branches of equation (9). -/
def EquationNineLimitsAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.oneMeasurementLimitVarianceValue =
      2 * readout.zeroLagCorrelationValue ^ 2 ∧
    readout.largeAreaApproximateVarianceValue =
      (1 / 2) * (4 * Real.pi / readout.capSolidAngleValue) *
        readout.zeroLagCorrelationValue ^ 2 *
          readout.correlationAngleRadians ^ 2

def FullSkyCosmicVarianceAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.fullSkyCosmicVarianceValue =
    (1 / 2) * readout.zeroLagCorrelationValue ^ 2 *
      readout.correlationAngleRadians ^ 2

def SourceFormulaAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationSevenConvolvedCorrelationAt ∧
      readout.BeamConvolutionChangesCorrelationAt ∧
        readout.CircularCapAreaAt ∧
          readout.EquationEightCircularIntegralAt ∧
            readout.EquationNineLimitsAt ∧
              readout.FullSkyCosmicVarianceAt

theorem large_area_limit_is_four_pi_over_area_times_cosmic_variance
    (readout : CircularGaussianVarianceFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.largeAreaApproximateVarianceValue =
      (4 * Real.pi / readout.capSolidAngleValue) *
        readout.fullSkyCosmicVarianceValue := by
  rw [formula.2.2.2.2.2.1.2, formula.2.2.2.2.2.2]
  ring

noncomputable def originalCircularVarianceReadout :
    CircularGaussianVarianceFormulaReadout where
  zeroLagCorrelationValue := 2
  correlationAngleRadians := 1 / 10
  capAngleRadians := Real.pi / 2
  capSolidAngleValue := 2 * Real.pi
  beamConvolvedCorrelationValueAt :=
    fun angle => 2 * Real.exp ((Real.cos angle - 1) / (1 / 10 : Real) ^ 2)
  unconvolvedCorrelationValueAt :=
    fun angle => 2 * Real.exp ((Real.cos angle - 1) / (1 / 20 : Real) ^ 2)
  modifiedBesselI0ValueAt := fun _ => 1
  circularDoubleIntegralValueAt := fun _ _ _ => 401 / 80000
  exactCircularVarianceValue := 401 / 10000
  oneMeasurementLimitVarianceValue := 8
  largeAreaApproximateVarianceValue := 1 / 25
  fullSkyCosmicVarianceValue := 1 / 50

theorem circular_equations_seven_through_nine_are_nonvacuously_realized :
    originalCircularVarianceReadout.SourceFormulaAt := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [FormulaDomainAt, originalCircularVarianceReadout]
    constructor
    · norm_num
    constructor
    · norm_num
    constructor
    · nlinarith
    constructor
    · nlinarith
    · have piAboveThree := Real.pi_gt_three
      norm_num
      nlinarith
  · intro angle
    rfl
  · refine ⟨Real.pi / 2, ?_⟩
    intro equalCorrelations
    change
      2 * Real.exp ((Real.cos (Real.pi / 2) - 1) / (1 / 10 : Real) ^ 2) =
        2 * Real.exp ((Real.cos (Real.pi / 2) - 1) / (1 / 20 : Real) ^ 2)
      at equalCorrelations
    rw [Real.cos_pi_div_two] at equalCorrelations
    norm_num at equalCorrelations
  · norm_num [CircularCapAreaAt, originalCircularVarianceReadout,
      Real.cos_pi_div_two]
  · change (401 / 10000 : Real) =
      (2 * (2 : Real) ^ 2 / (1 - Real.cos (Real.pi / 2)) ^ 2) *
        (401 / 80000)
    rw [Real.cos_pi_div_two]
    norm_num
  · constructor
    · norm_num [EquationNineLimitsAt, originalCircularVarianceReadout]
    · norm_num [EquationNineLimitsAt, originalCircularVarianceReadout,
        piNonzero]
      field_simp
      norm_num
  · change (1 / 50 : Real) =
      (1 / 2 : Real) * (2 : Real) ^ 2 * (1 / 10 : Real) ^ 2
    norm_num

end CircularGaussianVarianceFormulaReadout

/--
Equation (10) keeps the exact linear-scan integral separate from its Gaussian
approximation, the large-scan leading term, and effective solid angle.
-/
structure LinearScanFormulaReadout where
  zeroLagCorrelationValue : Real
  correlationAngleRadians : Real
  scanLengthRadians : Real
  angularCorrelationValueAt : Real -> Real
  errorFunctionValueAt : Real -> Real
  linearDoubleIntegralValueAt :
    Real -> (Real -> Real -> Real) -> Real
  exactScanVarianceValue : Real
  gaussianApproximateVarianceValue : Real
  largeScanLeadingVarianceValue : Real
  effectiveSolidAngleValue : Real
  squaredTemperatureRelativeUncertaintyValue : Real
  linearizedTemperatureAmplitudeRelativeUncertaintyValue : Real
  relativeUncertaintyApproximationToleranceValue : Real

namespace LinearScanFormulaReadout

def FormulaDomainAt (readout : LinearScanFormulaReadout) : Prop :=
  0 < readout.zeroLagCorrelationValue ∧
    0 < readout.correlationAngleRadians ∧
      3 * readout.correlationAngleRadians ≤ readout.scanLengthRadians

/-- The scan integrand uses its own experiment-convolved equation-(7) model. -/
def BeamConvolvedAngularCorrelationAt
    (readout : LinearScanFormulaReadout) : Prop :=
  ∀ angle : Real,
    readout.angularCorrelationValueAt angle =
      readout.zeroLagCorrelationValue *
        Real.exp ((Real.cos angle - 1) /
          readout.correlationAngleRadians ^ 2)

/-- Equation (10), first line, with both `d phi / alpha` factors. -/
def EquationTenExactScanIntegralAt
    (readout : LinearScanFormulaReadout) : Prop :=
  readout.exactScanVarianceValue =
    (2 / readout.scanLengthRadians ^ 2) *
      readout.linearDoubleIntegralValueAt readout.scanLengthRadians
        (fun first second =>
          readout.angularCorrelationValueAt |first - second| ^ 2)

/-- Equation (10), second line, including the erf and exponential terms. -/
def EquationTenGaussianApproximationAt
    (readout : LinearScanFormulaReadout) : Prop :=
  readout.gaussianApproximateVarianceValue =
    2 * readout.zeroLagCorrelationValue ^ 2 *
      (readout.correlationAngleRadians / readout.scanLengthRadians) *
        (Real.sqrt Real.pi *
            readout.errorFunctionValueAt
              (readout.scanLengthRadians / readout.correlationAngleRadians) -
          (readout.correlationAngleRadians / readout.scanLengthRadians) *
            (1 - Real.exp
              (-(readout.scanLengthRadians ^ 2) /
                readout.correlationAngleRadians ^ 2)))

def LargeScanLeadingVarianceAt
    (readout : LinearScanFormulaReadout) : Prop :=
  readout.largeScanLeadingVarianceValue =
    2 * readout.zeroLagCorrelationValue ^ 2 *
      (readout.correlationAngleRadians / readout.scanLengthRadians) *
        Real.sqrt Real.pi

def EffectiveSolidAngleAt
    (readout : LinearScanFormulaReadout) : Prop :=
  readout.effectiveSolidAngleValue =
    Real.sqrt Real.pi * readout.correlationAngleRadians *
      readout.scanLengthRadians

/-- The paper's 25-30 percent conversion is explicitly linearized. -/
def LinearizedAmplitudeUncertaintyAt
    (readout : LinearScanFormulaReadout) : Prop :=
  readout.linearizedTemperatureAmplitudeRelativeUncertaintyValue =
    readout.squaredTemperatureRelativeUncertaintyValue / 2

/-- The quoted 50/60 percent values approximate `sqrt(variance) / C_0`. -/
def ReportedUncertaintyApproximatesCalculatedVarianceAt
    (readout : LinearScanFormulaReadout) : Prop :=
  0 ≤ readout.relativeUncertaintyApproximationToleranceValue ∧
    |readout.squaredTemperatureRelativeUncertaintyValue -
        Real.sqrt readout.largeScanLeadingVarianceValue /
          readout.zeroLagCorrelationValue| ≤
      readout.relativeUncertaintyApproximationToleranceValue

def SourceFormulaAt (readout : LinearScanFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.BeamConvolvedAngularCorrelationAt ∧
      readout.EquationTenExactScanIntegralAt ∧
        readout.EquationTenGaussianApproximationAt ∧
          readout.LargeScanLeadingVarianceAt ∧
            readout.EffectiveSolidAngleAt ∧
              readout.LinearizedAmplitudeUncertaintyAt ∧
                readout.ReportedUncertaintyApproximatesCalculatedVarianceAt

theorem source_scan_formula_retains_exact_and_approximate_equation_ten
    (readout : LinearScanFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.EquationTenExactScanIntegralAt ∧
      readout.EquationTenGaussianApproximationAt ∧
        readout.EffectiveSolidAngleAt ∧
          readout.LinearizedAmplitudeUncertaintyAt ∧
            readout.ReportedUncertaintyApproximatesCalculatedVarianceAt :=
  ⟨formula.2.2.1, formula.2.2.2.1,
    formula.2.2.2.2.2.1, formula.2.2.2.2.2.2⟩

end LinearScanFormulaReadout

/-- The historically selected MAX, SP91/ACME, and COBE numerical inputs. -/
structure HistoricalScanExperimentReadout where
  maxCorrelationAngleDegrees : Real
  maxScanLengthDegrees : Real
  maxSquaredTemperatureRelativeUncertainty : Real
  maxLinearizedTemperatureAmplitudeUncertainty : Real
  sp91CorrelationAngleDegrees : Real
  sp91StripCount : Nat
  sp91StripLengthDegrees : Real
  sp91TotalScanLengthDegrees : Real
  sp91SquaredTemperatureRelativeUncertainty : Real
  sp91LinearizedTemperatureAmplitudeUncertainty : Real
  cobeGalacticCutLatitudeDegrees : Real
  cobeRelativeAmplitudeErrorIncrease : Real

namespace HistoricalScanExperimentReadout

def MAXSourceValuesAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.maxCorrelationAngleDegrees = (1 / 2 : Real) ∧
    readout.maxScanLengthDegrees = 6 ∧
      readout.maxSquaredTemperatureRelativeUncertainty = (1 / 2 : Real) ∧
        readout.maxLinearizedTemperatureAmplitudeUncertainty =
          readout.maxSquaredTemperatureRelativeUncertainty / 2

def SP91SourceValuesAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.sp91CorrelationAngleDegrees = 2 ∧
    readout.sp91StripCount = 9 ∧
      readout.sp91StripLengthDegrees = (21 / 10 : Real) ∧
        readout.sp91TotalScanLengthDegrees =
            (readout.sp91StripCount : Real) *
              readout.sp91StripLengthDegrees ∧
          readout.sp91SquaredTemperatureRelativeUncertainty =
              (3 / 5 : Real) ∧
            readout.sp91LinearizedTemperatureAmplitudeUncertainty =
              readout.sp91SquaredTemperatureRelativeUncertainty / 2

def COBECutSourceValuesAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.cobeGalacticCutLatitudeDegrees = 20 ∧
    readout.cobeRelativeAmplitudeErrorIncrease = (23 / 100 : Real)

def SourceValuesAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.MAXSourceValuesAt ∧
    readout.SP91SourceValuesAt ∧
      readout.COBECutSourceValuesAt

theorem max_and_sp91_amplitude_errors_are_one_quarter_and_three_tenths
    (readout : HistoricalScanExperimentReadout)
    (values : readout.SourceValuesAt) :
    readout.maxLinearizedTemperatureAmplitudeUncertainty =
        (1 / 4 : Real) ∧
      readout.sp91LinearizedTemperatureAmplitudeUncertainty =
        (3 / 10 : Real) := by
  constructor
  · rw [values.1.2.2.2, values.1.2.2.1]
    norm_num
  · rw [values.2.1.2.2.2.2.2, values.2.1.2.2.2.2.1]
    norm_num

theorem sp91_combines_nine_strips_into_eighteen_point_nine_degrees
    (readout : HistoricalScanExperimentReadout)
    (values : readout.SourceValuesAt) :
    readout.sp91TotalScanLengthDegrees = (189 / 10 : Real) := by
  rw [values.2.1.2.2.2.1, values.2.1.2.1,
    values.2.1.2.2.1]
  norm_num

noncomputable def originalHistoricalScanExperimentReadout :
    HistoricalScanExperimentReadout where
  maxCorrelationAngleDegrees := 1 / 2
  maxScanLengthDegrees := 6
  maxSquaredTemperatureRelativeUncertainty := 1 / 2
  maxLinearizedTemperatureAmplitudeUncertainty := 1 / 4
  sp91CorrelationAngleDegrees := 2
  sp91StripCount := 9
  sp91StripLengthDegrees := 21 / 10
  sp91TotalScanLengthDegrees := 189 / 10
  sp91SquaredTemperatureRelativeUncertainty := 3 / 5
  sp91LinearizedTemperatureAmplitudeUncertainty := 3 / 10
  cobeGalacticCutLatitudeDegrees := 20
  cobeRelativeAmplitudeErrorIncrease := 23 / 100

theorem original_experimental_scan_values_are_nonvacuously_realized :
    originalHistoricalScanExperimentReadout.SourceValuesAt := by
  norm_num [SourceValuesAt, MAXSourceValuesAt, SP91SourceValuesAt,
    COBECutSourceValuesAt, originalHistoricalScanExperimentReadout]

end HistoricalScanExperimentReadout

/-- The paper-local stochastic route used for the shared variance result. -/
inductive ScottSrednickiWhiteSamplingVarianceDerivation where
  | gaussianFourthMomentFinitePatchVariance
deriving DecidableEq, Repr

noncomputable def maxSquaredTemperatureRelativeUncertainty : ℝ := 1 / 2

noncomputable def sp91SquaredTemperatureRelativeUncertainty : ℝ := 3 / 5

noncomputable def temperaturePredictionRelativeUncertaintyLower : ℝ := 1 / 4

noncomputable def temperaturePredictionRelativeUncertaintyUpper : ℝ := 3 / 10

/--
Paper-local CMB data and proposition-valued physical relations. Imported
calculations expose their exact logical outputs but are not stored as proofs.
-/
structure SampleVarianceFramework (T : CMBTypes) where
  selectedModel : T.Model
  observedSky : T.Sky
  selectedPatch : T.Patch
  selectedExperiment : T.Experiment
  maxExperiment : T.Experiment
  sp91Experiment : T.Experiment
  selectedGeometry : T.ScanGeometry
  selectedCorrelationModel : T.CorrelationModel
  selectedMultipole : T.Multipole
  skyMeasurableSpace : MeasurableSpace T.Sky
  directionMeasurableSpace : MeasurableSpace T.Direction
  measuredPatchField : @QuadraticFieldSampling.Readout T.Sky T.Direction
    skyMeasurableSpace directionMeasurableSpace
  estimateValue : T.Estimate → Real
  gaussianMomentFormulaReadout : GaussianMomentFormulaReadout T.Direction
  circularVarianceFormulaReadout : CircularGaussianVarianceFormulaReadout
  linearScanFormulaReadoutAt : T.Experiment -> LinearScanFormulaReadout
  historicalScanExperimentReadout : HistoricalScanExperimentReadout
  gaussianMomentFormulaRepresentsAt :
    GaussianMomentFormulaReadout T.Direction →
      T.Model → T.Experiment → T.Patch → Prop
  circularVarianceFormulaRepresentsAt :
    CircularGaussianVarianceFormulaReadout -> T.Model ->
      T.Experiment -> T.Patch -> T.CorrelationModel -> T.ScanGeometry -> Prop
  linearScanFormulaRepresentsAt :
    LinearScanFormulaReadout -> T.Model -> T.Experiment ->
      T.CorrelationModel -> T.ScanGeometry -> Prop
  historicalScanExperimentsRepresentAt :
    HistoricalScanExperimentReadout -> T.Model ->
      T.Experiment -> T.Experiment -> Prop

  possibleSky : T.Sky → T.Model → Prop
  patchAccessibleOn : T.Patch → T.Sky → Prop
  estimateOn : T.Sky → T.Patch → T.Estimate
  ensemblePrediction : T.Model → T.Patch → T.Estimate
  isObservedSky : T.Sky → Prop
  instrumentalNoiseExcludedAt : T.Sky → T.Patch → Prop

  finiteSkyCoverage : T.Experiment → T.Patch → Prop
  zeroLagCorrelationEstimator :
    T.Estimate → T.Experiment → T.Patch → Prop
  beamAndChoppingIncludedIn : T.Estimate → T.Experiment → Prop
  theoryPredictsDistributionFor :
    T.Model → T.Experiment → T.Estimate → Prop
  theoryDoesNotPredictRealizedValueFor :
    T.Model → T.Experiment → T.Estimate → Prop
  sampleVarianceIndependentOfMeasurementPrecisionIn :
    T.Experiment → T.Patch → Prop

  gaussianPrimordialFluctuations : T.Model → Prop
  thirdMomentCalculatedIn : T.Experiment → T.Patch → Prop
  estimatorDistributionPositivelySkewedIn :
    T.Experiment → T.Patch → Prop

  circularRegionGeometry : T.ScanGeometry → Prop
  geometryUsedBy : T.ScanGeometry → T.Experiment → Prop
  gaussianAutocorrelationModel : T.CorrelationModel → Prop
  correlationModelUsedBy :
    T.CorrelationModel → T.Experiment → Prop
  smallCorrelationAngleIn :
    T.CorrelationModel → T.Experiment → Prop
  patchSpansSeveralCorrelationLengths :
    T.Patch → T.CorrelationModel → Prop
  exactCircularVarianceIntegralCalculatedIn :
    T.Experiment → T.Patch → Prop
  oneMeasurementVarianceLimitRecoveredIn :
    T.Experiment → Prop
  inverseAreaVarianceScalingObtainedIn :
    T.Experiment → T.Patch → Prop
  sampleVarianceEnhancedByFourPiOverAreaIn :
    T.Experiment → T.Patch → Prop
  moreSkyReducesSamplingVarianceIn :
    T.Experiment → Prop

  idealizedSingleMultipoleExperiment :
    T.Experiment → T.Multipole → Prop
  harrisonZeldovichSpectrumIn : T.Model → Prop
  independentPatchApproximationIn :
    T.Experiment → T.Patch → Prop
  patchCountScalingCalculatedIn :
    T.Experiment → T.Multipole → Prop
  coverageAtLeastMultipolePatchCountRequiredIn :
    T.Experiment → T.Multipole → Prop

  linearScanGeometry : T.ScanGeometry → Prop
  scanGeometryUsedBy : T.ScanGeometry → T.Experiment → Prop
  effectiveSolidAngleCalculatedIn : T.Experiment → Prop
  squaredTemperatureRelativeUncertainty :
    T.Experiment → ℝ → Prop
  uncertaintyDependsOnCosmologicalModel :
    T.Experiment → T.Model → Prop
  temperaturePredictionRelativeUncertaintyBetween :
    T.Experiment → ℝ → ℝ → Prop

  incompleteCoverageSeriousForCurrentExperiments : T.Model → Prop
  bayesianAndMonteCarloAnalysesAccountForSampleVariance : T.Model → Prop
  sampleVarianceMayHelpReconcileReportedResults : T.Model → Prop
  approachMakesTheoryExperimentComparisonMoreTransparent : T.Model → Prop
  approachMayAidFutureExperimentDesign : T.Model → Prop

namespace SampleVarianceFramework

variable {T : CMBTypes}

/-- The measured field includes the experiment's beam and chopping. The
support statement identifies the ensemble with possible accessible skies. -/
def MeasuredPatchObservationAt (framework : SampleVarianceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  framework.measuredPatchField.gain = 1 ∧
    framework.measuredPatchField.noisePower = 0 ∧
    framework.gaussianMomentFormulaReadout.patchSolidAngleValue =
      framework.measuredPatchField.observationMass ∧
    (∀ sky, framework.estimateValue (framework.estimateOn sky framework.selectedPatch) =
      framework.measuredPatchField.estimator sky) ∧
    framework.estimateValue
      (framework.ensemblePrediction framework.selectedModel framework.selectedPatch) =
      framework.gaussianMomentFormulaReadout.zeroLagCorrelationValue ∧
    (∀ᵐ sky ∂framework.measuredPatchField.ensembleMeasure,
      framework.possibleSky sky framework.selectedModel ∧
        framework.patchAccessibleOn framework.selectedPatch sky)

/-- The printed moment and angular-integral readouts refer to this one
measured field and ensemble; they are not independently assigned moments. -/
def MeasuredPatchMomentReadoutAt (framework : SampleVarianceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  framework.gaussianMomentFormulaReadout.ensembleMeanEstimateValue =
      (∫ sky, framework.measuredPatchField.estimator sky
        ∂framework.measuredPatchField.ensembleMeasure) ∧
    framework.gaussianMomentFormulaReadout.rawSecondMomentValue =
      (∫ sky, framework.measuredPatchField.estimator sky ^ 2
        ∂framework.measuredPatchField.ensembleMeasure) ∧
    framework.gaussianMomentFormulaReadout.sampleVarianceValue =
      variance framework.measuredPatchField.estimator framework.measuredPatchField.ensembleMeasure ∧
    (∀ first second,
      framework.gaussianMomentFormulaReadout.fourPointTemperatureExpectationValueAt first second =
        framework.measuredPatchField.rawFourthMoment first second) ∧
    (∀ first second,
      framework.gaussianMomentFormulaReadout.twoPointTemperatureExpectationValueAt first second =
        framework.measuredPatchField.correlation first second) ∧
    (∀ first second, framework.gaussianMomentFormulaReadout.twoPointCorrelationValueAt
      (framework.gaussianMomentFormulaReadout.directionDotProductValue first second) =
        framework.measuredPatchField.correlation first second) ∧
    (∀ direction, framework.measuredPatchField.correlation direction direction =
      framework.gaussianMomentFormulaReadout.zeroLagCorrelationValue) ∧
    (∀ integrand : T.Direction → T.Direction → Real,
      framework.gaussianMomentFormulaReadout.secondAngularIntegralValueAt integrand =
        ∫ pair : T.Direction × T.Direction, integrand pair.1 pair.2
          ∂framework.measuredPatchField.observationMeasure.prod
            framework.measuredPatchField.observationMeasure)

def estimatorUnbiasedIn (framework : SampleVarianceFramework T)
    (experiment : T.Experiment) (patch : T.Patch) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  experiment = framework.selectedExperiment ∧ patch = framework.selectedPatch ∧
    (∫ sky, framework.measuredPatchField.estimator sky
      ∂framework.measuredPatchField.ensembleMeasure) =
      framework.estimateValue
        (framework.ensemblePrediction framework.selectedModel framework.selectedPatch)

def gaussianFourthMomentCalculatedIn (framework : SampleVarianceFramework T)
    (experiment : T.Experiment) (patch : T.Patch) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  experiment = framework.selectedExperiment ∧ patch = framework.selectedPatch ∧
    framework.measuredPatchField.WickFourthMoments ∧
      framework.gaussianMomentFormulaReadout.EquationThreeFourthMomentAt

def sampleVarianceIntegralCalculatedIn (framework : SampleVarianceFramework T)
    (experiment : T.Experiment) (patch : T.Patch) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  experiment = framework.selectedExperiment ∧ patch = framework.selectedPatch ∧
    framework.gaussianMomentFormulaReadout.sampleVarianceValue =
      variance framework.measuredPatchField.estimator framework.measuredPatchField.ensembleMeasure ∧
    framework.gaussianMomentFormulaReadout.EquationFourSampleVarianceAt

def positiveSamplingVarianceIn (framework : SampleVarianceFramework T)
    (experiment : T.Experiment) (patch : T.Patch) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  experiment = framework.selectedExperiment ∧ patch = framework.selectedPatch ∧
    0 < variance framework.measuredPatchField.estimator framework.measuredPatchField.ensembleMeasure

def SingleRealizationSetup
    (framework : SampleVarianceFramework T) : Prop :=
  framework.isObservedSky framework.observedSky ∧
    framework.possibleSky
        framework.observedSky framework.selectedModel ∧
      framework.patchAccessibleOn
          framework.selectedPatch framework.observedSky ∧
        framework.finiteSkyCoverage
            framework.selectedExperiment framework.selectedPatch ∧
          framework.zeroLagCorrelationEstimator
              (framework.estimateOn
                framework.observedSky framework.selectedPatch)
              framework.selectedExperiment framework.selectedPatch ∧
            framework.beamAndChoppingIncludedIn
                (framework.estimateOn
                  framework.observedSky framework.selectedPatch)
                framework.selectedExperiment ∧
              framework.theoryPredictsDistributionFor
                  framework.selectedModel framework.selectedExperiment
                    (framework.ensemblePrediction
                      framework.selectedModel framework.selectedPatch) ∧
                framework.theoryDoesNotPredictRealizedValueFor
                    framework.selectedModel framework.selectedExperiment
                      (framework.estimateOn
                        framework.observedSky framework.selectedPatch) ∧
                  framework.instrumentalNoiseExcludedAt
                    framework.observedSky framework.selectedPatch

theorem single_realization_setup_distinguishes_ensemble_from_realized_value
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup) :
    framework.theoryPredictsDistributionFor
        framework.selectedModel framework.selectedExperiment
          (framework.ensemblePrediction
            framework.selectedModel framework.selectedPatch) ∧
      framework.theoryDoesNotPredictRealizedValueFor
        framework.selectedModel framework.selectedExperiment
          (framework.estimateOn
            framework.observedSky framework.selectedPatch) :=
  ⟨setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2.1⟩

/--
The author-TeX equations-(3)-(6) readout is attached to the selected
cosmological model, finite-patch experiment, and patch. The formula remains
Scott-Srednicki-White-local and is not exported through the shared
sampling-variance adapter.
-/
def EquationsThreeThroughSixGaussianMomentFormulaAt
    (framework : SampleVarianceFramework T) : Prop :=
  framework.gaussianMomentFormulaRepresentsAt
      framework.gaussianMomentFormulaReadout framework.selectedModel
        framework.selectedExperiment framework.selectedPatch ∧
    framework.gaussianMomentFormulaReadout.SourceFormulaAt

/-- Author TeX lines 160-171: the estimator is the measured temperature
square averaged over the patch, with no detector-noise term in this route. -/
theorem measured_patch_estimator_is_normalized_field_power
    (framework : SampleVarianceFramework T)
    (observation : framework.MeasuredPatchObservationAt) :
    letI := framework.skyMeasurableSpace
    letI := framework.directionMeasurableSpace
    framework.measuredPatchField.estimator = framework.measuredPatchField.power := by
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  funext sky
  simp [QuadraticFieldSampling.Readout.estimator, observation.1, observation.2.1]

theorem measured_patch_field_derives_mean_zero_lag
    (framework : SampleVarianceFramework T)
    (observation : framework.MeasuredPatchObservationAt)
    (moments : framework.MeasuredPatchMomentReadoutAt)
    (regular : @QuadraticFieldSampling.Readout.Regular T.Sky T.Direction
      framework.skyMeasurableSpace framework.directionMeasurableSpace framework.measuredPatchField) :
    framework.gaussianMomentFormulaReadout.MeanZeroLagAt := by
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  change framework.gaussianMomentFormulaReadout.ensembleMeanEstimateValue = _
  rw [moments.1]
  have mean := framework.measuredPatchField.uniform_diagonal_correlation_determines_estimator_mean
    regular framework.gaussianMomentFormulaReadout.zeroLagCorrelationValue moments.2.2.2.2.2.2.1
  simpa only [observation.1, observation.2.1, sub_zero, one_mul] using mean

/-- Equations (3)-(4) are derived from the same field's actual moments.
Only the Wick reduction, not the estimator's variance, is a Gaussian input. -/
theorem measured_patch_wick_reduction_derives_equations_three_and_four
    (framework : SampleVarianceFramework T)
    (observation : framework.MeasuredPatchObservationAt)
    (moments : framework.MeasuredPatchMomentReadoutAt)
    (regular : @QuadraticFieldSampling.Readout.Regular T.Sky T.Direction
      framework.skyMeasurableSpace framework.directionMeasurableSpace framework.measuredPatchField)
    (wick : @QuadraticFieldSampling.Readout.WickFourthMoments T.Sky T.Direction
      framework.skyMeasurableSpace framework.directionMeasurableSpace framework.measuredPatchField) :
    framework.gaussianMomentFormulaReadout.EquationThreeFourthMomentAt ∧
      framework.gaussianMomentFormulaReadout.EquationFourSampleVarianceAt := by
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  letI := regular.1
  obtain ⟨meanValue, secondValue, varianceValue, fourthReadout, _twoPointReadout,
    correlationReadout, _diagonal, angularIntegral⟩ := moments
  have actualSecond : framework.gaussianMomentFormulaReadout.rawSecondMomentValue =
      (1 / framework.measuredPatchField.observationMass ^ 2) *
        (∫ pair : T.Direction × T.Direction,
          framework.measuredPatchField.rawFourthMoment pair.1 pair.2
          ∂framework.measuredPatchField.observationMeasure.prod
            framework.measuredPatchField.observationMeasure) := by
    rw [secondValue, framework.measured_patch_estimator_is_normalized_field_power observation]
    exact framework.measuredPatchField.power_second_moment_is_integrated_fourth_moment regular
  have rawAngular :
      (∫ pair : T.Direction × T.Direction,
        framework.measuredPatchField.rawFourthMoment pair.1 pair.2
        ∂framework.measuredPatchField.observationMeasure.prod
          framework.measuredPatchField.observationMeasure) =
      framework.gaussianMomentFormulaReadout.secondAngularIntegralValueAt
        (fun first second =>
          framework.gaussianMomentFormulaReadout.fourPointTemperatureExpectationValueAt
            first second) := by
    simp only [angularIntegral, fourthReadout]
  have wickAngular :
      (∫ pair : T.Direction × T.Direction,
        framework.measuredPatchField.rawFourthMoment pair.1 pair.2
        ∂framework.measuredPatchField.observationMeasure.prod
          framework.measuredPatchField.observationMeasure) =
      framework.gaussianMomentFormulaReadout.secondAngularIntegralValueAt
        (fun first second =>
          framework.gaussianMomentFormulaReadout.twoPointCorrelationValueAt
              (framework.gaussianMomentFormulaReadout.directionDotProductValue first first) *
            framework.gaussianMomentFormulaReadout.twoPointCorrelationValueAt
              (framework.gaussianMomentFormulaReadout.directionDotProductValue second second) +
            2 * framework.gaussianMomentFormulaReadout.twoPointCorrelationValueAt
              (framework.gaussianMomentFormulaReadout.directionDotProductValue first second) ^ 2) := by
    simp only [angularIntegral, correlationReadout]
    exact integral_congr_ae wick
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change framework.gaussianMomentFormulaReadout.rawSecondMomentValue = _
    rw [observation.2.2.1]
    exact actualSecond.trans (congrArg
      (fun value => (1 / framework.measuredPatchField.observationMass ^ 2) * value) rawAngular)
  · rw [observation.2.2.1]
    exact actualSecond.trans (congrArg
      (fun value => (1 / framework.measuredPatchField.observationMass ^ 2) * value) wickAngular)
  · rw [varianceValue, secondValue, meanValue]
    exact variance_eq_sub (framework.measuredPatchField.estimator_memLp regular)
  · rw [varianceValue]
    simpa only [observation.1, observation.2.2.1, one_pow, mul_one,
      angularIntegral, correlationReadout, QuadraticFieldSampling.Readout.correlationSquaredMass]
      using framework.measuredPatchField.wick_variance_is_the_squared_correlation_integral
        regular wick

def GaussianMomentOutputs
    (framework : SampleVarianceFramework T) : Prop :=
  framework.estimatorUnbiasedIn
          framework.selectedExperiment framework.selectedPatch ∧
        framework.gaussianFourthMomentCalculatedIn
            framework.selectedExperiment framework.selectedPatch ∧
          framework.sampleVarianceIntegralCalculatedIn
              framework.selectedExperiment framework.selectedPatch ∧
            framework.positiveSamplingVarianceIn
                framework.selectedExperiment framework.selectedPatch ∧
              framework.thirdMomentCalculatedIn
                  framework.selectedExperiment framework.selectedPatch ∧
              framework.estimatorDistributionPositivelySkewedIn
                    framework.selectedExperiment framework.selectedPatch ∧
                  (∃ first second,
                      framework.possibleSky
                          first framework.selectedModel ∧
                        framework.possibleSky
                            second framework.selectedModel ∧
                          framework.patchAccessibleOn
                              framework.selectedPatch first ∧
                            framework.patchAccessibleOn
                                framework.selectedPatch second ∧
                              framework.estimateOn
                                  first framework.selectedPatch ≠
                              framework.estimateOn
                                  second framework.selectedPatch) ∧
                    framework.EquationsThreeThroughSixGaussianMomentFormulaAt

/-- Source inputs before the estimator calculation: an actual observed field,
its readout identifications, convergence, and Wick fourth moments. The
multipole expansion and sixth-moment/skewness route remain separate inputs. -/
def GaussianMomentCalculation
    (framework : SampleVarianceFramework T) : Prop :=
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  framework.SingleRealizationSetup →
    framework.gaussianPrimordialFluctuations framework.selectedModel →
      framework.MeasuredPatchObservationAt ∧
        framework.MeasuredPatchMomentReadoutAt ∧
        framework.measuredPatchField.NonvacuousQuadraticSampling ∧
        framework.gaussianMomentFormulaRepresentsAt
          framework.gaussianMomentFormulaReadout framework.selectedModel
            framework.selectedExperiment framework.selectedPatch ∧
        framework.gaussianMomentFormulaReadout.EquationFiveCorrelationSeriesAt ∧
        framework.gaussianMomentFormulaReadout.EquationSixThirdMomentAt ∧
        framework.thirdMomentCalculatedIn framework.selectedExperiment framework.selectedPatch ∧
        framework.estimatorDistributionPositivelySkewedIn
          framework.selectedExperiment framework.selectedPatch

/-- The source route now calculates equations (3)-(4) and physical sampling
variation; it does not receive those desired conclusions as input fields. -/
theorem gaussian_field_calculation_derives_moment_outputs
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian : framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    framework.GaussianMomentOutputs := by
  letI := framework.skyMeasurableSpace
  letI := framework.directionMeasurableSpace
  obtain ⟨observation, moments, nonvacuous, represents, series, thirdFormula,
    thirdMoment, skewed⟩ := calculation setup gaussian
  have mean := framework.measured_patch_field_derives_mean_zero_lag observation moments nonvacuous.1
  obtain ⟨fourth, varianceFormula⟩ :=
    framework.measured_patch_wick_reduction_derives_equations_three_and_four
      observation moments nonvacuous.1 nonvacuous.2.2.1
  have positive := framework.measuredPatchField.nonvacuous_quadratic_sampling_has_positive_variance
    nonvacuous
  obtain ⟨first, second, firstPossible, secondPossible, unequal⟩ :=
    framework.measuredPatchField.nonvacuous_quadratic_sampling_gives_distinct_supported_samples
      nonvacuous (fun sky => framework.possibleSky sky framework.selectedModel ∧
        framework.patchAccessibleOn framework.selectedPatch sky) observation.2.2.2.2.2
  have different : framework.estimateOn first framework.selectedPatch ≠
      framework.estimateOn second framework.selectedPatch := by
    intro sameEstimate
    apply unequal
    rw [← observation.2.2.2.1 first, ← observation.2.2.2.1 second, sameEstimate]
  have domain : framework.gaussianMomentFormulaReadout.FormulaDomainAt := by
    refine ⟨framework.measuredPatchField.positive_observation_mass_has_an_index
      nonvacuous.1.2.2.1, ?_⟩
    rw [observation.2.2.1]
    exact nonvacuous.1.2.2.1
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, nonvacuous.2.2.1, fourth⟩,
    ⟨rfl, rfl, moments.2.2.1, varianceFormula⟩, ⟨rfl, rfl, positive⟩, thirdMoment, skewed,
    ⟨first, second, firstPossible.1, secondPossible.1,
      firstPossible.2, secondPossible.2, different⟩,
    represents, domain, mean, fourth, varianceFormula, series, thirdFormula⟩
  exact (moments.1.symm.trans mean).trans observation.2.2.2.2.1.symm

/-!
Original TeX lines 149-221: one observed finite patch, Gaussian primordial
fluctuations, the fourth-moment reduction, and the resulting positive
second central moment. The relation contains no assembled shared endpoint.
-/
def scottSrednickiWhiteSamplingVarianceDerivationObtains
    (framework : SampleVarianceFramework T) :
    ScottSrednickiWhiteSamplingVarianceDerivation → Prop
  | .gaussianFourthMomentFinitePatchVariance =>
      framework.SingleRealizationSetup ∧
        framework.gaussianPrimordialFluctuations framework.selectedModel ∧
          framework.GaussianMomentCalculation

def GenericSampleVarianceConclusion
    (framework : SampleVarianceFramework T) : Prop :=
  framework.estimatorUnbiasedIn
      framework.selectedExperiment framework.selectedPatch ∧
    framework.sampleVarianceIntegralCalculatedIn
        framework.selectedExperiment framework.selectedPatch ∧
      framework.positiveSamplingVarianceIn
          framework.selectedExperiment framework.selectedPatch ∧
        framework.sampleVarianceIndependentOfMeasurementPrecisionIn
          framework.selectedExperiment framework.selectedPatch ∧
          framework.estimatorDistributionPositivelySkewedIn
            framework.selectedExperiment framework.selectedPatch

def SampleVarianceConclusion
    (framework : SampleVarianceFramework T) : Prop :=
  framework.GenericSampleVarianceConclusion ∧
    framework.EquationsThreeThroughSixGaussianMomentFormulaAt

theorem gaussian_moment_calculation_establishes_sample_variance
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation)
    (precisionIndependence :
      framework.sampleVarianceIndependentOfMeasurementPrecisionIn
        framework.selectedExperiment framework.selectedPatch) :
    framework.SampleVarianceConclusion := by
  have result := framework.gaussian_field_calculation_derives_moment_outputs setup gaussian calculation
  exact
    ⟨⟨result.1, result.2.2.1, result.2.2.2.1,
        precisionIndependence, result.2.2.2.2.2.1⟩,
      result.2.2.2.2.2.2.2⟩

/--
The source-map sample-variance result keeps the literal equations-(3)-(6)
package beside the generic unbiased/positive/skewed estimator conclusion.
-/
theorem sample_variance_conclusion_retains_equations_three_through_six
    (framework : SampleVarianceFramework T)
    (result : framework.SampleVarianceConclusion) :
    framework.EquationsThreeThroughSixGaussianMomentFormulaAt :=
  result.2

def toPowerSpectrumSamplingVarianceContext
    (framework : SampleVarianceFramework T) :
    PowerSpectrumSamplingVarianceContext
      T.Model T.Sky T.Patch T.Estimate T.Experiment where
  selectedEnsembleModel := framework.selectedModel
  selectedRealization := framework.observedSky
  selectedObservable := framework.selectedPatch
  selectedExperiment := framework.selectedExperiment
  possibleRealization := fun sky model =>
    model = framework.selectedModel ∧ framework.possibleSky sky model
  observableAccessibleOn := fun patch sky =>
    patch = framework.selectedPatch ∧ framework.patchAccessibleOn patch sky
  estimateFrom := framework.estimateOn
  ensembleTarget := framework.ensemblePrediction
  observedRealization := fun sky =>
    sky = framework.observedSky ∧ framework.isObservedSky sky
  instrumentalNoiseExcludedAt := fun sky patch =>
    sky = framework.observedSky ∧
      patch = framework.selectedPatch ∧
        framework.instrumentalNoiseExcludedAt sky patch
  estimatorUnbiasedIn := fun experiment patch =>
    experiment = framework.selectedExperiment ∧
      patch = framework.selectedPatch ∧
        framework.estimatorUnbiasedIn experiment patch
  estimatorLawCalculatedIn := fun experiment patch =>
    experiment = framework.selectedExperiment ∧
      patch = framework.selectedPatch ∧
        framework.gaussianFourthMomentCalculatedIn experiment patch
  estimatorVarianceCalculatedIn := fun experiment patch =>
    experiment = framework.selectedExperiment ∧
      patch = framework.selectedPatch ∧
        framework.sampleVarianceIntegralCalculatedIn experiment patch
  positiveSamplingVarianceIn := fun experiment patch =>
    experiment = framework.selectedExperiment ∧
      patch = framework.selectedPatch ∧
        framework.positiveSamplingVarianceIn experiment patch

def samplingVarianceModel
    (framework : SampleVarianceFramework T) :
    PowerSpectrumSamplingVarianceCalculationModel
      T.Model T.Sky T.Patch T.Estimate T.Experiment :=
  framework.toPowerSpectrumSamplingVarianceContext.selectedCalculation

theorem sampling_variance_model_retains_exact_paper_semantics
    (framework : SampleVarianceFramework T) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        framework.samplingVarianceModel :=
  rfl

/-- Equations (3)-(4) interpreted as moments of an actual sky ensemble. The
physical-support and target-value links remain explicit rather than following
from the names of the source readout fields. -/
def ActualGaussianEstimatorMomentsAt [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real) : Prop :=
  framework.samplingVarianceModel.ActualEstimatorMomentsAt measure valueOf
      framework.gaussianMomentFormulaReadout.ensembleMeanEstimateValue
      framework.gaussianMomentFormulaReadout.rawSecondMomentValue ∧
    framework.samplingVarianceModel.EstimatorMeasureSupportedAt measure ∧
      valueOf (framework.ensemblePrediction framework.selectedModel framework.selectedPatch) =
        framework.gaussianMomentFormulaReadout.zeroLagCorrelationValue

def PositiveSquaredCorrelationIntegralAt
    (framework : SampleVarianceFramework T) : Prop :=
  0 < framework.gaussianMomentFormulaReadout.secondAngularIntegralValueAt
    (fun first second =>
      framework.gaussianMomentFormulaReadout.twoPointCorrelationValueAt
        (framework.gaussianMomentFormulaReadout.directionDotProductValue first second) ^ 2)

theorem actual_gaussian_moments_realize_equation_four_variance
    [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (formulas : framework.EquationsThreeThroughSixGaussianMomentFormulaAt)
    (actual : framework.ActualGaussianEstimatorMomentsAt measure valueOf) :
    ProbabilityTheory.variance (framework.samplingVarianceModel.realEstimator valueOf) measure =
      framework.gaussianMomentFormulaReadout.sampleVarianceValue := by
  exact (framework.samplingVarianceModel.actual_moments_determine_sampling_variance
    measure valueOf _ _ actual.1).trans formulas.2.2.2.2.1.1.symm

theorem actual_gaussian_moments_realize_unbiased_ensemble_target
    [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (formulas : framework.EquationsThreeThroughSixGaussianMomentFormulaAt)
    (actual : framework.ActualGaussianEstimatorMomentsAt measure valueOf) :
    (∫ sky, framework.samplingVarianceModel.realEstimator valueOf sky ∂measure) =
      valueOf (framework.ensemblePrediction framework.selectedModel framework.selectedPatch) :=
  actual.1.2.2.1.symm.trans (formulas.2.2.1.trans actual.2.2.symm)

theorem positive_squared_correlation_integral_gives_positive_sample_variance
    (framework : SampleVarianceFramework T)
    (formulas : framework.EquationsThreeThroughSixGaussianMomentFormulaAt)
    (positive : framework.PositiveSquaredCorrelationIntegralAt) :
    0 < framework.gaussianMomentFormulaReadout.sampleVarianceValue := by
  rw [formulas.2.2.2.2.1.2]
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos formulas.2.1.2)) positive

theorem actual_gaussian_moments_give_distinct_possible_sky_estimates
    [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (formulas : framework.EquationsThreeThroughSixGaussianMomentFormulaAt)
    (actual : framework.ActualGaussianEstimatorMomentsAt measure valueOf)
    (positive : framework.PositiveSquaredCorrelationIntegralAt) :
    framework.samplingVarianceModel.DistinctPossibleEstimates := by
  apply framework.samplingVarianceModel.actual_positive_variance_gives_distinct_possible_estimates
    measure valueOf actual.1.1 actual.2.1
  rw [framework.actual_gaussian_moments_realize_equation_four_variance
    measure valueOf formulas actual]
  exact framework.positive_squared_correlation_integral_gives_positive_sample_variance
    formulas positive

def toPowerSpectrumSamplingVarianceInterpretation
    (framework : SampleVarianceFramework T) :
    PowerSpectrumSamplingVarianceInterpretation
      T.Model T.Sky T.Model T.Sky T.Patch T.Estimate T.Experiment where
  theoryUsesSamplingVarianceModel := fun theory calculation =>
    theory = framework.selectedModel ∧
      calculation = framework.samplingVarianceModel ∧
        framework.finiteSkyCoverage
          framework.selectedExperiment framework.selectedPatch ∧
          framework.zeroLagCorrelationEstimator
            (framework.estimateOn
              framework.observedSky framework.selectedPatch)
            framework.selectedExperiment framework.selectedPatch ∧
            framework.beamAndChoppingIncludedIn
              (framework.estimateOn
                framework.observedSky framework.selectedPatch)
              framework.selectedExperiment ∧
              framework.theoryPredictsDistributionFor
                theory framework.selectedExperiment
                  (framework.ensemblePrediction
                    theory framework.selectedPatch) ∧
                framework.theoryDoesNotPredictRealizedValueFor
                  theory framework.selectedExperiment
                    (framework.estimateOn
                      framework.observedSky framework.selectedPatch) ∧
                  framework.gaussianPrimordialFluctuations theory
  samplingVarianceModelRepresentsWorld := fun calculation sky =>
    sky = framework.observedSky ∧
      calculation = framework.samplingVarianceModel ∧
        framework.isObservedSky sky ∧
          framework.possibleSky sky framework.selectedModel ∧
            framework.patchAccessibleOn framework.selectedPatch sky ∧
              framework.instrumentalNoiseExcludedAt
                sky framework.selectedPatch
  theoryClaim := fun _ calculation claim =>
    framework.toPowerSpectrumSamplingVarianceContext
      |>.PowerSpectrumSamplingVarianceClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toPowerSpectrumSamplingVarianceContext
      |>.PowerSpectrumSamplingVarianceClaimHoldsAt calculation claim

theorem single_realization_setup_realizes_shared_sampling_variance_setup
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.SelectedPowerSpectrumSamplingVarianceSetupAt
        framework.samplingVarianceModel := by
  exact
    ⟨framework.sampling_variance_model_retains_exact_paper_semantics,
      ⟨⟨⟨rfl, setup.1⟩,
          fun _sky observed => observed.1⟩,
        ⟨rfl, setup.2.1⟩,
        ⟨rfl, setup.2.2.1⟩,
        ⟨rfl, rfl, setup.2.2.2.2.2.2.2.2⟩⟩⟩

theorem gaussian_moment_outputs_make_shared_sampling_variance_applicable
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (outputs : framework.GaussianMomentOutputs) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.SamplingVarianceRouteApplicableAt
        framework.samplingVarianceModel := by
  let shared := framework.toPowerSpectrumSamplingVarianceContext
  let model := framework.samplingVarianceModel
  have sharedSetup : model.SingleRealizationEstimatorSetup :=
    (framework
      |>.single_realization_setup_realizes_shared_sampling_variance_setup
        setup).2
  have sharedCalculation :
      model.EstimatorLawAndVarianceCalculation := by
    intro _
    have result := outputs
    refine
      ⟨⟨rfl, rfl, result.1⟩,
        ⟨rfl, rfl, result.2.1⟩,
        ⟨rfl, rfl, result.2.2.1⟩,
        ⟨rfl, rfl, result.2.2.2.1⟩, ?_⟩
    rcases result.2.2.2.2.2.2.1 with
      ⟨first, second, firstPossible, secondPossible,
        firstAccessible, secondAccessible, different⟩
    exact
      ⟨first, second,
        ⟨rfl, firstPossible⟩, ⟨rfl, secondPossible⟩,
        ⟨rfl, firstAccessible⟩, ⟨rfl, secondAccessible⟩, different⟩
  exact
    shared.setup_and_calculation_make_sampling_variance_route_applicable
      framework.sampling_variance_model_retains_exact_paper_semantics
      sharedSetup sharedCalculation

theorem gaussian_moment_route_makes_shared_sampling_variance_applicable
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian : framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.SamplingVarianceRouteApplicableAt framework.samplingVarianceModel :=
  framework.gaussian_moment_outputs_make_shared_sampling_variance_applicable setup
    (framework.gaussian_field_calculation_derives_moment_outputs setup gaussian calculation)

theorem scott_srednicki_white_source_inputs_make_shared_route_applicable
    (framework : SampleVarianceFramework T)
    (source :
      framework.scottSrednickiWhiteSamplingVarianceDerivationObtains
        .gaussianFourthMomentFinitePatchVariance) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.SamplingVarianceRouteApplicableAt
        framework.samplingVarianceModel :=
  framework.gaussian_moment_route_makes_shared_sampling_variance_applicable
    source.1 source.2.1 source.2.2

theorem
    scott_srednicki_white_source_inputs_realize_structural_sampling_variance_explanation
    (framework : SampleVarianceFramework T)
    (source :
      framework.scottSrednickiWhiteSamplingVarianceDerivationObtains
        .gaussianFourthMomentFinitePatchVariance) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
        framework.samplingVarianceModel :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.applicable_route_realizes_structural_power_spectrum_sampling_variance_explanation
      (framework
        |>.scott_srednicki_white_source_inputs_make_shared_route_applicable
          source)

theorem
    scott_srednicki_white_source_inputs_realize_source_structural_sampling_variance_explanation
    (framework : SampleVarianceFramework T)
    (source :
      framework.scottSrednickiWhiteSamplingVarianceDerivationObtains
        .gaussianFourthMomentFinitePatchVariance) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
        framework.samplingVarianceModel
          .gaussianFourthMomentFinitePatchVariance
            framework.scottSrednickiWhiteSamplingVarianceDerivationObtains :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.source_derivation_and_applicable_route_realize_source_structural_power_spectrum_sampling_variance_explanation
      .gaussianFourthMomentFinitePatchVariance
      framework.scottSrednickiWhiteSamplingVarianceDerivationObtains
      source
      (framework
        |>.scott_srednicki_white_source_inputs_make_shared_route_applicable
          source)

theorem gaussian_moment_route_realizes_shared_sampling_variance
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.EstablishedSamplingVarianceAt framework.samplingVarianceModel :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.applicable_route_establishes_sampling_variance
      (framework
        |>.gaussian_moment_route_makes_shared_sampling_variance_applicable
          setup gaussian calculation)

/--
Primary anchors: Scott-Srednicki-White 1993 author TeX lines 93-101 and
149-221, printed pp. 1-3, separates the ensemble distribution from our sky
and calculates positive sample variance for the patch estimator. The direct
shared result keeps the realized sky setup and estimator outputs while
leaving Gaussian moments, finite-area scaling, and scan geometry local.
-/
theorem
    gaussian_moment_route_exhibits_nonvacuous_shared_sampling_variance
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    framework.samplingVarianceModel
      |>.NonvacuousPowerSpectrumSamplingVarianceAt :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
      (framework.gaussian_moment_route_realizes_shared_sampling_variance
        setup gaussian calculation)

/-- A lower-level moment realization of already identified estimator
outputs. Unlike the source route, it does not reconstruct the measured field. -/
def MeasureGroundedGaussianMomentCalculation [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real) : Prop :=
  framework.SingleRealizationSetup →
    framework.gaussianPrimordialFluctuations framework.selectedModel →
      framework.estimatorUnbiasedIn framework.selectedExperiment framework.selectedPatch ∧
        framework.gaussianFourthMomentCalculatedIn framework.selectedExperiment framework.selectedPatch ∧
          framework.sampleVarianceIntegralCalculatedIn framework.selectedExperiment framework.selectedPatch ∧
            framework.positiveSamplingVarianceIn framework.selectedExperiment framework.selectedPatch ∧
              framework.thirdMomentCalculatedIn framework.selectedExperiment framework.selectedPatch ∧
                framework.estimatorDistributionPositivelySkewedIn
                  framework.selectedExperiment framework.selectedPatch ∧
                  framework.EquationsThreeThroughSixGaussianMomentFormulaAt ∧
                    framework.ActualGaussianEstimatorMomentsAt measure valueOf ∧
                      framework.PositiveSquaredCorrelationIntegralAt

theorem measure_grounded_gaussian_moments_reconstruct_moment_outputs
    [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (calculation : framework.MeasureGroundedGaussianMomentCalculation measure valueOf) :
    framework.SingleRealizationSetup →
      framework.gaussianPrimordialFluctuations framework.selectedModel →
        framework.GaussianMomentOutputs := by
  intro setup gaussian
  obtain ⟨unbiased, fourthMoment, varianceIntegral, positive, thirdMoment, skewed,
    formulas, actual, positiveIntegral⟩ := calculation setup gaussian
  obtain ⟨first, second, firstPossible, secondPossible, firstAccessible,
    secondAccessible, different⟩ :=
    framework.actual_gaussian_moments_give_distinct_possible_sky_estimates
      measure valueOf formulas actual positiveIntegral
  exact ⟨unbiased, fourthMoment, varianceIntegral, positive, thirdMoment, skewed,
    ⟨first, second, firstPossible.2, secondPossible.2,
      firstAccessible.2, secondAccessible.2, different⟩, formulas⟩

theorem measure_grounded_gaussian_moment_route_exhibits_nonvacuous_sampling_variance
    [MeasurableSpace T.Sky]
    (framework : SampleVarianceFramework T)
    (measure : MeasureTheory.Measure T.Sky) (valueOf : T.Estimate → Real)
    (setup : framework.SingleRealizationSetup)
    (gaussian : framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.MeasureGroundedGaussianMomentCalculation measure valueOf) :
    framework.samplingVarianceModel.NonvacuousPowerSpectrumSamplingVarianceAt :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
      (framework.toPowerSpectrumSamplingVarianceContext
        |>.applicable_route_establishes_sampling_variance
          (framework.gaussian_moment_outputs_make_shared_sampling_variance_applicable setup
            (framework.measure_grounded_gaussian_moments_reconstruct_moment_outputs
              measure valueOf calculation setup gaussian)))

theorem gaussian_moment_route_realizes_every_shared_sampling_variance_claim
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    ∀ claim,
      framework.toPowerSpectrumSamplingVarianceContext
        |>.PowerSpectrumSamplingVarianceClaimHoldsAt
          framework.samplingVarianceModel claim :=
  framework.toPowerSpectrumSamplingVarianceContext
    |>.established_sampling_variance_realizes_every_shared_claim
      (framework.gaussian_moment_route_realizes_shared_sampling_variance
        setup gaussian calculation)

theorem gaussian_sampling_variance_model_establishes_theory_model_grounding
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.TheoryModelGroundingAt
        framework.toPowerSpectrumSamplingVarianceInterpretation
        framework.selectedModel framework.observedSky
          framework.samplingVarianceModel := by
  let shared := framework.toPowerSpectrumSamplingVarianceContext
  let samplingModel := framework.samplingVarianceModel
  have theoryUse :
      framework.toPowerSpectrumSamplingVarianceInterpretation
        |>.theoryUsesSamplingVarianceModel
          framework.selectedModel samplingModel :=
    ⟨rfl, rfl,
      setup.2.2.2.1,
      setup.2.2.2.2.1,
      setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.2.1,
      gaussian⟩
  have represents :
      framework.toPowerSpectrumSamplingVarianceInterpretation
        |>.samplingVarianceModelRepresentsWorld
          samplingModel framework.observedSky :=
    ⟨rfl, rfl,
      setup.1, setup.2.1, setup.2.2.1,
      setup.2.2.2.2.2.2.2.2⟩
  exact
    shared.theory_model_inputs_establish_grounding
      framework.toPowerSpectrumSamplingVarianceInterpretation
      framework.selectedModel framework.observedSky samplingModel
      (framework
        |>.single_realization_setup_realizes_shared_sampling_variance_setup
          setup)
      theoryUse represents
      (fun _claim modelConclusion => modelConclusion)
      (fun _claim modelConclusion => modelConclusion)

theorem gaussian_moment_route_establishes_theory_model_grounded_sampling_variance
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    framework.toPowerSpectrumSamplingVarianceContext
      |>.TheoryModelGroundedSamplingVarianceAt
        framework.toPowerSpectrumSamplingVarianceInterpretation
        framework.selectedModel framework.observedSky
          framework.samplingVarianceModel := by
  have established :=
    framework.gaussian_moment_route_realizes_shared_sampling_variance
      setup gaussian calculation
  exact
    framework.toPowerSpectrumSamplingVarianceContext
      |>.established_variance_and_grounding_establish_grounded_variance
        framework.toPowerSpectrumSamplingVarianceInterpretation
        established
        (framework
          |>.gaussian_sampling_variance_model_establishes_theory_model_grounding
            setup gaussian)

theorem gaussian_moment_route_transfers_every_shared_sampling_variance_claim
    (framework : SampleVarianceFramework T)
    (setup : framework.SingleRealizationSetup)
    (gaussian :
      framework.gaussianPrimordialFluctuations framework.selectedModel)
    (calculation : framework.GaussianMomentCalculation) :
    ∀ claim,
      (framework.toPowerSpectrumSamplingVarianceContext
        |>.toTheoryModelContext
          framework.toPowerSpectrumSamplingVarianceInterpretation
        |>.theoryEntails
          (powerSpectrumSamplingVarianceTheoryAt
            framework.selectedModel
            framework.samplingVarianceModel)
          claim ()) ∧
        (framework.toPowerSpectrumSamplingVarianceContext
          |>.toTheoryModelContext
            framework.toPowerSpectrumSamplingVarianceInterpretation
          |>.trueIn
            (powerSpectrumSamplingVarianceWorldAt
              framework.observedSky
              framework.samplingVarianceModel)
            claim ()) := by
  exact
    framework.toPowerSpectrumSamplingVarianceContext
      |>.grounded_sampling_variance_transfers_all_claims
        (framework
          |>.gaussian_moment_route_establishes_theory_model_grounded_sampling_variance
            setup gaussian calculation)

/-- Tie equations (7)-(9) to the same model, experiment, patch, and moments. -/
def SelectedCircularVarianceFormulaAt
    (framework : SampleVarianceFramework T) : Prop :=
  framework.circularVarianceFormulaRepresentsAt
      framework.circularVarianceFormulaReadout framework.selectedModel
        framework.selectedExperiment framework.selectedPatch
          framework.selectedCorrelationModel framework.selectedGeometry ∧
    framework.circularVarianceFormulaReadout.zeroLagCorrelationValue =
        framework.gaussianMomentFormulaReadout.zeroLagCorrelationValue ∧
      framework.circularVarianceFormulaReadout.capSolidAngleValue =
          framework.gaussianMomentFormulaReadout.patchSolidAngleValue ∧
        framework.circularVarianceFormulaReadout.SourceFormulaAt

/-- Keep the actual MAX, SP91/ACME, and COBE input values paper-local. -/
def SelectedHistoricalScanExperimentValuesAt
    (framework : SampleVarianceFramework T) : Prop :=
  framework.historicalScanExperimentsRepresentAt
      framework.historicalScanExperimentReadout framework.selectedModel
        framework.maxExperiment framework.sp91Experiment ∧
    framework.historicalScanExperimentReadout.SourceValuesAt

noncomputable def RadiansOfDegrees (degrees : Real) : Real :=
  degrees * Real.pi / 180

/-- Each selected experiment retains its own full equation-(10) calculation. -/
def SelectedMAXLinearScanFormulaAt
    (framework : SampleVarianceFramework T) : Prop :=
  let readout := framework.linearScanFormulaReadoutAt framework.maxExperiment
  let historical := framework.historicalScanExperimentReadout
  framework.linearScanFormulaRepresentsAt readout framework.selectedModel
      framework.maxExperiment framework.selectedCorrelationModel
        framework.selectedGeometry ∧
    readout.correlationAngleRadians =
        RadiansOfDegrees historical.maxCorrelationAngleDegrees ∧
      readout.scanLengthRadians =
          RadiansOfDegrees historical.maxScanLengthDegrees ∧
        readout.squaredTemperatureRelativeUncertaintyValue =
            historical.maxSquaredTemperatureRelativeUncertainty ∧
          readout.linearizedTemperatureAmplitudeRelativeUncertaintyValue =
              historical.maxLinearizedTemperatureAmplitudeUncertainty ∧
            readout.relativeUncertaintyApproximationToleranceValue =
                (1 / 10 : Real) ∧
              readout.SourceFormulaAt

def SelectedSP91LinearScanFormulaAt
    (framework : SampleVarianceFramework T) : Prop :=
  let readout := framework.linearScanFormulaReadoutAt framework.sp91Experiment
  let historical := framework.historicalScanExperimentReadout
  framework.linearScanFormulaRepresentsAt readout framework.selectedModel
      framework.sp91Experiment framework.selectedCorrelationModel
        framework.selectedGeometry ∧
    readout.correlationAngleRadians =
        RadiansOfDegrees historical.sp91CorrelationAngleDegrees ∧
      readout.scanLengthRadians =
          RadiansOfDegrees historical.sp91TotalScanLengthDegrees ∧
        readout.squaredTemperatureRelativeUncertaintyValue =
            historical.sp91SquaredTemperatureRelativeUncertainty ∧
          readout.linearizedTemperatureAmplitudeRelativeUncertaintyValue =
              historical.sp91LinearizedTemperatureAmplitudeUncertainty ∧
            readout.relativeUncertaintyApproximationToleranceValue =
                (1 / 10 : Real) ∧
              readout.SourceFormulaAt

def FiniteAreaModelConditions
    (framework : SampleVarianceFramework T) : Prop :=
  framework.circularRegionGeometry framework.selectedGeometry ∧
    framework.geometryUsedBy
        framework.selectedGeometry framework.selectedExperiment ∧
      framework.gaussianAutocorrelationModel
          framework.selectedCorrelationModel ∧
        framework.correlationModelUsedBy
            framework.selectedCorrelationModel
              framework.selectedExperiment ∧
          framework.smallCorrelationAngleIn
              framework.selectedCorrelationModel
                framework.selectedExperiment ∧
            framework.patchSpansSeveralCorrelationLengths
              framework.selectedPatch framework.selectedCorrelationModel

def FiniteAreaScalingSetup
    (framework : SampleVarianceFramework T) : Prop :=
  framework.SampleVarianceConclusion ∧
    framework.circularRegionGeometry framework.selectedGeometry ∧
      framework.geometryUsedBy
          framework.selectedGeometry framework.selectedExperiment ∧
        framework.gaussianAutocorrelationModel
            framework.selectedCorrelationModel ∧
          framework.correlationModelUsedBy
              framework.selectedCorrelationModel
                framework.selectedExperiment ∧
            framework.smallCorrelationAngleIn
                framework.selectedCorrelationModel
                  framework.selectedExperiment ∧
              framework.patchSpansSeveralCorrelationLengths
                framework.selectedPatch framework.selectedCorrelationModel

theorem sample_variance_and_area_conditions_yield_finite_area_setup
    (framework : SampleVarianceFramework T)
    (sampleVariance : framework.SampleVarianceConclusion)
    (conditions : framework.FiniteAreaModelConditions) :
    framework.FiniteAreaScalingSetup :=
  ⟨sampleVariance, conditions⟩

def FiniteAreaScalingCalculation
    (framework : SampleVarianceFramework T) : Prop :=
  framework.FiniteAreaScalingSetup →
    framework.exactCircularVarianceIntegralCalculatedIn
        framework.selectedExperiment framework.selectedPatch ∧
      framework.oneMeasurementVarianceLimitRecoveredIn
          framework.selectedExperiment ∧
        framework.inverseAreaVarianceScalingObtainedIn
            framework.selectedExperiment framework.selectedPatch ∧
          framework.sampleVarianceEnhancedByFourPiOverAreaIn
              framework.selectedExperiment framework.selectedPatch ∧
            framework.moreSkyReducesSamplingVarianceIn
                framework.selectedExperiment ∧
              framework.SelectedCircularVarianceFormulaAt

def FiniteAreaScalingConclusion
    (framework : SampleVarianceFramework T) : Prop :=
  framework.inverseAreaVarianceScalingObtainedIn
      framework.selectedExperiment framework.selectedPatch ∧
    framework.sampleVarianceEnhancedByFourPiOverAreaIn
        framework.selectedExperiment framework.selectedPatch ∧
      framework.moreSkyReducesSamplingVarianceIn
          framework.selectedExperiment ∧
        framework.SelectedCircularVarianceFormulaAt

theorem finite_area_calculation_establishes_inverse_area_enhancement
    (framework : SampleVarianceFramework T)
    (setup : framework.FiniteAreaScalingSetup)
    (calculation : framework.FiniteAreaScalingCalculation) :
    framework.FiniteAreaScalingConclusion := by
  have result := calculation setup
  exact ⟨result.2.2.1, result.2.2.2.1,
    result.2.2.2.2.1, result.2.2.2.2.2⟩

theorem finite_area_result_retains_printed_equations_seven_through_nine
    (framework : SampleVarianceFramework T)
    (result : framework.FiniteAreaScalingConclusion) :
    framework.SelectedCircularVarianceFormulaAt :=
  result.2.2.2

def IndependentPatchSetup
    (framework : SampleVarianceFramework T) : Prop :=
  framework.idealizedSingleMultipoleExperiment
      framework.selectedExperiment framework.selectedMultipole ∧
    framework.harrisonZeldovichSpectrumIn framework.selectedModel ∧
      framework.independentPatchApproximationIn
        framework.selectedExperiment framework.selectedPatch

def IndependentPatchCalculation
    (framework : SampleVarianceFramework T) : Prop :=
  framework.SampleVarianceConclusion →
    framework.IndependentPatchSetup →
    framework.patchCountScalingCalculatedIn
        framework.selectedExperiment framework.selectedMultipole ∧
      framework.coverageAtLeastMultipolePatchCountRequiredIn
        framework.selectedExperiment framework.selectedMultipole

theorem independent_patch_calculation_yields_coverage_requirement
    (framework : SampleVarianceFramework T)
    (sampleVariance : framework.SampleVarianceConclusion)
    (setup : framework.IndependentPatchSetup)
    (calculation : framework.IndependentPatchCalculation) :
    framework.patchCountScalingCalculatedIn
        framework.selectedExperiment framework.selectedMultipole ∧
      framework.coverageAtLeastMultipolePatchCountRequiredIn
        framework.selectedExperiment framework.selectedMultipole :=
  calculation sampleVariance setup

def LinearScanSetup
    (framework : SampleVarianceFramework T) : Prop :=
  framework.gaussianAutocorrelationModel
      framework.selectedCorrelationModel ∧
    framework.linearScanGeometry framework.selectedGeometry ∧
      framework.scanGeometryUsedBy
          framework.selectedGeometry framework.maxExperiment ∧
        framework.scanGeometryUsedBy
          framework.selectedGeometry framework.sp91Experiment ∧
          framework.correlationModelUsedBy
              framework.selectedCorrelationModel framework.maxExperiment ∧
            framework.correlationModelUsedBy
              framework.selectedCorrelationModel framework.sp91Experiment

def LinearScanCalculation
    (framework : SampleVarianceFramework T) : Prop :=
  framework.FiniteAreaScalingConclusion →
    framework.LinearScanSetup →
    framework.effectiveSolidAngleCalculatedIn framework.maxExperiment ∧
      framework.effectiveSolidAngleCalculatedIn framework.sp91Experiment ∧
        framework.squaredTemperatureRelativeUncertainty
            framework.maxExperiment
              maxSquaredTemperatureRelativeUncertainty ∧
          framework.squaredTemperatureRelativeUncertainty
              framework.sp91Experiment
                sp91SquaredTemperatureRelativeUncertainty ∧
            framework.uncertaintyDependsOnCosmologicalModel
                framework.maxExperiment framework.selectedModel ∧
              framework.uncertaintyDependsOnCosmologicalModel
                framework.sp91Experiment framework.selectedModel ∧
                framework.temperaturePredictionRelativeUncertaintyBetween
                    framework.maxExperiment
                      temperaturePredictionRelativeUncertaintyLower
                        temperaturePredictionRelativeUncertaintyUpper ∧
                  framework.temperaturePredictionRelativeUncertaintyBetween
                    framework.sp91Experiment
                      temperaturePredictionRelativeUncertaintyLower
                        temperaturePredictionRelativeUncertaintyUpper ∧
                    framework.SelectedHistoricalScanExperimentValuesAt ∧
                      framework.SelectedMAXLinearScanFormulaAt ∧
                        framework.SelectedSP91LinearScanFormulaAt

def ExperimentUncertaintyConclusion
    (framework : SampleVarianceFramework T) : Prop :=
  framework.squaredTemperatureRelativeUncertainty
      framework.maxExperiment maxSquaredTemperatureRelativeUncertainty ∧
    framework.squaredTemperatureRelativeUncertainty
        framework.sp91Experiment
          sp91SquaredTemperatureRelativeUncertainty ∧
      framework.temperaturePredictionRelativeUncertaintyBetween
          framework.maxExperiment
            temperaturePredictionRelativeUncertaintyLower
              temperaturePredictionRelativeUncertaintyUpper ∧
        framework.temperaturePredictionRelativeUncertaintyBetween
          framework.sp91Experiment
            temperaturePredictionRelativeUncertaintyLower
              temperaturePredictionRelativeUncertaintyUpper ∧
          framework.SelectedHistoricalScanExperimentValuesAt ∧
            framework.SelectedMAXLinearScanFormulaAt ∧
              framework.SelectedSP91LinearScanFormulaAt

theorem linear_scan_calculation_yields_experiment_uncertainties
    (framework : SampleVarianceFramework T)
    (finiteArea : framework.FiniteAreaScalingConclusion)
    (setup : framework.LinearScanSetup)
    (calculation : framework.LinearScanCalculation) :
    framework.ExperimentUncertaintyConclusion := by
  have result := calculation finiteArea setup
  exact
    ⟨result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2⟩

theorem experiment_uncertainty_retains_equation_ten_and_historical_inputs
    (framework : SampleVarianceFramework T)
    (result : framework.ExperimentUncertaintyConclusion) :
    framework.SelectedHistoricalScanExperimentValuesAt ∧
      framework.SelectedMAXLinearScanFormulaAt ∧
        framework.SelectedSP91LinearScanFormulaAt :=
  result.2.2.2.2

def InterpretationAssessment
    (framework : SampleVarianceFramework T) : Prop :=
  framework.ExperimentUncertaintyConclusion →
    framework.incompleteCoverageSeriousForCurrentExperiments
        framework.selectedModel ∧
      framework.bayesianAndMonteCarloAnalysesAccountForSampleVariance
          framework.selectedModel ∧
        framework.sampleVarianceMayHelpReconcileReportedResults
            framework.selectedModel ∧
          framework.approachMakesTheoryExperimentComparisonMoreTransparent
              framework.selectedModel ∧
            framework.approachMayAidFutureExperimentDesign
              framework.selectedModel

def QualifiedPaperConclusion
    (framework : SampleVarianceFramework T) : Prop :=
  framework.incompleteCoverageSeriousForCurrentExperiments
      framework.selectedModel ∧
    framework.bayesianAndMonteCarloAnalysesAccountForSampleVariance
        framework.selectedModel ∧
      framework.sampleVarianceMayHelpReconcileReportedResults
          framework.selectedModel ∧
        framework.approachMakesTheoryExperimentComparisonMoreTransparent
            framework.selectedModel ∧
          framework.approachMayAidFutureExperimentDesign
            framework.selectedModel

theorem paper_scope_retains_precision_independence_and_qualified_implications
    (framework : SampleVarianceFramework T)
    (uncertainties : framework.ExperimentUncertaintyConclusion)
    (assessment : framework.InterpretationAssessment) :
    framework.QualifiedPaperConclusion :=
  assessment uncertainties

namespace Countermodels

section ActualFieldBoundary

local instance (n : Nat) : MeasurableSpace (Fin n) := ⊤

noncomputable def signFieldDistribution : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    norm_num [Fin.sum_univ_succ]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

def signFieldAmplitude (state : Fin 2) : Real := if state = 0 then -1 else 1

noncomputable def signField : QuadraticFieldSampling.Readout (Fin 2) (Fin 1) where
  ensembleMeasure := signFieldDistribution.toMeasure
  observationMeasure := Measure.count
  amplitude := fun _ => signFieldAmplitude
  gain := 1
  noisePower := 0

local instance : IsProbabilityMeasure signField.ensembleMeasure := by
  change IsProbabilityMeasure signFieldDistribution.toMeasure
  infer_instance

local instance : IsFiniteMeasure signField.observationMeasure := by
  change IsFiniteMeasure (Measure.count : Measure (Fin 1))
  infer_instance

theorem sign_field_is_regular_and_centered : signField.Regular ∧ signField.Centered := by
  have mass : signField.observationMass = 1 := by
    simpa only [Fintype.card_fin, Nat.cast_one] using signField.counting_observation_mass rfl
  refine ⟨⟨inferInstance, inferInstance, by rw [mass]; norm_num,
    fun _ => MemLp.of_discrete, Integrable.of_finite, Integrable.of_finite,
    MemLp.of_discrete, Integrable.of_finite⟩, ?_⟩
  intro index
  norm_num [signField, signFieldAmplitude, signFieldDistribution, PMF.integral_eq_sum,
    Fin.sum_univ_succ, smul_eq_mul]

theorem sign_field_has_nonzero_correlation_and_constant_quadratic_estimator :
    signField.correlationSquaredMass = 1 ∧
      signField.estimator = (fun _ => 1) ∧
        variance signField.estimator signField.ensembleMeasure = 0 := by
  have correlation : signField.correlation 0 0 = 1 := by
    norm_num [QuadraticFieldSampling.Readout.correlation, signField, signFieldAmplitude,
      signFieldDistribution, PMF.integral_eq_sum, Fin.sum_univ_succ, smul_eq_mul]
  have mass : signField.observationMass = 1 := by
    simpa only [Fintype.card_fin, Nat.cast_one] using signField.counting_observation_mass rfl
  have constant : signField.estimator = fun _ => 1 := by
    funext state
    unfold QuadraticFieldSampling.Readout.estimator QuadraticFieldSampling.Readout.power
    rw [mass]
    have countTotal : (Measure.count : Measure (Fin 1)).real Set.univ = 1 := mass
    fin_cases state <;>
      norm_num [QuadraticFieldSampling.Readout.rawPower, signField, signFieldAmplitude,
        Fin.sum_univ_succ, countTotal] <;> rfl
  refine ⟨?_, constant, ?_⟩
  · have diagonal : ∀ first second : Fin 1, signField.correlation first second =
        if first = second then (1 : Real) else 0 := by
      intro first second
      fin_cases first
      fin_cases second
      simpa only [if_pos rfl] using correlation
    simpa only [Fintype.card_fin, Nat.cast_one, one_pow, mul_one] using
      signField.counting_diagonal_correlation_squared_mass rfl 1 diagonal
  · rw [constant]
    simp [variance, evariance]

def CenteredNonzeroNoiseFreeSignField : Prop :=
  signField.Regular ∧ signField.Centered ∧ signField.noisePower = 0 ∧
    signField.correlationSquaredMass = 1

def SignFieldHasGaussianVariance : Prop :=
  variance signField.estimator signField.ensembleMeasure = 2

/-- Actual two-state temperature amplitudes have positive power but a
constant squared-temperature estimate. Nonzero power does not supply Wick. -/
theorem centered_nonzero_noise_free_field_does_not_have_gaussian_variance :
    CenteredNonzeroNoiseFreeSignField ∧ ¬SignFieldHasGaussianVariance := by
  have actual := sign_field_has_nonzero_correlation_and_constant_quadratic_estimator
  refine ⟨⟨sign_field_is_regular_and_centered.1, sign_field_is_regular_and_centered.2,
    rfl, actual.1⟩, ?_⟩
  unfold SignFieldHasGaussianVariance
  rw [actual.2.2]
  norm_num

theorem centered_sign_field_does_not_satisfy_wick_fourth_moments :
    ¬signField.WickFourthMoments := by
  intro wick
  have formula := signField.wick_variance_is_the_squared_correlation_integral
    sign_field_is_regular_and_centered.1 wick
  have actual := sign_field_has_nonzero_correlation_and_constant_quadratic_estimator
  have mass : signField.observationMass = 1 := by
    simpa only [Fintype.card_fin, Nat.cast_one] using signField.counting_observation_mass rfl
  rw [actual.2.2, actual.1, mass] at formula
  norm_num [signField] at formula

end ActualFieldBoundary

/-!
The ensemble/realization distinction is witnessed with two possible,
accessible, detector-noise-free sky estimates. Positive normalized weights
make the ensemble target their mean without forcing either realized value to
equal that target.
-/
structure TwoSkyPatchEstimateReadout where
  firstSkyWeightValue : Real
  secondSkyWeightValue : Real
  firstPatchEstimateValue : Real
  secondPatchEstimateValue : Real
  ensembleTargetValue : Real
  firstDetectorNoiseVarianceValue : Real
  secondDetectorNoiseVarianceValue : Real

def TwoSkyPatchEstimateReadout.NoiseFreePossibleEstimates
    (readout : TwoSkyPatchEstimateReadout) : Prop :=
  0 < readout.firstSkyWeightValue /\
    0 < readout.secondSkyWeightValue /\
      readout.firstSkyWeightValue + readout.secondSkyWeightValue = 1 /\
        readout.firstDetectorNoiseVarianceValue = 0 /\
          readout.secondDetectorNoiseVarianceValue = 0

def TwoSkyPatchEstimateReadout.UnbiasedEnsembleTarget
    (readout : TwoSkyPatchEstimateReadout) : Prop :=
  readout.ensembleTargetValue =
    readout.firstSkyWeightValue * readout.firstPatchEstimateValue +
      readout.secondSkyWeightValue * readout.secondPatchEstimateValue

def TwoSkyPatchEstimateReadout.ExactRecoveryOnBothSkies
    (readout : TwoSkyPatchEstimateReadout) : Prop :=
  readout.firstPatchEstimateValue = readout.ensembleTargetValue /\
    readout.secondPatchEstimateValue = readout.ensembleTargetValue

noncomputable def ensemblePredictionWithoutRealizedValue :
    TwoSkyPatchEstimateReadout where
  firstSkyWeightValue := 1 / 2
  secondSkyWeightValue := 1 / 2
  firstPatchEstimateValue := 0
  secondPatchEstimateValue := 2
  ensembleTargetValue := 1
  firstDetectorNoiseVarianceValue := 0
  secondDetectorNoiseVarianceValue := 0

theorem ensemble_target_does_not_identify_each_possible_sky_estimate :
    ensemblePredictionWithoutRealizedValue.NoiseFreePossibleEstimates /\
      ensemblePredictionWithoutRealizedValue.UnbiasedEnsembleTarget /\
        ensemblePredictionWithoutRealizedValue.firstPatchEstimateValue ≠
          ensemblePredictionWithoutRealizedValue.secondPatchEstimateValue /\
            ¬ensemblePredictionWithoutRealizedValue.ExactRecoveryOnBothSkies := by
  norm_num [TwoSkyPatchEstimateReadout.NoiseFreePossibleEstimates,
    TwoSkyPatchEstimateReadout.UnbiasedEnsembleTarget,
    TwoSkyPatchEstimateReadout.ExactRecoveryOnBothSkies,
    ensemblePredictionWithoutRealizedValue]

structure ReducedGaussianMomentFormulaModel where
  patchSolidAngleValue : ℝ
  ensembleMeanEstimateValue : ℝ
  zeroLagCorrelationValue : ℝ
  rawSecondMomentValue : ℝ
  sampleVarianceValue : ℝ
  secondCorrelationIntegralValue : ℝ
  correlationSeriesValue : ℝ
  multipoleSeriesValue : ℝ
  thirdCentralMomentValue : ℝ
  cyclicCorrelationIntegralValue : ℝ

def hasNamedGaussianMomentCalculation
    (model : ReducedGaussianMomentFormulaModel) : Prop :=
  0 < model.patchSolidAngleValue /\
    model.ensembleMeanEstimateValue = model.zeroLagCorrelationValue /\
      model.correlationSeriesValue =
          (1 / (4 * Real.pi)) * model.multipoleSeriesValue /\
        model.thirdCentralMomentValue =
          (8 / model.patchSolidAngleValue ^ 3) *
            model.cyclicCorrelationIntegralValue

def retainsReducedEquationsThreeThroughSix
    (model : ReducedGaussianMomentFormulaModel) : Prop :=
  0 < model.patchSolidAngleValue ∧
    model.ensembleMeanEstimateValue = model.zeroLagCorrelationValue ∧
      model.rawSecondMomentValue =
          model.ensembleMeanEstimateValue ^ 2 +
            (2 / model.patchSolidAngleValue ^ 2) *
              model.secondCorrelationIntegralValue ∧
        model.sampleVarianceValue =
            model.rawSecondMomentValue -
              model.ensembleMeanEstimateValue ^ 2 ∧
          model.correlationSeriesValue =
              (1 / (4 * Real.pi)) * model.multipoleSeriesValue ∧
            model.thirdCentralMomentValue =
              (8 / model.patchSolidAngleValue ^ 3) *
                model.cyclicCorrelationIntegralValue

def wrongNamedGaussianMomentCalculation :
    ReducedGaussianMomentFormulaModel where
  patchSolidAngleValue := 1
  ensembleMeanEstimateValue := 1
  zeroLagCorrelationValue := 1
  rawSecondMomentValue := 1
  sampleVarianceValue := 1
  secondCorrelationIntegralValue := 0
  correlationSeriesValue := 0
  multipoleSeriesValue := 0
  thirdCentralMomentValue := 0
  cyclicCorrelationIntegralValue := 0

/--
A named Gaussian moment calculation can preserve the selected mean and
correlation-series labels while failing equation (4)'s central-moment
identity.
-/
theorem
    named_gaussian_moment_calculation_does_not_supply_equations_three_through_six :
    hasNamedGaussianMomentCalculation wrongNamedGaussianMomentCalculation ∧
      ¬retainsReducedEquationsThreeThroughSix
        wrongNamedGaussianMomentCalculation := by
  constructor
  · norm_num [hasNamedGaussianMomentCalculation,
      wrongNamedGaussianMomentCalculation]
  · intro formulas
    norm_num [retainsReducedEquationsThreeThroughSix,
      wrongNamedGaussianMomentCalculation] at formulas

/-!
Equation (9)'s large-area branch has a specific domain and coefficient. A
positive variance on a finite patch is not enough: the patch must span
several correlation lengths and the value must be
`(1/2) (4 pi / A) C_0^2 theta_c^2`.
-/
structure FiniteAreaVarianceReadout where
  patchSolidAngleValue : Real
  zeroLagCorrelationValue : Real
  correlationAngleValue : Real
  correlationLengthsAcrossPatchValue : Real
  sampleVarianceValue : Real

def FiniteAreaVarianceReadout.LargeAreaDomain
    (readout : FiniteAreaVarianceReadout) : Prop :=
  0 < readout.patchSolidAngleValue /\
    readout.patchSolidAngleValue ≤ 4 * Real.pi /\
      0 < readout.zeroLagCorrelationValue /\
        0 < readout.correlationAngleValue /\
          3 ≤ readout.correlationLengthsAcrossPatchValue

def FiniteAreaVarianceReadout.EquationNineLargeAreaVariance
    (readout : FiniteAreaVarianceReadout) : Prop :=
  readout.sampleVarianceValue =
    (1 / 2) * (4 * Real.pi / readout.patchSolidAngleValue) *
      readout.zeroLagCorrelationValue ^ 2 *
        readout.correlationAngleValue ^ 2

noncomputable def positiveVarianceWithoutInverseAreaScaling :
    FiniteAreaVarianceReadout where
  patchSolidAngleValue := 4 * Real.pi
  zeroLagCorrelationValue := 1
  correlationAngleValue := 1 / 10
  correlationLengthsAcrossPatchValue := 4
  sampleVarianceValue := 1

theorem inverse_area_scaling_does_not_follow_from_positive_variance_alone :
    positiveVarianceWithoutInverseAreaScaling.LargeAreaDomain /\
      0 < positiveVarianceWithoutInverseAreaScaling.sampleVarianceValue /\
        ¬positiveVarianceWithoutInverseAreaScaling.EquationNineLargeAreaVariance := by
  constructor
  · norm_num [FiniteAreaVarianceReadout.LargeAreaDomain,
      positiveVarianceWithoutInverseAreaScaling, Real.pi_pos]
  constructor
  · norm_num [positiveVarianceWithoutInverseAreaScaling]
  · norm_num [FiniteAreaVarianceReadout.EquationNineLargeAreaVariance,
      positiveVarianceWithoutInverseAreaScaling, Real.pi_ne_zero]

/-!
For a line scan longer than a few correlation angles, equation (10) reduces
to the leading variance `2 C_0^2 (theta_c / alpha) sqrt pi` and the effective
solid angle `sqrt pi theta_c alpha`. Two otherwise identical cosmological
models with different `theta_c` therefore need not have the same uncertainty.
-/
structure LinearScanVarianceReadout where
  scanLengthValue : Real
  firstZeroLagCorrelationValue : Real
  secondZeroLagCorrelationValue : Real
  firstCorrelationAngleValue : Real
  secondCorrelationAngleValue : Real
  firstSampleVarianceValue : Real
  secondSampleVarianceValue : Real
  firstEffectiveSolidAngleValue : Real
  secondEffectiveSolidAngleValue : Real

def LinearScanVarianceReadout.LargeScanDomain
    (readout : LinearScanVarianceReadout) : Prop :=
  0 < readout.scanLengthValue /\
    0 < readout.firstZeroLagCorrelationValue /\
      0 < readout.secondZeroLagCorrelationValue /\
        0 < readout.firstCorrelationAngleValue /\
          0 < readout.secondCorrelationAngleValue /\
            3 * readout.firstCorrelationAngleValue ≤
                readout.scanLengthValue /\
              3 * readout.secondCorrelationAngleValue ≤
                readout.scanLengthValue

def LinearScanVarianceReadout.LeadingEquationTenValues
    (readout : LinearScanVarianceReadout) : Prop :=
  readout.firstSampleVarianceValue =
      2 * readout.firstZeroLagCorrelationValue ^ 2 *
        (readout.firstCorrelationAngleValue / readout.scanLengthValue) *
          Real.sqrt Real.pi /\
    readout.secondSampleVarianceValue =
      2 * readout.secondZeroLagCorrelationValue ^ 2 *
        (readout.secondCorrelationAngleValue / readout.scanLengthValue) *
          Real.sqrt Real.pi /\
      readout.firstEffectiveSolidAngleValue =
          Real.sqrt Real.pi * readout.firstCorrelationAngleValue *
            readout.scanLengthValue /\
        readout.secondEffectiveSolidAngleValue =
          Real.sqrt Real.pi * readout.secondCorrelationAngleValue *
            readout.scanLengthValue

def LinearScanVarianceReadout.ModelIndependentUncertainty
    (readout : LinearScanVarianceReadout) : Prop :=
  readout.firstSampleVarianceValue = readout.secondSampleVarianceValue

noncomputable def correlationDependentLinearScan :
    LinearScanVarianceReadout where
  scanLengthValue := 1
  firstZeroLagCorrelationValue := 1
  secondZeroLagCorrelationValue := 1
  firstCorrelationAngleValue := 1 / 10
  secondCorrelationAngleValue := 1 / 5
  firstSampleVarianceValue := (1 / 5) * Real.sqrt Real.pi
  secondSampleVarianceValue := (2 / 5) * Real.sqrt Real.pi
  firstEffectiveSolidAngleValue := (1 / 10) * Real.sqrt Real.pi
  secondEffectiveSolidAngleValue := (1 / 5) * Real.sqrt Real.pi

theorem a_linear_scan_model_does_not_make_its_uncertainty_model_independent :
    correlationDependentLinearScan.LargeScanDomain /\
      correlationDependentLinearScan.LeadingEquationTenValues /\
        ¬correlationDependentLinearScan.ModelIndependentUncertainty := by
  have sqrtPiPositive : 0 < Real.sqrt Real.pi :=
    Real.sqrt_pos.2 Real.pi_pos
  constructor
  · norm_num [LinearScanVarianceReadout.LargeScanDomain,
      correlationDependentLinearScan]
  constructor
  · norm_num [LinearScanVarianceReadout.LeadingEquationTenValues,
      correlationDependentLinearScan]
    all_goals
      ring_nf
      simp
  · intro independent
    norm_num [LinearScanVarianceReadout.ModelIndependentUncertainty,
      correlationDependentLinearScan] at independent
    nlinarith

/-- A Gaussian formula for the convolved field does not identify both fields. -/
noncomputable def gaussianCorrelationWithoutBeamDistinction :
    CircularGaussianVarianceFormulaReadout :=
  { CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout with
      unconvolvedCorrelationValueAt :=
        CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
          |>.beamConvolvedCorrelationValueAt }

theorem convolved_gaussian_formula_does_not_establish_beam_distinction :
    (gaussianCorrelationWithoutBeamDistinction
        |>.EquationSevenConvolvedCorrelationAt) ∧
      ¬(gaussianCorrelationWithoutBeamDistinction
        |>.BeamConvolutionChangesCorrelationAt) := by
  constructor
  · intro angle
    rfl
  · intro changed
    rcases changed with ⟨angle, different⟩
    apply different
    rfl

def ExactCircularIntegralEqualsLargeAreaApproximationAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.exactCircularVarianceValue =
    readout.largeAreaApproximateVarianceValue

theorem exact_circular_integral_is_not_identical_to_large_area_approximation :
    (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
        |>.SourceFormulaAt) ∧
      ¬ExactCircularIntegralEqualsLargeAreaApproximationAt
        CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout := by
  refine ⟨CircularGaussianVarianceFormulaReadout.circular_equations_seven_through_nine_are_nonvacuously_realized,
    ?_⟩
  norm_num [ExactCircularIntegralEqualsLargeAreaApproximationAt,
    CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout]

def OneMeasurementAndLargeAreaLimitsAgreeAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.oneMeasurementLimitVarianceValue =
    readout.largeAreaApproximateVarianceValue

theorem one_measurement_limit_is_not_large_area_limit :
    (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
        |>.EquationNineLimitsAt) ∧
      ¬OneMeasurementAndLargeAreaLimitsAgreeAt
        CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout := by
  have formula :=
    CircularGaussianVarianceFormulaReadout.circular_equations_seven_through_nine_are_nonvacuously_realized
  refine ⟨formula.2.2.2.2.2.1, ?_⟩
  norm_num [OneMeasurementAndLargeAreaLimitsAgreeAt,
    CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout]

def SelectedPatchEqualsFullSkyCosmicVarianceAt
    (readout : CircularGaussianVarianceFormulaReadout) : Prop :=
  readout.largeAreaApproximateVarianceValue =
    readout.fullSkyCosmicVarianceValue

theorem finite_patch_enhancement_does_not_equal_full_sky_cosmic_variance :
    (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
        |>.SourceFormulaAt) ∧
      ¬SelectedPatchEqualsFullSkyCosmicVarianceAt
        CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout := by
  refine ⟨CircularGaussianVarianceFormulaReadout.circular_equations_seven_through_nine_are_nonvacuously_realized,
    ?_⟩
  norm_num [SelectedPatchEqualsFullSkyCosmicVarianceAt,
    CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout]

def SquaredAndAmplitudeUncertaintiesAgreeAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.maxSquaredTemperatureRelativeUncertainty =
    readout.maxLinearizedTemperatureAmplitudeUncertainty

theorem squared_temperature_error_is_not_temperature_amplitude_error :
    (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
        |>.MAXSourceValuesAt) ∧
      ¬SquaredAndAmplitudeUncertaintiesAgreeAt
        HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout := by
  have values :=
    HistoricalScanExperimentReadout.original_experimental_scan_values_are_nonvacuously_realized
  refine ⟨values.1, ?_⟩
  norm_num [SquaredAndAmplitudeUncertaintiesAgreeAt,
    HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout]

def ExactAmplitudeShiftForSquaredIncreaseAt
    (squaredUncertainty amplitudeUncertainty : Real) : Prop :=
  (1 + amplitudeUncertainty) ^ 2 = 1 + squaredUncertainty

theorem linearized_amplitude_conversion_is_not_exact_finite_square_root :
    (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
        |>.MAXSourceValuesAt) ∧
      ¬ExactAmplitudeShiftForSquaredIncreaseAt
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.maxSquaredTemperatureRelativeUncertainty)
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.maxLinearizedTemperatureAmplitudeUncertainty) := by
  have values :=
    HistoricalScanExperimentReadout.original_experimental_scan_values_are_nonvacuously_realized
  refine ⟨values.1, ?_⟩
  norm_num [ExactAmplitudeShiftForSquaredIncreaseAt,
    HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout]

def SP91ScanEqualsOneStripAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.sp91TotalScanLengthDegrees = readout.sp91StripLengthDegrees

theorem nine_sp91_strips_are_not_one_scan_strip :
    (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
        |>.SP91SourceValuesAt) ∧
      ¬SP91ScanEqualsOneStripAt
        HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout := by
  have values :=
    HistoricalScanExperimentReadout.original_experimental_scan_values_are_nonvacuously_realized
  refine ⟨values.2.1, ?_⟩
  norm_num [SP91ScanEqualsOneStripAt,
    HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout]

def MAXAndSP91ShareCorrelationAngleAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.maxCorrelationAngleDegrees = readout.sp91CorrelationAngleDegrees

theorem selected_experiments_do_not_share_one_correlation_angle :
    (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
        |>.SourceValuesAt) ∧
      ¬MAXAndSP91ShareCorrelationAngleAt
        HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout := by
  refine ⟨HistoricalScanExperimentReadout.original_experimental_scan_values_are_nonvacuously_realized,
    ?_⟩
  norm_num [MAXAndSP91ShareCorrelationAngleAt,
    HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout]

def GalacticCutLeavesAmplitudeErrorUnchangedAt
    (readout : HistoricalScanExperimentReadout) : Prop :=
  readout.cobeRelativeAmplitudeErrorIncrease = 0

theorem cobe_galactic_cut_does_not_preserve_full_sky_error :
    (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
        |>.COBECutSourceValuesAt) ∧
      ¬GalacticCutLeavesAmplitudeErrorUnchangedAt
        HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout := by
  have values :=
    HistoricalScanExperimentReadout.original_experimental_scan_values_are_nonvacuously_realized
  refine ⟨values.2.2, ?_⟩
  norm_num [GalacticCutLeavesAmplitudeErrorUnchangedAt,
    HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout]

end Countermodels

end SampleVarianceFramework

end PhysicsLogic.Papers.ScottSrednickiWhite1993
