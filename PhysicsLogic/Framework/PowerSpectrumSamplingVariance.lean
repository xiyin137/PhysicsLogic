import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.CosmologicalInference
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Power-Spectrum Sampling Variance

Scott-Srednicki-White 1993 and Knox 1995 independently use the same narrow
technical inference. A theory supplies an ensemble target for a selected
power-spectrum observable, while an experiment has access to one possible
realization. A paper-local stochastic calculation characterizes an unbiased
estimator and gives it positive sampling variance even after instrumental
noise is excluded. Distinct possible realization estimates then prevent exact
recovery of the ensemble target from every realization.

The context owns the selected ensemble model, realization, observable, and
experiment. Exact semantics therefore cannot be certified by changing those
indices on a candidate calculation. Independent-replica semantics are not
part of this route: Scott-Srednicki-White use independent sky patches only in
a later area-scaling approximation, while the common inference needs only
distinct possible estimates.

An optional actual-measure realization connects the estimator's normalized
first and second moments to Mathlib variance. Positive actual variance then
derives distinct possible estimates, provided the ensemble is supported on
physically possible realizations with accessible observables. Neither a
positive-variance label nor a numerical formula supplies that support bridge.

The measured quadratic realization below computes the estimator from an
actual real field and an observation measure, and computes its correlations
from one ensemble. Wick's fourth-moment reduction is separate from the
measured field, convergence, calibration, and noise subtraction. A CMB sky,
multipole, Gaussian law, beam, angular window, scan geometry, and the
physical interpretation of the ensemble remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.CosmologicalInference
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

namespace QuadraticFieldSampling

open MeasureTheory ProbabilityTheory

universe uSample uIndex

noncomputable section

/-- The observation measure may be angular area or counting measure on real
harmonic degrees of freedom. Noise power is subtracted before calibration. -/
structure Readout (Sample : Type uSample) (Index : Type uIndex)
    [MeasurableSpace Sample] [MeasurableSpace Index] where
  ensembleMeasure : Measure Sample
  observationMeasure : Measure Index
  amplitude : Index → Sample → Real
  gain : Real
  noisePower : Real

namespace Readout

variable {Sample : Type uSample} {Index : Type uIndex}
  [MeasurableSpace Sample] [MeasurableSpace Index]

def observationMass (readout : Readout Sample Index) : Real :=
  readout.observationMeasure.real Set.univ

def rawPower (readout : Readout Sample Index) (sample : Sample) : Real :=
  ∫ index, readout.amplitude index sample ^ 2 ∂readout.observationMeasure

def power (readout : Readout Sample Index) (sample : Sample) : Real :=
  readout.observationMass⁻¹ * readout.rawPower sample

def estimator (readout : Readout Sample Index) (sample : Sample) : Real :=
  readout.gain * (readout.power sample - readout.noisePower)

def correlation (readout : Readout Sample Index) (first second : Index) : Real :=
  ∫ sample, readout.amplitude first sample * readout.amplitude second sample ∂readout.ensembleMeasure

def rawFourthMoment (readout : Readout Sample Index) (first second : Index) : Real :=
  ∫ sample, readout.amplitude first sample ^ 2 * readout.amplitude second sample ^ 2
    ∂readout.ensembleMeasure

def correlationSquaredMass (readout : Readout Sample Index) : Real :=
  ∫ pair : Index × Index, readout.correlation pair.1 pair.2 ^ 2
    ∂readout.observationMeasure.prod readout.observationMeasure

/-- This is a defect of the raw Wick identity; without centering it is not
identified with a fourth cumulant. -/
def wickDefect (readout : Readout Sample Index) (first second : Index) : Real :=
  readout.rawFourthMoment first second -
    readout.correlation first first * readout.correlation second second -
      2 * readout.correlation first second ^ 2

def wickDefectMass (readout : Readout Sample Index) : Real :=
  ∫ pair : Index × Index, readout.wickDefect pair.1 pair.2
    ∂readout.observationMeasure.prod readout.observationMeasure

/-- Explicit convergence and normalization inputs, not a variance formula. -/
def Regular (readout : Readout Sample Index) : Prop :=
  IsProbabilityMeasure readout.ensembleMeasure ∧
    IsFiniteMeasure readout.observationMeasure ∧
    0 < readout.observationMass ∧
    (∀ index, MemLp (readout.amplitude index) 4 readout.ensembleMeasure) ∧
    Integrable (fun pair : Index × Sample => readout.amplitude pair.1 pair.2 ^ 2)
      (readout.observationMeasure.prod readout.ensembleMeasure) ∧
    Integrable (fun pair : (Index × Index) × Sample =>
        readout.amplitude pair.1.1 pair.2 ^ 2 * readout.amplitude pair.1.2 pair.2 ^ 2)
      ((readout.observationMeasure.prod readout.observationMeasure).prod readout.ensembleMeasure) ∧
    MemLp readout.rawPower 2 readout.ensembleMeasure ∧
    Integrable (fun pair : Index × Index => readout.correlation pair.1 pair.2 ^ 2)
      (readout.observationMeasure.prod readout.observationMeasure)

def Centered (readout : Readout Sample Index) : Prop :=
  ∀ index, (∫ sample, readout.amplitude index sample ∂readout.ensembleMeasure) = 0

/-- Gaussianity can supply this identity, but the identity does not specify
a full Gaussian law or the distribution of the quadratic statistic. -/
def WickFourthMoments (readout : Readout Sample Index) : Prop :=
  ∀ᵐ pair ∂readout.observationMeasure.prod readout.observationMeasure,
    readout.rawFourthMoment pair.1 pair.2 =
      readout.correlation pair.1 pair.1 * readout.correlation pair.2 pair.2 +
        2 * readout.correlation pair.1 pair.2 ^ 2

def NonvacuousQuadraticSampling (readout : Readout Sample Index) : Prop :=
  readout.Regular ∧ readout.Centered ∧ readout.WickFourthMoments ∧
    0 < readout.gain ∧ 0 ≤ readout.noisePower ∧ 0 < readout.correlationSquaredMass

theorem raw_power_square_is_the_pair_integral (readout : Readout Sample Index)
    [SFinite readout.observationMeasure] (sample : Sample) :
    readout.rawPower sample ^ 2 =
      ∫ pair : Index × Index,
        readout.amplitude pair.1 sample ^ 2 * readout.amplitude pair.2 sample ^ 2
          ∂readout.observationMeasure.prod readout.observationMeasure := by
  rw [rawPower, pow_two]
  exact (integral_prod_mul _ _).symm

theorem correlation_diagonal_is_integrable (readout : Readout Sample Index)
    (regular : readout.Regular) :
    Integrable (fun index => readout.correlation index index) readout.observationMeasure := by
  letI := regular.1
  letI := regular.2.1
  simpa only [correlation, pow_two] using regular.2.2.2.2.1.integral_prod_left

theorem raw_power_mean_is_integrated_diagonal_correlation (readout : Readout Sample Index)
    (regular : readout.Regular) :
    (∫ sample, readout.rawPower sample ∂readout.ensembleMeasure) =
      ∫ index, readout.correlation index index ∂readout.observationMeasure := by
  letI := regular.1
  letI := regular.2.1
  have swapped := integral_integral_swap
    (f := fun index sample => readout.amplitude index sample ^ 2) regular.2.2.2.2.1
  simpa only [rawPower, correlation, pow_two] using swapped.symm

theorem raw_power_second_moment_is_integrated_fourth_moment (readout : Readout Sample Index)
    (regular : readout.Regular) :
    (∫ sample, readout.rawPower sample ^ 2 ∂readout.ensembleMeasure) =
      ∫ pair : Index × Index, readout.rawFourthMoment pair.1 pair.2
        ∂readout.observationMeasure.prod readout.observationMeasure := by
  letI := regular.1
  letI := regular.2.1
  calc
    _ = ∫ sample, ∫ pair : Index × Index,
        readout.amplitude pair.1 sample ^ 2 * readout.amplitude pair.2 sample ^ 2
          ∂readout.observationMeasure.prod readout.observationMeasure ∂readout.ensembleMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall readout.raw_power_square_is_the_pair_integral
    _ = _ := (integral_integral_swap regular.2.2.2.2.2.1).symm

theorem raw_power_variance_retains_fourth_moment_defect (readout : Readout Sample Index)
    (regular : readout.Regular) :
    variance readout.rawPower readout.ensembleMeasure =
      2 * readout.correlationSquaredMass + readout.wickDefectMass := by
  letI := regular.1
  letI := regular.2.1
  have diagonal := readout.correlation_diagonal_is_integrable regular
  have diagonalProduct := diagonal.mul_prod diagonal
  have fourth : Integrable (fun pair : Index × Index =>
      readout.rawFourthMoment pair.1 pair.2)
      (readout.observationMeasure.prod readout.observationMeasure) :=
    regular.2.2.2.2.2.1.integral_prod_left
  have squared := regular.2.2.2.2.2.2.2
  have defectIntegral : readout.wickDefectMass =
      (∫ pair : Index × Index, readout.rawFourthMoment pair.1 pair.2
        ∂readout.observationMeasure.prod readout.observationMeasure) -
      (∫ index, readout.correlation index index ∂readout.observationMeasure) ^ 2 -
      2 * readout.correlationSquaredMass := by
    calc
      _ = (∫ pair : Index × Index,
          readout.rawFourthMoment pair.1 pair.2 -
            readout.correlation pair.1 pair.1 * readout.correlation pair.2 pair.2
          ∂readout.observationMeasure.prod readout.observationMeasure) -
          (∫ pair : Index × Index, 2 * readout.correlation pair.1 pair.2 ^ 2
            ∂readout.observationMeasure.prod readout.observationMeasure) :=
        integral_sub (fourth.sub diagonalProduct) (squared.const_mul 2)
      _ = ((∫ pair : Index × Index, readout.rawFourthMoment pair.1 pair.2
          ∂readout.observationMeasure.prod readout.observationMeasure) -
          (∫ pair : Index × Index,
            readout.correlation pair.1 pair.1 * readout.correlation pair.2 pair.2
            ∂readout.observationMeasure.prod readout.observationMeasure)) -
          2 * readout.correlationSquaredMass :=
        congrArg₂ (fun first second : Real => first - second)
          (integral_sub fourth diagonalProduct) (integral_const_mul _ _)
      _ = _ := by
        rw [integral_prod_mul (fun index => readout.correlation index index)
          (fun index => readout.correlation index index), pow_two]
  rw [variance_eq_sub regular.2.2.2.2.2.2.1]
  change (∫ sample, readout.rawPower sample ^ 2 ∂readout.ensembleMeasure) -
    (∫ sample, readout.rawPower sample ∂readout.ensembleMeasure) ^ 2 =
      2 * readout.correlationSquaredMass + readout.wickDefectMass
  rw [readout.raw_power_second_moment_is_integrated_fourth_moment regular,
    readout.raw_power_mean_is_integrated_diagonal_correlation regular, defectIntegral]
  ring

theorem power_memLp (readout : Readout Sample Index) (regular : readout.Regular) :
    MemLp readout.power 2 readout.ensembleMeasure :=
  regular.2.2.2.2.2.2.1.const_mul _

theorem estimator_memLp (readout : Readout Sample Index) (regular : readout.Regular) :
    MemLp readout.estimator 2 readout.ensembleMeasure := by
  letI := regular.1
  exact ((readout.power_memLp regular).sub (memLp_const _)).const_mul _

theorem estimator_mean_retains_noise_subtraction_and_gain (readout : Readout Sample Index)
    (regular : readout.Regular) :
    (∫ sample, readout.estimator sample ∂readout.ensembleMeasure) =
      readout.gain * (readout.observationMass⁻¹ *
        (∫ index, readout.correlation index index ∂readout.observationMeasure) -
          readout.noisePower) := by
  letI := regular.1
  have meanPower : (∫ sample, readout.power sample ∂readout.ensembleMeasure) =
      readout.observationMass⁻¹ *
        (∫ index, readout.correlation index index ∂readout.observationMeasure) := by
    calc
      _ = readout.observationMass⁻¹ *
          (∫ sample, readout.rawPower sample ∂readout.ensembleMeasure) := integral_const_mul _ _
      _ = _ := congrArg (fun value => readout.observationMass⁻¹ * value)
        (readout.raw_power_mean_is_integrated_diagonal_correlation regular)
  calc
    _ = readout.gain *
        (∫ sample, readout.power sample - readout.noisePower ∂readout.ensembleMeasure) :=
      integral_const_mul _ _
    _ = readout.gain *
        ((∫ sample, readout.power sample ∂readout.ensembleMeasure) - readout.noisePower) := by
      rw [integral_sub ((readout.power_memLp regular).integrable (by norm_num)) (integrable_const _)]
      simp
    _ = _ := congrArg (fun value => readout.gain * (value - readout.noisePower)) meanPower

theorem estimator_variance_retains_wick_defect (readout : Readout Sample Index)
    (regular : readout.Regular) :
    variance readout.estimator readout.ensembleMeasure =
      readout.gain ^ 2 / readout.observationMass ^ 2 *
        (2 * readout.correlationSquaredMass + readout.wickDefectMass) := by
  letI := regular.1
  unfold estimator
  rw [variance_const_mul, variance_sub_const (readout.power_memLp regular).1]
  unfold power
  rw [variance_const_mul, readout.raw_power_variance_retains_fourth_moment_defect regular]
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem wick_fourth_moments_remove_the_integrated_defect (readout : Readout Sample Index)
    (wick : readout.WickFourthMoments) : readout.wickDefectMass = 0 := by
  unfold wickDefectMass
  have zero : (fun pair : Index × Index => readout.wickDefect pair.1 pair.2) =ᵐ[
      readout.observationMeasure.prod readout.observationMeasure] fun _ => 0 := by
    filter_upwards [wick] with pair identity
    unfold wickDefect
    rw [identity]
    ring
  rw [integral_congr_ae zero, integral_zero]

theorem wick_variance_is_the_squared_correlation_integral (readout : Readout Sample Index)
    (regular : readout.Regular) (wick : readout.WickFourthMoments) :
    variance readout.estimator readout.ensembleMeasure =
      2 * readout.gain ^ 2 / readout.observationMass ^ 2 * readout.correlationSquaredMass := by
  rw [readout.estimator_variance_retains_wick_defect regular,
    readout.wick_fourth_moments_remove_the_integrated_defect wick]
  ring

theorem nonvacuous_quadratic_sampling_has_positive_variance (readout : Readout Sample Index)
    (nonvacuous : readout.NonvacuousQuadraticSampling) :
    0 < variance readout.estimator readout.ensembleMeasure := by
  rw [readout.wick_variance_is_the_squared_correlation_integral nonvacuous.1 nonvacuous.2.2.1]
  exact mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos nonvacuous.2.2.2.1))
    (sq_pos_of_pos nonvacuous.1.2.2.1)) nonvacuous.2.2.2.2.2

theorem positive_observation_mass_has_an_index (readout : Readout Sample Index)
    (positive : 0 < readout.observationMass) : Nonempty Index := by
  by_contra empty
  haveI : IsEmpty Index := ⟨fun index => empty ⟨index⟩⟩
  have univEmpty : (Set.univ : Set Index) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
  have zero : readout.observationMass = 0 := by simp [observationMass, univEmpty]
  exact (ne_of_gt positive) zero

theorem uniform_diagonal_correlation_determines_estimator_mean
    (readout : Readout Sample Index) (regular : readout.Regular) (totalPower : Real)
    (diagonal : ∀ index, readout.correlation index index = totalPower) :
    (∫ sample, readout.estimator sample ∂readout.ensembleMeasure) =
      readout.gain * (totalPower - readout.noisePower) := by
  have meanDiagonal : (∫ index, readout.correlation index index
      ∂readout.observationMeasure) = readout.observationMass * totalPower := by
    simp [diagonal, observationMass, integral_const, smul_eq_mul]
  rw [readout.estimator_mean_retains_noise_subtraction_and_gain regular, meanDiagonal,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt regular.2.2.1), one_mul]

theorem power_second_moment_is_integrated_fourth_moment
    (readout : Readout Sample Index) (regular : readout.Regular) :
    (∫ sample, readout.power sample ^ 2 ∂readout.ensembleMeasure) =
      (1 / readout.observationMass ^ 2) *
        (∫ pair : Index × Index, readout.rawFourthMoment pair.1 pair.2
          ∂readout.observationMeasure.prod readout.observationMeasure) := by
  calc
    _ = readout.observationMass⁻¹ ^ 2 *
        (∫ sample, readout.rawPower sample ^ 2 ∂readout.ensembleMeasure) := by
      simp only [power, mul_pow]
      exact integral_const_mul _ _
    _ = _ := by
      rw [readout.raw_power_second_moment_is_integrated_fourth_moment regular]
      simp only [one_div, inv_pow]

/-- The ensemble support, not a variance label, supplies physically possible
samples. Accessibility can be included in the supported predicate. -/
theorem nonvacuous_quadratic_sampling_gives_distinct_supported_samples
    (readout : Readout Sample Index) (nonvacuous : readout.NonvacuousQuadraticSampling)
    (possible : Sample → Prop)
    (supported : ∀ᵐ sample ∂readout.ensembleMeasure, possible sample) :
    ∃ first second, possible first ∧ possible second ∧
      readout.estimator first ≠ readout.estimator second := by
  letI := nonvacuous.1.1
  obtain ⟨first, firstPossible⟩ := supported.exists
  by_contra noDistinct
  have constant : readout.estimator =ᵐ[readout.ensembleMeasure]
      fun _ => readout.estimator first := by
    filter_upwards [supported] with second secondPossible
    by_contra unequal
    exact noDistinct ⟨first, second, firstPossible, secondPossible, Ne.symm unequal⟩
  have zero : variance readout.estimator readout.ensembleMeasure = 0 := by
    rw [variance_congr constant]
    simp [variance, evariance]
  exact (ne_of_gt (readout.nonvacuous_quadratic_sampling_has_positive_variance nonvacuous)) zero

theorem noise_mean_subtraction_does_not_change_sampling_variance (readout : Readout Sample Index)
    (regular : readout.Regular) (bias : Real) :
    variance (fun sample => readout.gain * (readout.power sample - bias)) readout.ensembleMeasure =
      variance readout.estimator readout.ensembleMeasure := by
  letI := regular.1
  unfold estimator
  rw [variance_const_mul, variance_sub_const (readout.power_memLp regular).1,
    variance_const_mul, variance_sub_const (readout.power_memLp regular).1]

theorem counting_observation_mass [Fintype Index] [MeasurableSingletonClass Index]
    (readout : Readout Sample Index) (counting : readout.observationMeasure = Measure.count) :
    readout.observationMass = (Fintype.card Index : Real) := by
  have total : (∫ _ : Index, (1 : Real) ∂readout.observationMeasure) =
      readout.observationMass := by simp [observationMass]
  rw [← total, counting, integral_count]
  simp

theorem counting_diagonal_correlation_squared_mass
    [Fintype Index] [MeasurableSingletonClass Index] [DecidableEq Index]
    (readout : Readout Sample Index) (counting : readout.observationMeasure = Measure.count)
    (totalPower : Real)
    (diagonal : ∀ first second, readout.correlation first second =
      if first = second then totalPower else 0) :
    readout.correlationSquaredMass = (Fintype.card Index : Real) * totalPower ^ 2 := by
  unfold correlationSquaredMass
  rw [counting, integral_prod _ Integrable.of_finite]
  simp only [integral_count]
  simp [diagonal, eq_comm]

theorem counting_wick_variance_retains_mode_count
    [Fintype Index] [MeasurableSingletonClass Index] [DecidableEq Index]
    (readout : Readout Sample Index) (regular : readout.Regular)
    (wick : readout.WickFourthMoments) (counting : readout.observationMeasure = Measure.count)
    (totalPower : Real)
    (diagonal : ∀ first second, readout.correlation first second =
      if first = second then totalPower else 0) :
    variance readout.estimator readout.ensembleMeasure =
      (2 * readout.gain ^ 2 / (Fintype.card Index : Real)) * totalPower ^ 2 := by
  have positiveCount : 0 < (Fintype.card Index : Real) := by
    rw [← readout.counting_observation_mass counting]
    exact regular.2.2.1
  rw [readout.wick_variance_is_the_squared_correlation_integral regular wick,
    readout.counting_observation_mass counting,
    readout.counting_diagonal_correlation_squared_mass counting totalPower diagonal]
  field_simp

theorem counting_positive_diagonal_exhibits_nonvacuous_sampling
    [Fintype Index] [MeasurableSingletonClass Index] [DecidableEq Index]
    (readout : Readout Sample Index) (regular : readout.Regular)
    (centered : readout.Centered) (wick : readout.WickFourthMoments)
    (gain : 0 < readout.gain) (noise : 0 ≤ readout.noisePower)
    (counting : readout.observationMeasure = Measure.count)
    (totalPower : Real) (positivePower : 0 < totalPower)
    (diagonal : ∀ first second, readout.correlation first second =
      if first = second then totalPower else 0) :
    readout.NonvacuousQuadraticSampling := by
  refine ⟨regular, centered, wick, gain, noise, ?_⟩
  rw [readout.counting_diagonal_correlation_squared_mass counting totalPower diagonal]
  have positiveCount : 0 < (Fintype.card Index : Real) := by
    rw [← readout.counting_observation_mass counting]
    exact regular.2.2.1
  exact mul_pos positiveCount (sq_pos_of_pos positivePower)

theorem estimator_has_the_noise_debiasing_lower_bound (readout : Readout Sample Index)
    (mass : 0 < readout.observationMass) (gain : 0 < readout.gain) (sample : Sample) :
    -readout.gain * readout.noisePower ≤ readout.estimator sample := by
  have rawNonnegative : 0 ≤ readout.rawPower sample := integral_nonneg (fun _ => sq_nonneg _)
  have normalized : 0 ≤ readout.power sample := mul_nonneg (inv_nonneg.mpr mass.le) rawNonnegative
  unfold estimator
  nlinarith

end Readout
end
end QuadraticFieldSampling

universe
  uModel uRealization uObservable uEstimate uExperiment uTheory uWorld
    uDerivation

/--
Proof-free data selected by one sampling-variance calculation. Besides the
four physical indices, the model retains exactly the ten maps and
proposition-valued relation families used by the shared route.
-/
structure PowerSpectrumSamplingVarianceCalculationModel
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Estimate : Type uEstimate)
    (Experiment : Type uExperiment) where
  model : Model
  realization : Realization
  observable : Observable
  experiment : Experiment
  possibleRealization : Realization → Model → Prop
  observableAccessibleOn : Observable → Realization → Prop
  estimateFrom : Realization → Observable → Estimate
  ensembleTarget : Model → Observable → Estimate
  observedRealization : Realization → Prop
  instrumentalNoiseExcludedAt : Realization → Observable → Prop
  estimatorUnbiasedIn : Experiment → Observable → Prop
  estimatorLawCalculatedIn : Experiment → Observable → Prop
  estimatorVarianceCalculatedIn : Experiment → Observable → Prop
  positiveSamplingVarianceIn : Experiment → Observable → Prop

/-- The mechanism-neutral physical indices selected by the repeated route. -/
structure PowerSpectrumSamplingVarianceConstraint
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Experiment : Type uExperiment) where
  model : Model
  realization : Realization
  observable : Observable
  experiment : Experiment

/-- The shared constraint paired with one typed paper-local derivation. -/
structure PowerSpectrumSamplingVarianceDerivationConstraint
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Experiment : Type uExperiment)
    (Derivation : Type uDerivation) where
  samplingVarianceConstraint :
    PowerSpectrumSamplingVarianceConstraint
      Model Realization Observable Experiment
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- Positive sampling variance for the selected one-realization estimator. -/
structure PowerSpectrumSamplingVariancePhenomenon
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Experiment : Type uExperiment) where
  model : Model
  realization : Realization
  observable : Observable
  experiment : Experiment

/-- The containing cosmological theory is distinct from the calculation. -/
structure PowerSpectrumSamplingVarianceTheory
    (Theory : Type uTheory)
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Estimate : Type uEstimate)
    (Experiment : Type uExperiment) where
  theory : Theory
  calculation :
    PowerSpectrumSamplingVarianceCalculationModel
      Model Realization Observable Estimate Experiment

/-- The one represented physical realization remains distinct from both. -/
structure PowerSpectrumSamplingVarianceWorld
    (World : Type uWorld)
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Estimate : Type uEstimate)
    (Experiment : Type uExperiment) where
  world : World
  calculation :
    PowerSpectrumSamplingVarianceCalculationModel
      Model Realization Observable Estimate Experiment

/--
Only physical claims common to the two sampling-variance routes transfer.
Gaussian moments, chi-square laws, survey-area scaling, scan geometry, beam
response, likelihoods, and forecast errors are not constructors.
-/
inductive PowerSpectrumSamplingVarianceClaim where
  | selectedPowerSpectrumSamplingVarianceSemantics
  | singleRealizationSetup
  | instrumentalNoiseExcluded
  | estimatorUnbiased
  | positiveSamplingVariance
  | samplingVariation
  | exactEnsembleRecoveryExcluded
deriving DecidableEq, Repr

/--
Paper-local meanings for the selected calculation, its containing
cosmological/statistical theory, and the one physical realization it
represents.
-/
structure PowerSpectrumSamplingVarianceInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Estimate : Type uEstimate)
    (Experiment : Type uExperiment) where
  theoryUsesSamplingVarianceModel :
    Theory →
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment →
      Prop
  samplingVarianceModelRepresentsWorld :
    PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment →
      World → Prop
  theoryClaim :
    Theory →
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment →
      PowerSpectrumSamplingVarianceClaim → Prop
  physicalClaim :
    World →
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment →
      PowerSpectrumSamplingVarianceClaim → Prop

def powerSpectrumSamplingVarianceTheoryAt
    {Theory : Type uTheory}
    {Model : Type uModel}
    {Realization : Type uRealization}
    {Observable : Type uObservable}
    {Estimate : Type uEstimate}
    {Experiment : Type uExperiment}
    (theory : Theory)
    (calculation :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    PowerSpectrumSamplingVarianceTheory
      Theory Model Realization Observable Estimate Experiment :=
  ⟨theory, calculation⟩

def powerSpectrumSamplingVarianceWorldAt
    {World : Type uWorld}
    {Model : Type uModel}
    {Realization : Type uRealization}
    {Observable : Type uObservable}
    {Estimate : Type uEstimate}
    {Experiment : Type uExperiment}
    (world : World)
    (calculation :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    PowerSpectrumSamplingVarianceWorld
      World Model Realization Observable Estimate Experiment :=
  ⟨world, calculation⟩

structure PowerSpectrumSamplingVarianceContext
    (Model : Type uModel)
    (Realization : Type uRealization)
    (Observable : Type uObservable)
    (Estimate : Type uEstimate)
    (Experiment : Type uExperiment) where
  selectedEnsembleModel : Model
  selectedRealization : Realization
  selectedObservable : Observable
  selectedExperiment : Experiment
  possibleRealization : Realization → Model → Prop
  observableAccessibleOn : Observable → Realization → Prop
  estimateFrom : Realization → Observable → Estimate
  ensembleTarget : Model → Observable → Estimate
  observedRealization : Realization → Prop
  instrumentalNoiseExcludedAt : Realization → Observable → Prop

  estimatorUnbiasedIn : Experiment → Observable → Prop
  estimatorLawCalculatedIn : Experiment → Observable → Prop
  estimatorVarianceCalculatedIn : Experiment → Observable → Prop
  positiveSamplingVarianceIn : Experiment → Observable → Prop

namespace PowerSpectrumSamplingVarianceCalculationModel

variable
  {Model : Type uModel}
  {Realization : Type uRealization}
  {Observable : Type uObservable}
  {Estimate : Type uEstimate}
  {Experiment : Type uExperiment}

def toEnsembleSamplingContext
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    EnsembleSamplingContext Model Realization Observable Estimate where
  possibleUnder := model.possibleRealization
  observableIn := model.observableAccessibleOn
  estimateFrom := model.estimateFrom
  ensembleTarget := model.ensembleTarget

/--
Forget the estimator and experiment while retaining the exact model-scoped
fact that an observable is available on a possible realization. This is only
weak system-scoped availability: it names no observer, procedure, apparatus,
performed measurement, or physical-existence claim.
-/
def toObservableAvailabilityContext
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    PhysicsLogic.Philosophy.Observability.ObservableAvailabilityContext
      Realization Observable Model where
  availableOn := fun observable realization ensembleModel =>
    model.possibleRealization realization ensembleModel ∧
      model.observableAccessibleOn observable realization

/-- The one observable selected by this sampling-variance calculation. -/
def selectedObservableSector
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    Observable → Prop :=
  fun observable => observable = model.observable

def DistinctPossibleEstimates
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  ∃ first second,
    model.possibleRealization first model.model ∧
      model.possibleRealization second model.model ∧
        model.observableAccessibleOn model.observable first ∧
          model.observableAccessibleOn model.observable second ∧
            model.estimateFrom first model.observable ≠
              model.estimateFrom second model.observable

/-- A real-valued reading of the actual selected estimator. The estimate type
need not itself be `Real`, and no injectivity of this reading is assumed. -/
def realEstimator
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (valueOf : Estimate → Real) : Realization → Real :=
  fun realization => valueOf (model.estimateFrom realization model.observable)

/-- The statistical ensemble must describe physically possible realizations
on which the selected observable is available. -/
def EstimatorMeasureSupportedAt [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization) : Prop :=
  ∀ᵐ realization ∂measure,
    model.possibleRealization realization model.model ∧
      model.observableAccessibleOn model.observable realization

/-- Actual first and raw second moments of a normalized, square-integrable
estimator. Source-specific Gaussian and angular calculations supply these
equalities; neither positive variance nor distinct estimates is a field. -/
def ActualEstimatorMomentsAt [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization)
    (valueOf : Estimate → Real) (meanValue rawSecondMoment : Real) : Prop :=
  MeasureTheory.IsProbabilityMeasure measure ∧
    MeasureTheory.MemLp (model.realEstimator valueOf) 2 measure ∧
      meanValue = ∫ realization, model.realEstimator valueOf realization ∂measure ∧
        rawSecondMoment =
          ∫ realization, (model.realEstimator valueOf realization) ^ 2 ∂measure

theorem actual_moments_determine_sampling_variance [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization)
    (valueOf : Estimate → Real) (meanValue rawSecondMoment : Real)
    (moments : model.ActualEstimatorMomentsAt measure valueOf meanValue rawSecondMoment) :
    ProbabilityTheory.variance (model.realEstimator valueOf) measure =
      rawSecondMoment - meanValue ^ 2 := by
  letI : MeasureTheory.IsProbabilityMeasure measure := moments.1
  rw [ProbabilityTheory.variance_eq_sub moments.2.1]
  change (∫ realization, (model.realEstimator valueOf realization) ^ 2 ∂measure) -
    (∫ realization, model.realEstimator valueOf realization ∂measure) ^ 2 = _
  rw [← moments.2.2.1, ← moments.2.2.2]

/-- Positive genuine variance rules out an almost-everywhere constant
estimator. The support bridge turns that statistical fact into two distinct
physically possible estimates. -/
theorem actual_positive_variance_gives_distinct_possible_estimates
    [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization)
    (valueOf : Estimate → Real)
    (normalized : MeasureTheory.IsProbabilityMeasure measure)
    (supported : model.EstimatorMeasureSupportedAt measure)
    (positive : 0 < ProbabilityTheory.variance (model.realEstimator valueOf) measure) :
    model.DistinctPossibleEstimates := by
  letI : MeasureTheory.IsProbabilityMeasure measure := normalized
  obtain ⟨first, firstPossible, firstAccessible⟩ := supported.exists
  by_contra noDistinct
  have constant : model.realEstimator valueOf =ᵐ[measure]
      fun _ => model.realEstimator valueOf first := by
    filter_upwards [supported] with second secondSupported
    by_contra unequal
    apply noDistinct
    refine ⟨first, second, firstPossible, secondSupported.1,
      firstAccessible, secondSupported.2, ?_⟩
    intro equal
    exact unequal (congrArg valueOf equal).symm
  have zero : ProbabilityTheory.variance (model.realEstimator valueOf) measure = 0 := by
    rw [ProbabilityTheory.variance_congr constant]
    simp [ProbabilityTheory.variance, ProbabilityTheory.evariance]
  exact (ne_of_gt positive) zero

theorem actual_positive_moments_give_distinct_possible_estimates
    [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization)
    (valueOf : Estimate → Real) (meanValue rawSecondMoment : Real)
    (moments : model.ActualEstimatorMomentsAt measure valueOf meanValue rawSecondMoment)
    (supported : model.EstimatorMeasureSupportedAt measure)
    (positive : 0 < rawSecondMoment - meanValue ^ 2) :
    model.DistinctPossibleEstimates := by
  apply model.actual_positive_variance_gives_distinct_possible_estimates
    measure valueOf moments.1 supported
  rw [model.actual_moments_determine_sampling_variance measure valueOf
    meanValue rawSecondMoment moments]
  exact positive

theorem actual_positive_variance_excludes_exact_ensemble_recovery
    [MeasurableSpace Realization]
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (measure : MeasureTheory.Measure Realization)
    (valueOf : Estimate → Real)
    (normalized : MeasureTheory.IsProbabilityMeasure measure)
    (supported : model.EstimatorMeasureSupportedAt measure)
    (positive : 0 < ProbabilityTheory.variance (model.realEstimator valueOf) measure) :
    ¬model.toEnsembleSamplingContext.RecoversEnsembleTargetFromEveryRealization
      model.model model.observable :=
  sampling_variation_excludes_exact_recovery_from_every_realization
    model.toEnsembleSamplingContext model.model model.observable
    (model.actual_positive_variance_gives_distinct_possible_estimates
      measure valueOf normalized supported positive)

/-!
The shared one-realization route needs more than a witness that the selected
realization was observed. It also needs the selected realization to exhaust
the observed scope; otherwise a model with several observed realizations
could pass as a single-realization estimator problem.
-/
def SelectedRealizationIsOnlyObservedAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model.observedRealization model.realization ∧
    ∀ realization,
      model.observedRealization realization →
        realization = model.realization

def SingleRealizationEstimatorSetup
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model.SelectedRealizationIsOnlyObservedAt ∧
    model.possibleRealization model.realization model.model ∧
      model.observableAccessibleOn model.observable model.realization ∧
        model.instrumentalNoiseExcludedAt
          model.realization model.observable

/--
The selected one-realization setup gives a nonempty weak availability sector.
Only possibility and observable availability are retained by this projection;
observation uniqueness and noise exclusion remain in the stronger setup.
-/
theorem single_realization_setup_realizes_nonvacuous_available_sector
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (setup : model.SingleRealizationEstimatorSetup) :
    model.toObservableAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        model.realization model.model model.selectedObservableSector := by
  constructor
  · exact ⟨model.observable, rfl⟩
  · intro observable selected
    subst observable
    exact ⟨setup.2.1, setup.2.2.1⟩

def EstimatorLawAndVarianceCalculation
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model.SingleRealizationEstimatorSetup →
    model.estimatorUnbiasedIn model.experiment model.observable ∧
      model.estimatorLawCalculatedIn model.experiment model.observable ∧
        model.estimatorVarianceCalculatedIn
            model.experiment model.observable ∧
          model.positiveSamplingVarianceIn
              model.experiment model.observable ∧
            model.DistinctPossibleEstimates

def TechnicalRouteApplicable
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model.SingleRealizationEstimatorSetup ∧
    model.EstimatorLawAndVarianceCalculation

/--
The complete realized sampling-variance result at one proof-free model.

This direct proposition is stronger than the implication-valued estimator
calculation: it contains a selected realization that is the only observed one
and is possible, accessible, and noise-excluded; the realized unbiasedness,
law, variance, and
positive-variance outputs; two possible realizations with different
estimates; the resulting sampling variation; and the failure of exact
ensemble recovery. The ensemble target remains part of the final recovery
statement, although changing that target cannot erase variation once two
possible estimates are already different.
-/
def NonvacuousPowerSpectrumSamplingVarianceAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model.SingleRealizationEstimatorSetup ∧
    model.estimatorUnbiasedIn model.experiment model.observable ∧
      model.estimatorLawCalculatedIn model.experiment model.observable ∧
        model.estimatorVarianceCalculatedIn
            model.experiment model.observable ∧
          model.positiveSamplingVarianceIn
              model.experiment model.observable ∧
            model.DistinctPossibleEstimates ∧
              model.toEnsembleSamplingContext.SamplingVariationAt
                  model.model model.observable ∧
                ¬(model.toEnsembleSamplingContext
                  |>.RecoversEnsembleTargetFromEveryRealization
                    model.model model.observable)

def selectedPowerSpectrumSamplingVarianceConstraint
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    PowerSpectrumSamplingVarianceConstraint
      Model Realization Observable Experiment where
  model := model.model
  realization := model.realization
  observable := model.observable
  experiment := model.experiment

def selectedPowerSpectrumSamplingVarianceDerivationConstraint
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    PowerSpectrumSamplingVarianceDerivationConstraint
      Model Realization Observable Experiment Derivation where
  samplingVarianceConstraint :=
    model.selectedPowerSpectrumSamplingVarianceConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedPowerSpectrumSamplingVariancePhenomenon
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    PowerSpectrumSamplingVariancePhenomenon
      Model Realization Observable Experiment where
  model := model.model
  realization := model.realization
  observable := model.observable
  experiment := model.experiment

end PowerSpectrumSamplingVarianceCalculationModel

namespace PowerSpectrumSamplingVarianceContext

variable
  {Model : Type uModel}
  {Realization : Type uRealization}
  {Observable : Type uObservable}
  {Estimate : Type uEstimate}
  {Experiment : Type uExperiment}
  (context :
    PowerSpectrumSamplingVarianceContext
      Model Realization Observable Estimate Experiment)

def modelAt
    (model : Model)
    (realization : Realization)
    (observable : Observable)
    (experiment : Experiment) :
    PowerSpectrumSamplingVarianceCalculationModel
      Model Realization Observable Estimate Experiment where
  model := model
  realization := realization
  observable := observable
  experiment := experiment
  possibleRealization := context.possibleRealization
  observableAccessibleOn := context.observableAccessibleOn
  estimateFrom := context.estimateFrom
  ensembleTarget := context.ensembleTarget
  observedRealization := context.observedRealization
  instrumentalNoiseExcludedAt := context.instrumentalNoiseExcludedAt
  estimatorUnbiasedIn := context.estimatorUnbiasedIn
  estimatorLawCalculatedIn := context.estimatorLawCalculatedIn
  estimatorVarianceCalculatedIn := context.estimatorVarianceCalculatedIn
  positiveSamplingVarianceIn := context.positiveSamplingVarianceIn

/-- The unique calculation model selected by this paper-local context. -/
def selectedCalculation :
    PowerSpectrumSamplingVarianceCalculationModel
      Model Realization Observable Estimate Experiment :=
  context.modelAt context.selectedEnsembleModel context.selectedRealization
    context.selectedObservable context.selectedExperiment

def SelectedPowerSpectrumSamplingVarianceSemanticsAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  model = context.selectedCalculation

/--
The inhabited pre-calculation content of the exactly selected sampling model.
Estimator-law, variance, positivity, realization-variation, and recovery
outputs are not included.
-/
def SelectedPowerSpectrumSamplingVarianceSetupAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model ∧
    model.SingleRealizationEstimatorSetup

/--
An exactly selected shared setup exposes the corresponding nonempty weak
availability sector without importing any estimator output.
-/
theorem selected_sampling_variance_setup_realizes_nonvacuous_available_sector
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (setup : context.SelectedPowerSpectrumSamplingVarianceSetupAt model) :
    model.toObservableAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        model.realization model.model model.selectedObservableSector :=
  model.single_realization_setup_realizes_nonvacuous_available_sector setup.2

def SamplingVarianceRouteApplicableAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedSamplingVarianceAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model ∧
    model.NonvacuousPowerSpectrumSamplingVarianceAt

/-- Ordinary structural explanation by the complete shared technical route. -/
def toStructuralExplanationContext
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    StructuralExplanationContext
      (PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
      (PowerSpectrumSamplingVarianceConstraint
        Model Realization Observable Experiment)
      (PowerSpectrumSamplingVariancePhenomenon
        Model Realization Observable Experiment)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedPowerSpectrumSamplingVarianceConstraint ∧
        scope = () ∧
          context.SamplingVarianceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedPowerSpectrumSamplingVariancePhenomenon ∧
        scope = () ∧ candidate.NonvacuousPowerSpectrumSamplingVarianceAt

def DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedPowerSpectrumSamplingVariancePhenomenon ()

/--
Source-sensitive explanation retains a typed paper-local calculation in
addition to the common one-realization estimator route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
      (PowerSpectrumSamplingVarianceDerivationConstraint
        Model Realization Observable Experiment Derivation)
      (PowerSpectrumSamplingVariancePhenomenon
        Model Realization Observable Experiment)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedPowerSpectrumSamplingVarianceDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.SamplingVarianceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedPowerSpectrumSamplingVariancePhenomenon ∧
        scope = () ∧ candidate.NonvacuousPowerSpectrumSamplingVarianceAt

def DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedPowerSpectrumSamplingVariancePhenomenon ()

theorem established_sampling_variance_iff_selected_nonvacuous_semantics
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) :
    context.EstablishedSamplingVarianceAt model ↔
      context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model ∧
        model.NonvacuousPowerSpectrumSamplingVarianceAt :=
  Iff.rfl

def PowerSpectrumSamplingVarianceClaimHoldsAt
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (claim : PowerSpectrumSamplingVarianceClaim) : Prop :=
  match claim with
  | .selectedPowerSpectrumSamplingVarianceSemantics =>
      context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model
  | .singleRealizationSetup =>
      model.SingleRealizationEstimatorSetup
  | .instrumentalNoiseExcluded =>
      model.instrumentalNoiseExcludedAt model.realization model.observable
  | .estimatorUnbiased =>
      model.estimatorUnbiasedIn model.experiment model.observable
  | .positiveSamplingVariance =>
      model.positiveSamplingVarianceIn model.experiment model.observable
  | .samplingVariation =>
      model.toEnsembleSamplingContext.SamplingVariationAt
        model.model model.observable
  | .exactEnsembleRecoveryExcluded =>
      ¬(model.toEnsembleSamplingContext
        |>.RecoversEnsembleTargetFromEveryRealization
          model.model model.observable)

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment) :
    TheoryModelContext
      (PowerSpectrumSamplingVarianceWorld
        World Model Realization Observable Estimate Experiment)
      (PowerSpectrumSamplingVarianceTheory
        Theory Model Realization Observable Estimate Experiment)
      (PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
      PowerSpectrumSamplingVarianceClaim
      Unit where
  modelOf calculation theory :=
    theory.calculation = calculation ∧
      context.SelectedPowerSpectrumSamplingVarianceSetupAt calculation ∧
        interpretation.theoryUsesSamplingVarianceModel
          theory.theory calculation
  represents calculation world _scope :=
    world.calculation = calculation ∧
      context.SelectedPowerSpectrumSamplingVarianceSetupAt calculation ∧
        interpretation.samplingVarianceModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.PowerSpectrumSamplingVarianceClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesSamplingVarianceModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.samplingVarianceModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment)
    (theory : Theory)
    (world : World)
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (powerSpectrumSamplingVarianceTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model
      (powerSpectrumSamplingVarianceWorldAt world model)
      ())

def TheoryModelGroundedSamplingVarianceAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment)
    (theory : Theory)
    (world : World)
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment) : Prop :=
  context.EstablishedSamplingVarianceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_sampling_variance_route_applicable
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (selected :
      context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model)
    (setup : model.SingleRealizationEstimatorSetup)
    (calculation : model.EstimatorLawAndVarianceCalculation) :
    context.SamplingVarianceRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_sampling_variance
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (applicable : context.SamplingVarianceRouteApplicableAt model) :
    context.EstablishedSamplingVarianceAt model := by
  rcases applicable with ⟨selected, setup, calculation⟩
  rcases calculation setup with
    ⟨unbiased, law, variance, positive, distinct⟩
  have variation :
      model.toEnsembleSamplingContext.SamplingVariationAt
        model.model model.observable :=
    distinct
  have recoveryExcluded :=
    sampling_variation_excludes_exact_recovery_from_every_realization
      model.toEnsembleSamplingContext model.model model.observable variation
  exact
    ⟨selected, setup, unbiased, law, variance, positive, distinct, variation,
      recoveryExcluded⟩

theorem applicable_route_exhibits_power_spectrum_sampling_variance_phenomenon
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (applicable : context.SamplingVarianceRouteApplicableAt model) :
    model.NonvacuousPowerSpectrumSamplingVarianceAt :=
  (context.applicable_route_establishes_sampling_variance applicable).2

theorem
    applicable_route_realizes_structural_power_spectrum_sampling_variance_explanation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (applicable : context.SamplingVarianceRouteApplicableAt model) :
    context.DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedPowerSpectrumSamplingVarianceConstraint
      model.selectedPowerSpectrumSamplingVariancePhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_power_spectrum_sampling_variance_phenomenon
            candidateRoute⟩

theorem
    source_derivation_and_applicable_route_realize_source_structural_power_spectrum_sampling_variance_explanation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.SamplingVarianceRouteApplicableAt model) :
    context.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedPowerSpectrumSamplingVarianceDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedPowerSpectrumSamplingVariancePhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_power_spectrum_sampling_variance_phenomenon
            candidateRoute⟩

theorem
    source_structural_power_spectrum_sampling_variance_explanation_exposes_derivation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem
    source_structural_power_spectrum_sampling_variance_explanation_entails_ordinary_explanation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_power_spectrum_sampling_variance_explanation
        satisfied.2.2.2.2

theorem setup_and_calculation_establish_sampling_variance
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (selected :
      context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model)
    (setup : model.SingleRealizationEstimatorSetup)
    (calculation : model.EstimatorLawAndVarianceCalculation) :
    context.EstablishedSamplingVarianceAt model :=
  context.applicable_route_establishes_sampling_variance
    (context
      |>.setup_and_calculation_make_sampling_variance_route_applicable
        selected setup calculation)

theorem established_sampling_variance_exposes_selected_semantics
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    context.SelectedPowerSpectrumSamplingVarianceSemanticsAt model :=
  established.1

/--
The selected observation in a one-realization setup is exhaustive, not merely
one observed member of a larger family.
-/
theorem single_realization_setup_exposes_observation_uniqueness
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (setup : model.SingleRealizationEstimatorSetup) :
    ∀ realization,
      model.observedRealization realization →
        realization = model.realization :=
  setup.1.2

theorem established_sampling_variance_exposes_setup_and_calculated_outputs
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    model.SingleRealizationEstimatorSetup ∧
      model.estimatorUnbiasedIn model.experiment model.observable ∧
        model.estimatorLawCalculatedIn model.experiment model.observable ∧
          model.estimatorVarianceCalculatedIn
              model.experiment model.observable ∧
            model.positiveSamplingVarianceIn
                model.experiment model.observable ∧
              model.DistinctPossibleEstimates :=
  by
    rcases established.2 with
      ⟨setup, unbiased, law, variance, positive, distinct, _variation,
        _recoveryExcluded⟩
    exact ⟨setup, unbiased, law, variance, positive, distinct⟩

theorem established_sampling_variance_exposes_complete_route
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    context.SamplingVarianceRouteApplicableAt model := by
  have outputs :=
    context.established_sampling_variance_exposes_setup_and_calculated_outputs
      established
  exact
    ⟨established.1, outputs.1,
      fun _setup =>
        ⟨outputs.2.1, outputs.2.2.1, outputs.2.2.2.1,
          outputs.2.2.2.2.1, outputs.2.2.2.2.2⟩⟩

theorem established_sampling_variance_exposes_estimator_calculation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    model.EstimatorLawAndVarianceCalculation :=
  (context.established_sampling_variance_exposes_complete_route established).2.2

theorem established_sampling_variance_exposes_noise_exclusion_and_positive_variance
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    model.instrumentalNoiseExcludedAt model.realization model.observable ∧
      model.positiveSamplingVarianceIn model.experiment model.observable :=
  ⟨established.2.1.2.2.2, established.2.2.2.2.2.1⟩

theorem established_sampling_variance_realizes_sampling_variation
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    model.toEnsembleSamplingContext.SamplingVariationAt
      model.model model.observable :=
  established.2.2.2.2.2.2.1

theorem established_sampling_variance_excludes_exact_ensemble_recovery
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    ¬model.toEnsembleSamplingContext.RecoversEnsembleTargetFromEveryRealization
      model.model model.observable :=
  (established.2.2.2.2.2.2.2).2

theorem
    established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    model.NonvacuousPowerSpectrumSamplingVarianceAt :=
  established.2

theorem established_sampling_variance_realizes_every_shared_claim
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model) :
    ∀ claim,
      context.PowerSpectrumSamplingVarianceClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedPowerSpectrumSamplingVarianceSemantics => exact established.1
  | singleRealizationSetup => exact established.2.1
  | instrumentalNoiseExcluded => exact established.2.1.2.2.2
  | estimatorUnbiased => exact established.2.2.1
  | positiveSamplingVariance => exact established.2.2.2.2.2.1
  | samplingVariation =>
      exact
        context.established_sampling_variance_realizes_sampling_variation
          established
  | exactEnsembleRecoveryExcluded =>
      exact
        context.established_sampling_variance_excludes_exact_ensemble_recovery
          established

/--
The exact selected one-realization model can be grounded before any estimator
law, variance, positivity, or distinct-realization calculation is supplied.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment)
    (theory : Theory)
    (world : World)
    (model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment)
    (selectedSetup :
      context.SelectedPowerSpectrumSamplingVarianceSetupAt model)
    (theoryUses :
      interpretation.theoryUsesSamplingVarianceModel theory model)
    (represents :
      interpretation.samplingVarianceModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.PowerSpectrumSamplingVarianceClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.PowerSpectrumSamplingVarianceClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (powerSpectrumSamplingVarianceTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (powerSpectrumSamplingVarianceWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment}
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedPowerSpectrumSamplingVarianceSetupAt model :=
  grounding.1.1.2.1

theorem established_variance_and_grounding_establish_grounded_variance
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment)
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (established : context.EstablishedSamplingVarianceAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSamplingVarianceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_sampling_variance_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment}
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (grounded :
      context.TheoryModelGroundedSamplingVarianceAt
        interpretation theory world model) :
    context.SamplingVarianceRouteApplicableAt model :=
  context.established_sampling_variance_exposes_complete_route grounded.1

theorem grounded_sampling_variance_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment}
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (grounded :
      context.TheoryModelGroundedSamplingVarianceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_sampling_variance_exposes_positive_variance
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment}
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (grounded :
      context.TheoryModelGroundedSamplingVarianceAt
        interpretation theory world model) :
    model.positiveSamplingVarianceIn model.experiment model.observable :=
  grounded.1.2.2.2.2.2.1

theorem grounded_sampling_variance_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PowerSpectrumSamplingVarianceInterpretation
        Theory World Model Realization Observable Estimate Experiment}
    {theory : Theory}
    {world : World}
    {model :
      PowerSpectrumSamplingVarianceCalculationModel
        Model Realization Observable Estimate Experiment}
    (grounded :
      context.TheoryModelGroundedSamplingVarianceAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (powerSpectrumSamplingVarianceTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (powerSpectrumSamplingVarianceWorldAt world model)
          claim ()) := by
  intro claim
  have modelConclusion :=
    context.established_sampling_variance_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (powerSpectrumSamplingVarianceTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (powerSpectrumSamplingVarianceWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def setupWithoutEstimatorCalculation :
    PowerSpectrumSamplingVarianceContext
      Unit Unit Unit Unit Unit where
  selectedEnsembleModel := ()
  selectedRealization := ()
  selectedObservable := ()
  selectedExperiment := ()
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun _ _ => ()
  ensembleTarget := fun _ _ => ()
  observedRealization := fun _ => True
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun _ _ => False
  estimatorLawCalculatedIn := fun _ _ => False
  estimatorVarianceCalculatedIn := fun _ _ => False
  positiveSamplingVarianceIn := fun _ _ => False

def setupWithoutEstimatorCalculationModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit Unit Unit Unit Unit :=
  setupWithoutEstimatorCalculation.selectedCalculation

theorem single_realization_setup_does_not_supply_estimator_calculation :
    setupWithoutEstimatorCalculationModel.SingleRealizationEstimatorSetup ∧
      ¬setupWithoutEstimatorCalculationModel.EstimatorLawAndVarianceCalculation ∧
      ¬setupWithoutEstimatorCalculation.SamplingVarianceRouteApplicableAt
          setupWithoutEstimatorCalculationModel ∧
      ¬setupWithoutEstimatorCalculation.EstablishedSamplingVarianceAt
          setupWithoutEstimatorCalculationModel := by
  refine ⟨⟨⟨trivial, fun _ _ => rfl⟩, trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
  intro calculation
  exact
    calculation ⟨⟨trivial, fun _ _ => rfl⟩, trivial, trivial, trivial⟩ |>.1
  · intro applicable
    exact applicable.2.2 applicable.2.1 |>.1
  · intro established
    exact established.2.2.1

def vacuousCalculationWithoutObservedRealization :
    PowerSpectrumSamplingVarianceContext
      Unit Unit Unit Unit Unit where
  selectedEnsembleModel := ()
  selectedRealization := ()
  selectedObservable := ()
  selectedExperiment := ()
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun _ _ => ()
  ensembleTarget := fun _ _ => ()
  observedRealization := fun _ => False
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun _ _ => False
  estimatorLawCalculatedIn := fun _ _ => False
  estimatorVarianceCalculatedIn := fun _ _ => False
  positiveSamplingVarianceIn := fun _ _ => False

def vacuousCalculationWithoutObservedRealizationModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit Unit Unit Unit Unit :=
  vacuousCalculationWithoutObservedRealization.selectedCalculation

theorem estimator_calculation_implication_without_setup_is_not_applicable :
    vacuousCalculationWithoutObservedRealizationModel.EstimatorLawAndVarianceCalculation ∧
      ¬vacuousCalculationWithoutObservedRealizationModel.SingleRealizationEstimatorSetup ∧
      ¬vacuousCalculationWithoutObservedRealization.SamplingVarianceRouteApplicableAt
          vacuousCalculationWithoutObservedRealizationModel ∧
      ¬vacuousCalculationWithoutObservedRealization.EstablishedSamplingVarianceAt
          vacuousCalculationWithoutObservedRealizationModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1.1
  · intro setup
    exact setup.1.1
  · intro applicable
    exact applicable.2.1.1.1
  · intro established
    exact established.2.1.1.1

theorem
    implication_valued_calculation_without_observed_realization_does_not_exhibit_nonvacuous_sampling_variance :
    vacuousCalculationWithoutObservedRealizationModel.EstimatorLawAndVarianceCalculation ∧
      ¬(vacuousCalculationWithoutObservedRealizationModel
        |>.NonvacuousPowerSpectrumSamplingVarianceAt) := by
  refine
    ⟨estimator_calculation_implication_without_setup_is_not_applicable.1,
      ?_⟩
  intro direct
  simpa [
    PowerSpectrumSamplingVarianceCalculationModel.NonvacuousPowerSpectrumSamplingVarianceAt,
    PowerSpectrumSamplingVarianceCalculationModel.SingleRealizationEstimatorSetup,
    vacuousCalculationWithoutObservedRealizationModel,
    vacuousCalculationWithoutObservedRealization, selectedCalculation, modelAt]
    using direct.1.1.1

/--
Weak model-scoped availability does not recover observation uniqueness or the
noise-excluded one-realization setup.
-/
theorem
    available_selected_observable_without_observation_does_not_supply_single_realization_setup :
    (vacuousCalculationWithoutObservedRealizationModel
      |>.toObservableAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        () ()
          vacuousCalculationWithoutObservedRealizationModel.selectedObservableSector) ∧
      ¬(vacuousCalculationWithoutObservedRealizationModel
        |>.SingleRealizationEstimatorSetup) := by
  constructor
  · constructor
    · exact ⟨(), rfl⟩
    · intro _observable _selected
      exact ⟨trivial, trivial⟩
  · exact
      estimator_calculation_implication_without_setup_is_not_applicable.2.1

inductive TestRealization where
  | observed
  | alternative
deriving DecidableEq

def multipleObservedRealizations :
    PowerSpectrumSamplingVarianceContext
      Unit TestRealization Unit Unit Unit where
  selectedEnsembleModel := ()
  selectedRealization := .observed
  selectedObservable := ()
  selectedExperiment := ()
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun _ _ => ()
  ensembleTarget := fun _ _ => ()
  observedRealization := fun _ => True
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun _ _ => False
  estimatorLawCalculatedIn := fun _ _ => False
  estimatorVarianceCalculatedIn := fun _ _ => False
  positiveSamplingVarianceIn := fun _ _ => False

def multipleObservedRealizationsModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit TestRealization Unit Unit Unit :=
  multipleObservedRealizations.selectedCalculation

/--
Observedness of the selected realization is not enough for the shared
single-realization premise: a second observed realization must be excluded.
-/
theorem
    observed_selected_realization_without_uniqueness_is_not_single_realization_setup :
    multipleObservedRealizationsModel.observedRealization .observed ∧
      multipleObservedRealizationsModel.observedRealization .alternative ∧
        ¬multipleObservedRealizationsModel.SingleRealizationEstimatorSetup := by
  refine ⟨trivial, trivial, ?_⟩
  intro setup
  exact TestRealization.noConfusion
    (setup.1.2 .alternative trivial)

def calculatedLawWithoutPositiveVariance :
    PowerSpectrumSamplingVarianceContext
      Unit TestRealization Unit Unit Unit where
  selectedEnsembleModel := ()
  selectedRealization := .observed
  selectedObservable := ()
  selectedExperiment := ()
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun _ _ => ()
  ensembleTarget := fun _ _ => ()
  observedRealization := fun realization => realization = .observed
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun _ _ => True
  estimatorLawCalculatedIn := fun _ _ => True
  estimatorVarianceCalculatedIn := fun _ _ => True
  positiveSamplingVarianceIn := fun _ _ => False

def calculatedLawWithoutPositiveVarianceModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit TestRealization Unit Unit Unit :=
  calculatedLawWithoutPositiveVariance.selectedCalculation

theorem an_estimator_law_and_variance_calculation_need_not_give_positive_variance :
    calculatedLawWithoutPositiveVarianceModel.estimatorUnbiasedIn () () ∧
      calculatedLawWithoutPositiveVarianceModel.estimatorLawCalculatedIn () () ∧
        calculatedLawWithoutPositiveVarianceModel.estimatorVarianceCalculatedIn
            () () ∧
          ¬calculatedLawWithoutPositiveVarianceModel.positiveSamplingVarianceIn
              () () :=
  ⟨trivial, trivial, trivial, id⟩

def positiveVarianceLabelWithoutSamplingVariation :
    PowerSpectrumSamplingVarianceContext
      Unit TestRealization Unit Unit Unit where
  selectedEnsembleModel := ()
  selectedRealization := .observed
  selectedObservable := ()
  selectedExperiment := ()
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun _ _ => ()
  ensembleTarget := fun _ _ => ()
  observedRealization := fun realization => realization = .observed
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun _ _ => True
  estimatorLawCalculatedIn := fun _ _ => True
  estimatorVarianceCalculatedIn := fun _ _ => True
  positiveSamplingVarianceIn := fun _ _ => True

def positiveVarianceLabelWithoutSamplingVariationModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit TestRealization Unit Unit Unit :=
  positiveVarianceLabelWithoutSamplingVariation.selectedCalculation

theorem positive_variance_predicate_alone_does_not_supply_distinct_realizations :
    positiveVarianceLabelWithoutSamplingVariationModel.positiveSamplingVarianceIn
          () () ∧
      ¬positiveVarianceLabelWithoutSamplingVariationModel.DistinctPossibleEstimates := by
  refine ⟨trivial, ?_⟩
  rintro ⟨first, second, _, _, _, _, different⟩
  exact different rfl

inductive TestExperiment where
  | selected
  | untested
deriving DecidableEq

def selectedExperimentOnly :
    PowerSpectrumSamplingVarianceContext
      Unit TestRealization Unit Bool TestExperiment where
  selectedEnsembleModel := ()
  selectedRealization := .observed
  selectedObservable := ()
  selectedExperiment := .selected
  possibleRealization := fun _ _ => True
  observableAccessibleOn := fun _ _ => True
  estimateFrom := fun realization _ =>
    match realization with
    | .observed => false
    | .alternative => true
  ensembleTarget := fun _ _ => false
  observedRealization := fun realization => realization = .observed
  instrumentalNoiseExcludedAt := fun _ _ => True
  estimatorUnbiasedIn := fun experiment _ => experiment = .selected
  estimatorLawCalculatedIn := fun experiment _ => experiment = .selected
  estimatorVarianceCalculatedIn := fun experiment _ =>
    experiment = .selected
  positiveSamplingVarianceIn := fun experiment _ =>
    experiment = .selected

def selectedExperimentOnlyModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Unit TestRealization Unit Bool TestExperiment :=
  selectedExperimentOnly.selectedCalculation

theorem one_experiment_sampling_variance_does_not_transfer_to_an_untested_experiment :
    selectedExperimentOnly.EstablishedSamplingVarianceAt
        selectedExperimentOnlyModel ∧
      ¬selectedExperimentOnly.positiveSamplingVarianceIn .untested () := by
  have setup :
      selectedExperimentOnlyModel.SingleRealizationEstimatorSetup :=
    ⟨⟨rfl, fun realization observed => observed⟩,
      trivial, trivial, trivial⟩
  have calculation :
      selectedExperimentOnlyModel.EstimatorLawAndVarianceCalculation := by
    intro _
    exact
      ⟨rfl, rfl, rfl, rfl,
        .observed, .alternative, trivial, trivial, trivial, trivial,
          Bool.noConfusion⟩
  refine
    ⟨selectedExperimentOnly.setup_and_calculation_establish_sampling_variance
        rfl setup calculation,
      ?_⟩
  · intro impossible
    cases impossible

/-!
The complete route, its endpoint, and its ordinary explanation do not identify
which paper-local stochastic derivation was used.
-/
theorem
    completed_sampling_variance_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    selectedExperimentOnly.EstablishedSamplingVarianceAt
        selectedExperimentOnlyModel ∧
      selectedExperimentOnly.DirectStructuralPowerSpectrumSamplingVarianceExplanationAt
          selectedExperimentOnlyModel ∧
        ¬(selectedExperimentOnly
          |>.DirectSourceStructuralPowerSpectrumSamplingVarianceExplanationAt
            selectedExperimentOnlyModel false
              (fun derivation : Bool => derivation = true)) := by
  have established :
      selectedExperimentOnly.EstablishedSamplingVarianceAt
        selectedExperimentOnlyModel :=
    one_experiment_sampling_variance_does_not_transfer_to_an_untested_experiment.1
  have route :=
    selectedExperimentOnly
      |>.established_sampling_variance_exposes_complete_route established
  refine
    ⟨established,
      selectedExperimentOnly
        |>.applicable_route_realizes_structural_power_spectrum_sampling_variance_explanation
          route,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    selectedExperimentOnly
      |>.source_structural_power_spectrum_sampling_variance_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsRecoveryExclusion :
    PowerSpectrumSamplingVarianceInterpretation
      TestTheory TestWorld Unit TestRealization Unit Bool TestExperiment where
  theoryUsesSamplingVarianceModel := fun _ _ => True
  samplingVarianceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .exactEnsembleRecoveryExcluded
  physicalClaim := fun _ _ _ => True

theorem completed_sampling_variance_does_not_supply_theory_model_grounding :
    selectedExperimentOnly.EstablishedSamplingVarianceAt
        selectedExperimentOnlyModel ∧
      ¬selectedExperimentOnly.TheoryModelGroundingAt
        theoryRejectsRecoveryExclusion
        TestTheory.selected TestWorld.selected selectedExperimentOnlyModel := by
  refine
    ⟨one_experiment_sampling_variance_does_not_transfer_to_an_untested_experiment.1,
      ?_⟩
  intro grounding
  have excluded :=
    selectedExperimentOnly
      |>.established_sampling_variance_excludes_exact_ensemble_recovery
        one_experiment_sampling_variance_does_not_transfer_to_an_untested_experiment.1
  have transferred :=
    grounding.1.2
      PowerSpectrumSamplingVarianceClaim.exactEnsembleRecoveryExcluded
      excluded
  exact transferred.2 rfl

def allSamplingVarianceClaimsDeclaredTrue :
    PowerSpectrumSamplingVarianceInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesSamplingVarianceModel := fun _ _ => True
  samplingVarianceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_without_single_realization_setup_cannot_ground_model :
    (vacuousCalculationWithoutObservedRealization
      |>.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        vacuousCalculationWithoutObservedRealizationModel) ∧
      ¬vacuousCalculationWithoutObservedRealization.TheoryModelGroundingAt
        allSamplingVarianceClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
          vacuousCalculationWithoutObservedRealizationModel := by
  constructor
  · rfl
  · intro grounding
    exact
      (vacuousCalculationWithoutObservedRealization
        |>.theory_model_grounding_exposes_selected_setup grounding).2.1.1

def declaredSamplingVarianceGroundingWithoutTechnicalRoute :
    setupWithoutEstimatorCalculation.TheoryModelGroundingAt
      allSamplingVarianceClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected
        setupWithoutEstimatorCalculationModel := by
  apply
    setupWithoutEstimatorCalculation.theory_model_inputs_establish_grounding
      allSamplingVarianceClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected
        setupWithoutEstimatorCalculationModel
  · exact
      ⟨rfl,
        single_realization_setup_does_not_supply_estimator_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_sampling_variance_route :
    setupWithoutEstimatorCalculation.TheoryModelGroundingAt
        allSamplingVarianceClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
          setupWithoutEstimatorCalculationModel ∧
      ¬setupWithoutEstimatorCalculation.SamplingVarianceRouteApplicableAt
        setupWithoutEstimatorCalculationModel :=
  ⟨declaredSamplingVarianceGroundingWithoutTechnicalRoute,
    single_realization_setup_does_not_supply_estimator_calculation.2.2.1⟩

theorem inhabited_sampling_variance_setup_can_be_grounded_without_outputs :
    (setupWithoutEstimatorCalculation
      |>.SelectedPowerSpectrumSamplingVarianceSetupAt
        setupWithoutEstimatorCalculationModel) ∧
      setupWithoutEstimatorCalculation.TheoryModelGroundingAt
          allSamplingVarianceClaimsDeclaredTrue
          TestTheory.selected TestWorld.selected
            setupWithoutEstimatorCalculationModel ∧
        ¬setupWithoutEstimatorCalculation.SamplingVarianceRouteApplicableAt
            setupWithoutEstimatorCalculationModel ∧
          ¬(setupWithoutEstimatorCalculationModel
            |>.NonvacuousPowerSpectrumSamplingVarianceAt) := by
  refine
    ⟨⟨rfl,
        single_realization_setup_does_not_supply_estimator_calculation.1⟩,
      declaredSamplingVarianceGroundingWithoutTechnicalRoute,
      theory_model_grounding_does_not_supply_sampling_variance_route.2, ?_⟩
  intro direct
  exact direct.2.1

theorem theory_and_world_sampling_claims_do_not_reconstruct_technical_route :
    let calculation := setupWithoutEstimatorCalculationModel
    let semantic :=
      setupWithoutEstimatorCalculation.toTheoryModelContext
        allSamplingVarianceClaimsDeclaredTrue
    (∀ claim,
      semantic.theoryEntails
        (powerSpectrumSamplingVarianceTheoryAt TestTheory.selected calculation)
        claim ()) ∧
      (∀ claim,
        semantic.trueIn
          (powerSpectrumSamplingVarianceWorldAt
            TestWorld.selected calculation)
          claim ()) ∧
        ¬setupWithoutEstimatorCalculation.SamplingVarianceRouteApplicableAt
          calculation := by
  dsimp
  exact
    ⟨(fun _claim => ⟨trivial, trivial⟩),
      (fun _claim => ⟨trivial, trivial⟩),
      single_realization_setup_does_not_supply_estimator_calculation.2.2.1⟩

inductive PhysicalCosmologicalEnsemble where
  | smallAreaGaussianSky
  | fullSkyMultipoleEnsemble
deriving DecidableEq, Repr

inductive PhysicalSkyRealization where
  | observedSmallPatch
  | alternateSmallPatch
  | observedFullSky
  | alternateFullSky
deriving DecidableEq, Repr

inductive PhysicalSkyObservable where
  | patchTemperatureVariance
  | angularMultipolePower
deriving DecidableEq, Repr

inductive PhysicalSkyEstimate where
  | lowPatchEstimate
  | highPatchEstimate
  | lowMultipoleEstimate
  | highMultipoleEstimate
deriving DecidableEq, Repr

inductive PhysicalSkyExperiment where
  | smallAreaSurvey
  | fullSkyForecast
deriving DecidableEq, Repr

def physicalSmallAreaVarianceContext :
    PowerSpectrumSamplingVarianceContext
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment where
  selectedEnsembleModel := .smallAreaGaussianSky
  selectedRealization := .observedSmallPatch
  selectedObservable := .patchTemperatureVariance
  selectedExperiment := .smallAreaSurvey
  possibleRealization := fun realization ensemble =>
    match realization, ensemble with
    | .observedSmallPatch, .smallAreaGaussianSky => True
    | .alternateSmallPatch, .smallAreaGaussianSky => True
    | .observedFullSky, .fullSkyMultipoleEnsemble => True
    | .alternateFullSky, .fullSkyMultipoleEnsemble => True
    | _, _ => False
  observableAccessibleOn := fun observable realization =>
    match observable, realization with
    | .patchTemperatureVariance, .observedSmallPatch => True
    | .patchTemperatureVariance, .alternateSmallPatch => True
    | .angularMultipolePower, .observedFullSky => True
    | .angularMultipolePower, .alternateFullSky => True
    | _, _ => False
  estimateFrom := fun realization _observable =>
    match realization with
    | .observedSmallPatch => .lowPatchEstimate
    | .alternateSmallPatch => .highPatchEstimate
    | .observedFullSky => .lowMultipoleEstimate
    | .alternateFullSky => .highMultipoleEstimate
  ensembleTarget := fun ensemble _observable =>
    match ensemble with
    | .smallAreaGaussianSky => .lowPatchEstimate
    | .fullSkyMultipoleEnsemble => .lowMultipoleEstimate
  observedRealization := fun realization =>
    realization = .observedSmallPatch
  instrumentalNoiseExcludedAt := fun realization observable =>
    match realization, observable with
    | .observedSmallPatch, .patchTemperatureVariance => True
    | .observedFullSky, .angularMultipolePower => True
    | _, _ => False
  estimatorUnbiasedIn := fun experiment observable =>
    match experiment, observable with
    | .smallAreaSurvey, .patchTemperatureVariance => True
    | .fullSkyForecast, .angularMultipolePower => True
    | _, _ => False
  estimatorLawCalculatedIn := fun experiment observable =>
    match experiment, observable with
    | .smallAreaSurvey, .patchTemperatureVariance => True
    | .fullSkyForecast, .angularMultipolePower => True
    | _, _ => False
  estimatorVarianceCalculatedIn := fun experiment observable =>
    match experiment, observable with
    | .smallAreaSurvey, .patchTemperatureVariance => True
    | .fullSkyForecast, .angularMultipolePower => True
    | _, _ => False
  positiveSamplingVarianceIn := fun experiment observable =>
    match experiment, observable with
    | .smallAreaSurvey, .patchTemperatureVariance => True
    | .fullSkyForecast, .angularMultipolePower => True
    | _, _ => False

def physicalSmallAreaVarianceModel :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  physicalSmallAreaVarianceContext.selectedCalculation

def physicalNoiseFreeWithoutSamplingVarianceContext :
    PowerSpectrumSamplingVarianceContext
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  { physicalSmallAreaVarianceContext with
    positiveSamplingVarianceIn := fun experiment observable =>
      match experiment, observable with
      | .fullSkyForecast, .angularMultipolePower => True
      | _, _ => False }

def physicalNoiseFreeWithoutSamplingVarianceModel :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  physicalNoiseFreeWithoutSamplingVarianceContext.selectedCalculation

def physicalVarianceWithoutDistinctSkiesContext :
    PowerSpectrumSamplingVarianceContext
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  { physicalSmallAreaVarianceContext with
    possibleRealization := fun realization ensemble =>
      match realization, ensemble with
      | .observedSmallPatch, .smallAreaGaussianSky => True
      | .observedFullSky, .fullSkyMultipoleEnsemble => True
      | .alternateFullSky, .fullSkyMultipoleEnsemble => True
      | _, _ => False }

def physicalVarianceWithoutDistinctSkiesModel :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  physicalVarianceWithoutDistinctSkiesContext.selectedCalculation

def physicalMultipleObservedSkiesContext :
    PowerSpectrumSamplingVarianceContext
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  { physicalSmallAreaVarianceContext with
    observedRealization := fun realization =>
      realization = .observedSmallPatch ∨
        realization = .alternateSmallPatch }

def physicalMultipleObservedSkiesModel :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  physicalMultipleObservedSkiesContext.selectedCalculation

def fullSkyMultipoleVarianceControlContext :
    PowerSpectrumSamplingVarianceContext
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  { physicalSmallAreaVarianceContext with
    selectedEnsembleModel := .fullSkyMultipoleEnsemble
    selectedRealization := .observedFullSky
    selectedObservable := .angularMultipolePower
    selectedExperiment := .fullSkyForecast
    observedRealization := fun realization =>
      realization = .observedFullSky }

def fullSkyMultipoleVarianceControlModel :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment :=
  fullSkyMultipoleVarianceControlContext.selectedCalculation

theorem cosmological_sampling_distinguishes_ensembles_skies_estimates_noise_and_controls :
    physicalSmallAreaVarianceModel.model ≠
        fullSkyMultipoleVarianceControlModel.model ∧
      physicalSmallAreaVarianceModel.realization ≠
          fullSkyMultipoleVarianceControlModel.realization ∧
        physicalSmallAreaVarianceModel.observable ≠
            fullSkyMultipoleVarianceControlModel.observable ∧
          physicalSmallAreaVarianceModel.estimateFrom
              .observedSmallPatch .patchTemperatureVariance ≠
                physicalSmallAreaVarianceModel.estimateFrom
                  .alternateSmallPatch .patchTemperatureVariance ∧
            physicalNoiseFreeWithoutSamplingVarianceModel.instrumentalNoiseExcludedAt
                .observedSmallPatch .patchTemperatureVariance ∧
              ¬physicalNoiseFreeWithoutSamplingVarianceModel.positiveSamplingVarianceIn
                  .smallAreaSurvey .patchTemperatureVariance ∧
                physicalVarianceWithoutDistinctSkiesModel.positiveSamplingVarianceIn
                    .smallAreaSurvey .patchTemperatureVariance ∧
                  ¬physicalVarianceWithoutDistinctSkiesModel.DistinctPossibleEstimates ∧
                    physicalMultipleObservedSkiesModel.observedRealization
                        .alternateSmallPatch ∧
                      ¬physicalMultipleObservedSkiesModel.SelectedRealizationIsOnlyObservedAt ∧
                        physicalSmallAreaVarianceContext.EstablishedSamplingVarianceAt
                            physicalSmallAreaVarianceModel ∧
                          fullSkyMultipoleVarianceControlContext.EstablishedSamplingVarianceAt
                              fullSkyMultipoleVarianceControlModel := by
  have patchSetup :
      physicalSmallAreaVarianceModel.SingleRealizationEstimatorSetup := by
    exact ⟨⟨rfl, fun _ observed => observed⟩, trivial, trivial, trivial⟩
  have patchCalculation :
      physicalSmallAreaVarianceModel.EstimatorLawAndVarianceCalculation := by
    intro _
    exact ⟨trivial, trivial, trivial, trivial,
      .observedSmallPatch, .alternateSmallPatch,
        trivial, trivial, trivial, trivial, by decide⟩
  have fullSkySetup :
      fullSkyMultipoleVarianceControlModel.SingleRealizationEstimatorSetup := by
    exact ⟨⟨rfl, fun _ observed => observed⟩, trivial, trivial, trivial⟩
  have fullSkyCalculation :
      fullSkyMultipoleVarianceControlModel.EstimatorLawAndVarianceCalculation := by
    intro _
    exact ⟨trivial, trivial, trivial, trivial,
      .observedFullSky, .alternateFullSky,
        trivial, trivial, trivial, trivial, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change PhysicalCosmologicalEnsemble.smallAreaGaussianSky ≠
      .fullSkyMultipoleEnsemble
    decide
  · change PhysicalSkyRealization.observedSmallPatch ≠ .observedFullSky
    decide
  · change PhysicalSkyObservable.patchTemperatureVariance ≠
      .angularMultipolePower
    decide
  · change PhysicalSkyEstimate.lowPatchEstimate ≠ .highPatchEstimate
    decide
  · trivial
  · exact id
  · trivial
  · rintro ⟨first, second, firstPossible, secondPossible,
        _firstAccessible, _secondAccessible, different⟩
    cases first <;> cases second <;>
      simp_all [physicalVarianceWithoutDistinctSkiesModel,
        physicalVarianceWithoutDistinctSkiesContext,
        physicalSmallAreaVarianceContext, selectedCalculation, modelAt]
  · exact Or.inr rfl
  · intro onlyObserved
    have alternate := onlyObserved.2 .alternateSmallPatch (Or.inr rfl)
    exact PhysicalSkyRealization.noConfusion alternate
  · exact
      physicalSmallAreaVarianceContext.setup_and_calculation_establish_sampling_variance
        rfl patchSetup patchCalculation
  · exact
      fullSkyMultipoleVarianceControlContext.setup_and_calculation_establish_sampling_variance
        rfl fullSkySetup fullSkyCalculation

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalCosmologicalSamplingSource where
  | scottSrednickiWhite1993
  | knox1995
deriving DecidableEq, Repr

inductive PhysicalCosmologicalSamplingDerivation where
  | finitePatchGaussianFourthMoment
  | fullSkyGaussianChiSquare
deriving DecidableEq, Repr

inductive PhysicalCosmologicalSamplingBranch where
  | finitePatchGaussianMoments
  | circularPatchSmallAreaLimit
  | circularPatchLargeAreaApproximation
  | qualifiedIndependentPatchHeuristic
  | correlationDependentLinearScan
  | fullSkyNoiseFreeCosmicVariance
  | gaussianBeamDetectorNoise
  | conditionalInflationaryForecast
  | correctedTensorConsistency
deriving DecidableEq, Repr

inductive PhysicalCosmologicalSamplingScopeClaim where
  | finitePatchGaussianMomentVariance
  | qualifiedLargeAreaVarianceScaling
  | correlationDependentScanUncertainty
  | fullSkyNoiseFreeCosmicVariance
  | beamDeconvolvedDetectorNoise
  | conditionalInflationaryForecast
  | lowestOrderTensorConsistency
  | higherMultipoleDegeneracyResolution
  | exactInverseAreaLawForEveryPatch
  | universalIndependentPatchCounting
  | detectorNoiseEliminatesCosmicVariance
  | unconditionalInflationaryParameterMeasurement
  | fullyModeledForegroundCorrelations
  | universalTensorConsistencyRelation
  | exactCosmologicalParameterDetermination
deriving DecidableEq, Repr

/-- Source-valued audit data, kept outside the mechanism-neutral common route. -/
structure PhysicalCosmologicalSamplingReadout where
  source : PhysicalCosmologicalSamplingSource
  derivation : PhysicalCosmologicalSamplingDerivation
  branch : PhysicalCosmologicalSamplingBranch
  model :
    PowerSpectrumSamplingVarianceCalculationModel
      PhysicalCosmologicalEnsemble PhysicalSkyRealization
        PhysicalSkyObservable PhysicalSkyEstimate PhysicalSkyExperiment
  patchSolidAngleValue : Real
  patchRadiusValue : Real
  correlationAngleValue : Real
  correlationLengthsAcrossPatchValue : Real
  zeroLagCorrelationValue : Real
  ensembleMeanEstimateValue : Real
  rawSecondMomentValue : Real
  secondCorrelationIntegralValue : Real
  sampleVarianceValue : Real
  thirdCentralMomentValue : Real
  cyclicCorrelationIntegralValue : Real
  convolvedCorrelationValue : Real
  windowedMultipoleSeriesValue : Real
  scanLengthValue : Real
  effectiveSolidAngleValue : Real
  independentPatchCountValue : Nat
  normalizedVarianceRatioSquaredValue : Real
  squaredTemperatureRelativeUncertaintyValue : Real
  temperatureAmplitudeRelativeUncertaintyValue : Real
  multipoleIndexValue : Nat
  independentModeCountValue : Nat
  angularPowerValue : Real
  detectorWeightValue : Real
  beamWidthValue : Real
  detectorNoiseTermValue : Real
  estimatorVarianceValue : Real
  noiseFreeVarianceValue : Real
  comparisonBeamWidthValue : Real
  comparisonDetectorNoiseTermValue : Real
  comparisonEstimatorVarianceValue : Real
  scalarTiltForecastUncertaintyValue : Real
  tensorRatioForecastUncertaintyValue : Real
  pivotAmplitudeForecastUncertaintyValue : Real
  nuisanceTiltShiftValue : Real
  tensorRatioValue : Real
  tensorTiltValue : Real
  correctedTensorRatioValue : Real
  scalarCorrectionFactorValue : Real
  tensorCorrectionFactorValue : Real
  gaussianFluctuationsAssumed : Bool
  isotropicEnsembleAssumed : Bool
  oneObservedSkyRetained : Bool
  instrumentalNoiseExcluded : Bool
  beamAndChoppingConvolved : Bool
  unconvolvedGaussianCorrelationAssumed : Bool
  gaussianAutocorrelationApproximation : Bool
  largeAreaApproximationQualified : Bool
  independentPatchApproximationQualified : Bool
  fullSkyCoverageAssumed : Bool
  chiSquareDistributionImported : Bool
  fixedDetectorWeightComparison : Bool
  cosmologicalParametersFixed : Bool
  foregroundDegradationRetained : Bool
  realisticForegroundCorrelationsIncluded : Bool
  tensorConsistencyLowestOrderOnly : Bool
  cosmologicalConstantCorrectionRequired : Bool
  higherMultipoleDegeneracyResolutionEstablished : Bool

def PhysicalScottFinitePatchMomentsAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    readout.derivation = .finitePatchGaussianFourthMoment ∧
      readout.branch = .finitePatchGaussianMoments ∧
        readout.model = physicalSmallAreaVarianceModel ∧
          0 < readout.patchSolidAngleValue ∧
            readout.gaussianFluctuationsAssumed = true ∧
              readout.oneObservedSkyRetained = true ∧
                readout.instrumentalNoiseExcluded = true ∧
                  readout.beamAndChoppingConvolved = true ∧
                    readout.unconvolvedGaussianCorrelationAssumed = false ∧
                      readout.ensembleMeanEstimateValue =
                          readout.zeroLagCorrelationValue ∧
                        readout.rawSecondMomentValue =
                            readout.zeroLagCorrelationValue ^ 2 +
                              (2 / readout.patchSolidAngleValue ^ 2) *
                                readout.secondCorrelationIntegralValue ∧
                          readout.sampleVarianceValue =
                              readout.rawSecondMomentValue -
                                readout.ensembleMeanEstimateValue ^ 2 ∧
                            readout.sampleVarianceValue =
                                (2 / readout.patchSolidAngleValue ^ 2) *
                                  readout.secondCorrelationIntegralValue ∧
                              4 * Real.pi * readout.convolvedCorrelationValue =
                                  readout.windowedMultipoleSeriesValue ∧
                                readout.thirdCentralMomentValue =
                                    (8 / readout.patchSolidAngleValue ^ 3) *
                                      readout.cyclicCorrelationIntegralValue ∧
                                  0 < readout.sampleVarianceValue ∧
                                    0 < readout.thirdCentralMomentValue

def PhysicalScottSmallAreaLimitAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    readout.derivation = .finitePatchGaussianFourthMoment ∧
      readout.branch = .circularPatchSmallAreaLimit ∧
        readout.model = physicalSmallAreaVarianceModel ∧
          readout.patchRadiusValue = 0 ∧
            readout.patchSolidAngleValue = 0 ∧
              readout.gaussianAutocorrelationApproximation = true ∧
                0 < readout.zeroLagCorrelationValue ∧
                  readout.sampleVarianceValue =
                    2 * readout.zeroLagCorrelationValue ^ 2

def PhysicalScottLargeAreaScalingAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    readout.derivation = .finitePatchGaussianFourthMoment ∧
      readout.branch = .circularPatchLargeAreaApproximation ∧
        readout.model = physicalSmallAreaVarianceModel ∧
          0 < readout.patchSolidAngleValue ∧
            readout.patchSolidAngleValue ≤ 4 * Real.pi ∧
              0 < readout.zeroLagCorrelationValue ∧
                0 < readout.correlationAngleValue ∧
                  3 ≤ readout.correlationLengthsAcrossPatchValue ∧
                    readout.gaussianAutocorrelationApproximation = true ∧
                      readout.largeAreaApproximationQualified = true ∧
                        readout.sampleVarianceValue =
                          (1 / 2) * (4 * Real.pi / readout.patchSolidAngleValue) *
                            readout.zeroLagCorrelationValue ^ 2 *
                              readout.correlationAngleValue ^ 2

def PhysicalScottIndependentPatchHeuristicAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    readout.derivation = .finitePatchGaussianFourthMoment ∧
      readout.branch = .qualifiedIndependentPatchHeuristic ∧
        readout.model = physicalSmallAreaVarianceModel ∧
          2 ≤ readout.multipoleIndexValue ∧
            readout.multipoleIndexValue ≤ readout.independentPatchCountValue ∧
              readout.independentPatchApproximationQualified = true ∧
                readout.fullSkyCoverageAssumed = false ∧
                  readout.normalizedVarianceRatioSquaredValue =
                    (readout.multipoleIndexValue : Real) /
                      (readout.independentPatchCountValue : Real)

def PhysicalScottLinearScanAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    readout.derivation = .finitePatchGaussianFourthMoment ∧
      readout.branch = .correlationDependentLinearScan ∧
        readout.model = physicalSmallAreaVarianceModel ∧
          0 < readout.zeroLagCorrelationValue ∧
            0 < readout.correlationAngleValue ∧
              3 * readout.correlationAngleValue ≤ readout.scanLengthValue ∧
                readout.largeAreaApproximationQualified = true ∧
                  readout.sampleVarianceValue =
                      2 * readout.zeroLagCorrelationValue ^ 2 *
                        (readout.correlationAngleValue /
                          readout.scanLengthValue) * Real.sqrt Real.pi ∧
                    readout.effectiveSolidAngleValue =
                      Real.sqrt Real.pi * readout.correlationAngleValue *
                        readout.scanLengthValue

def PhysicalScottTemperatureAmplitudeInterpretationAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .scottSrednickiWhite1993 ∧
    0 < readout.squaredTemperatureRelativeUncertaintyValue ∧
      0 < readout.temperatureAmplitudeRelativeUncertaintyValue ∧
        readout.squaredTemperatureRelativeUncertaintyValue =
          2 * readout.temperatureAmplitudeRelativeUncertaintyValue

def PhysicalKnoxNoiseFreeCosmicVarianceAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .knox1995 ∧
    readout.derivation = .fullSkyGaussianChiSquare ∧
      readout.branch = .fullSkyNoiseFreeCosmicVariance ∧
        readout.model = fullSkyMultipoleVarianceControlModel ∧
          2 ≤ readout.multipoleIndexValue ∧
            readout.independentModeCountValue =
                2 * readout.multipoleIndexValue + 1 ∧
              0 < readout.angularPowerValue ∧
                readout.gaussianFluctuationsAssumed = true ∧
                  readout.isotropicEnsembleAssumed = true ∧
                    readout.fullSkyCoverageAssumed = true ∧
                      readout.chiSquareDistributionImported = true ∧
                        readout.oneObservedSkyRetained = true ∧
                          readout.instrumentalNoiseExcluded = true ∧
                            readout.noiseFreeVarianceValue =
                                (2 / (readout.independentModeCountValue : Real)) *
                                  readout.angularPowerValue ^ 2 ∧
                              readout.sampleVarianceValue =
                                  readout.noiseFreeVarianceValue ∧
                                0 < readout.noiseFreeVarianceValue

def PhysicalKnoxBeamDetectorNoiseAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .knox1995 ∧
    readout.derivation = .fullSkyGaussianChiSquare ∧
      readout.branch = .gaussianBeamDetectorNoise ∧
        readout.model = fullSkyMultipoleVarianceControlModel ∧
          2 ≤ readout.multipoleIndexValue ∧
            readout.independentModeCountValue =
                2 * readout.multipoleIndexValue + 1 ∧
              0 < readout.angularPowerValue ∧
                0 < readout.detectorWeightValue ∧
                  0 ≤ readout.beamWidthValue ∧
                    readout.detectorNoiseTermValue =
                        readout.detectorWeightValue⁻¹ *
                          Real.exp
                            ((readout.multipoleIndexValue : Real) ^ 2 *
                              readout.beamWidthValue ^ 2) ∧
                      readout.estimatorVarianceValue =
                          (2 / (readout.independentModeCountValue : Real)) *
                            (readout.angularPowerValue +
                              readout.detectorNoiseTermValue) ^ 2 ∧
                        readout.comparisonDetectorNoiseTermValue =
                            readout.detectorWeightValue⁻¹ *
                              Real.exp
                                ((readout.multipoleIndexValue : Real) ^ 2 *
                                  readout.comparisonBeamWidthValue ^ 2) ∧
                          readout.comparisonEstimatorVarianceValue =
                              (2 / (readout.independentModeCountValue : Real)) *
                                (readout.angularPowerValue +
                                  readout.comparisonDetectorNoiseTermValue) ^ 2 ∧
                            readout.beamWidthValue <
                                readout.comparisonBeamWidthValue ∧
                              readout.fixedDetectorWeightComparison = true ∧
                                readout.foregroundDegradationRetained = true ∧
                                  readout.realisticForegroundCorrelationsIncluded = false

def PhysicalKnoxConditionalForecastAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .knox1995 ∧
    readout.derivation = .fullSkyGaussianChiSquare ∧
      readout.branch = .conditionalInflationaryForecast ∧
        readout.model = fullSkyMultipoleVarianceControlModel ∧
          readout.fullSkyCoverageAssumed = true ∧
            readout.cosmologicalParametersFixed = true ∧
              readout.scalarTiltForecastUncertaintyValue = 16 / 1000 ∧
                readout.tensorRatioForecastUncertaintyValue = 11 / 100 ∧
                  readout.pivotAmplitudeForecastUncertaintyValue = 3 / 1000 ∧
                    readout.scalarTiltForecastUncertaintyValue <
                        readout.nuisanceTiltShiftValue ∧
                      readout.foregroundDegradationRetained = true ∧
                        readout.realisticForegroundCorrelationsIncluded = false ∧
                          readout.higherMultipoleDegeneracyResolutionEstablished = false

def PhysicalKnoxCorrectedTensorConsistencyAt
    (readout : PhysicalCosmologicalSamplingReadout) : Prop :=
  readout.source = .knox1995 ∧
    readout.derivation = .fullSkyGaussianChiSquare ∧
      readout.branch = .correctedTensorConsistency ∧
        readout.model = fullSkyMultipoleVarianceControlModel ∧
          readout.tensorConsistencyLowestOrderOnly = true ∧
            readout.cosmologicalConstantCorrectionRequired = true ∧
              0 < readout.scalarCorrectionFactorValue ∧
                0 < readout.tensorCorrectionFactorValue ∧
                  readout.tensorRatioValue = -7 * readout.tensorTiltValue ∧
                    readout.correctedTensorRatioValue =
                        -7 *
                          (readout.tensorCorrectionFactorValue /
                            readout.scalarCorrectionFactorValue) *
                            readout.tensorTiltValue ∧
                      readout.correctedTensorRatioValue ≠
                        readout.tensorRatioValue

def physicalScottFinitePatchReadout :
    PhysicalCosmologicalSamplingReadout where
  source := .scottSrednickiWhite1993
  derivation := .finitePatchGaussianFourthMoment
  branch := .finitePatchGaussianMoments
  model := physicalSmallAreaVarianceModel
  patchSolidAngleValue := 2
  patchRadiusValue := 1
  correlationAngleValue := 1 / 10
  correlationLengthsAcrossPatchValue := 4
  zeroLagCorrelationValue := 1
  ensembleMeanEstimateValue := 1
  rawSecondMomentValue := 2
  secondCorrelationIntegralValue := 2
  sampleVarianceValue := 1
  thirdCentralMomentValue := 1
  cyclicCorrelationIntegralValue := 1
  convolvedCorrelationValue := 1
  windowedMultipoleSeriesValue := 4 * Real.pi
  scanLengthValue := 1
  effectiveSolidAngleValue := (1 / 10) * Real.sqrt Real.pi
  independentPatchCountValue := 4
  normalizedVarianceRatioSquaredValue := 1 / 2
  squaredTemperatureRelativeUncertaintyValue := 1 / 2
  temperatureAmplitudeRelativeUncertaintyValue := 1 / 4
  multipoleIndexValue := 2
  independentModeCountValue := 5
  angularPowerValue := 1
  detectorWeightValue := 1
  beamWidthValue := 0
  detectorNoiseTermValue := 1
  estimatorVarianceValue := 8 / 5
  noiseFreeVarianceValue := 2 / 5
  comparisonBeamWidthValue := 1
  comparisonDetectorNoiseTermValue := Real.exp 4
  comparisonEstimatorVarianceValue := (2 / 5) * (1 + Real.exp 4) ^ 2
  scalarTiltForecastUncertaintyValue := 16 / 1000
  tensorRatioForecastUncertaintyValue := 11 / 100
  pivotAmplitudeForecastUncertaintyValue := 3 / 1000
  nuisanceTiltShiftValue := 1 / 20
  tensorRatioValue := 1
  tensorTiltValue := -(1 / 7)
  correctedTensorRatioValue := 1 / 2
  scalarCorrectionFactorValue := 2
  tensorCorrectionFactorValue := 1
  gaussianFluctuationsAssumed := true
  isotropicEnsembleAssumed := false
  oneObservedSkyRetained := true
  instrumentalNoiseExcluded := true
  beamAndChoppingConvolved := true
  unconvolvedGaussianCorrelationAssumed := false
  gaussianAutocorrelationApproximation := false
  largeAreaApproximationQualified := false
  independentPatchApproximationQualified := false
  fullSkyCoverageAssumed := false
  chiSquareDistributionImported := false
  fixedDetectorWeightComparison := false
  cosmologicalParametersFixed := false
  foregroundDegradationRetained := false
  realisticForegroundCorrelationsIncluded := false
  tensorConsistencyLowestOrderOnly := false
  cosmologicalConstantCorrectionRequired := false
  higherMultipoleDegeneracyResolutionEstablished := false

def physicalScottSmallAreaLimitReadout :=
  { physicalScottFinitePatchReadout with
    branch := .circularPatchSmallAreaLimit
    patchSolidAngleValue := 0
    patchRadiusValue := 0
    sampleVarianceValue := 2
    gaussianAutocorrelationApproximation := true }

def physicalScottLargeAreaReadout :=
  { physicalScottFinitePatchReadout with
    branch := .circularPatchLargeAreaApproximation
    patchSolidAngleValue := 4 * Real.pi
    sampleVarianceValue := 1 / 200
    gaussianAutocorrelationApproximation := true
    largeAreaApproximationQualified := true }

def physicalScottIndependentPatchReadout :=
  { physicalScottFinitePatchReadout with
    branch := .qualifiedIndependentPatchHeuristic
    independentPatchApproximationQualified := true }

def physicalScottLinearScanReadout :=
  { physicalScottFinitePatchReadout with
    branch := .correlationDependentLinearScan
    sampleVarianceValue := (1 / 5) * Real.sqrt Real.pi
    largeAreaApproximationQualified := true }

def physicalScottAlternateLinearScanReadout :=
  { physicalScottLinearScanReadout with
    correlationAngleValue := 1 / 5
    sampleVarianceValue := (2 / 5) * Real.sqrt Real.pi
    effectiveSolidAngleValue := (1 / 5) * Real.sqrt Real.pi }

def physicalKnoxNoiseFreeReadout :=
  { physicalScottFinitePatchReadout with
    source := .knox1995
    derivation := .fullSkyGaussianChiSquare
    branch := .fullSkyNoiseFreeCosmicVariance
    model := fullSkyMultipoleVarianceControlModel
    sampleVarianceValue := 2 / 5
    isotropicEnsembleAssumed := true
    fullSkyCoverageAssumed := true
    chiSquareDistributionImported := true
    beamAndChoppingConvolved := false
    foregroundDegradationRetained := true }

def physicalKnoxBeamNoiseReadout :=
  { physicalKnoxNoiseFreeReadout with
    branch := .gaussianBeamDetectorNoise
    instrumentalNoiseExcluded := false
    fixedDetectorWeightComparison := true }

def physicalKnoxConditionalForecastReadout :=
  { physicalKnoxNoiseFreeReadout with
    branch := .conditionalInflationaryForecast
    cosmologicalParametersFixed := true }

def physicalKnoxCorrectedTensorReadout :=
  { physicalKnoxNoiseFreeReadout with
    branch := .correctedTensorConsistency
    tensorConsistencyLowestOrderOnly := true
    cosmologicalConstantCorrectionRequired := true }

def physicalScottGaussianPremiseErasedControl :=
  { physicalScottFinitePatchReadout with gaussianFluctuationsAssumed := false }

def physicalScottFourthMomentCoefficientErasedControl :=
  { physicalScottFinitePatchReadout with rawSecondMomentValue := 3 }

def physicalScottCentralMomentSubtractionErasedControl :=
  { physicalScottFinitePatchReadout with sampleVarianceValue := 2 }

def physicalScottWindowNormalizationErasedControl :=
  { physicalScottFinitePatchReadout with windowedMultipoleSeriesValue := 0 }

def physicalScottBeamConvolutionErasedControl :=
  { physicalScottFinitePatchReadout with beamAndChoppingConvolved := false }

def physicalScottUnconvolvedGaussianClaimedControl :=
  { physicalScottFinitePatchReadout with
    unconvolvedGaussianCorrelationAssumed := true }

def physicalScottThirdCentralMomentErasedControl :=
  { physicalScottFinitePatchReadout with thirdCentralMomentValue := 0 }

def physicalScottLargeAreaQualificationErasedControl :=
  { physicalScottLargeAreaReadout with
    largeAreaApproximationQualified := false }

def physicalScottInsufficientCorrelationLengthsControl :=
  { physicalScottLargeAreaReadout with
    correlationLengthsAcrossPatchValue := 1 }

def physicalScottLargeAreaCoefficientAlteredControl :=
  { physicalScottLargeAreaReadout with sampleVarianceValue := 1 / 100 }

def physicalScottIndependentPatchQualificationErasedControl :=
  { physicalScottIndependentPatchReadout with
    independentPatchApproximationQualified := false }

def physicalScottScanCorrelationDependenceErasedControl :=
  { physicalScottAlternateLinearScanReadout with
    effectiveSolidAngleValue := (1 / 10) * Real.sqrt Real.pi }

def physicalScottVarianceAndAmplitudeConflatedControl :=
  { physicalScottFinitePatchReadout with
    temperatureAmplitudeRelativeUncertaintyValue := 1 / 2 }

def physicalKnoxMultipoleModeCountErasedControl :=
  { physicalKnoxNoiseFreeReadout with independentModeCountValue := 4 }

def physicalKnoxGaussianPremiseErasedControl :=
  { physicalKnoxNoiseFreeReadout with gaussianFluctuationsAssumed := false }

def physicalKnoxIsotropicEnsembleErasedControl :=
  { physicalKnoxNoiseFreeReadout with isotropicEnsembleAssumed := false }

def physicalKnoxFullSkyCoverageErasedControl :=
  { physicalKnoxNoiseFreeReadout with fullSkyCoverageAssumed := false }

def physicalKnoxChiSquareLawErasedControl :=
  { physicalKnoxNoiseFreeReadout with chiSquareDistributionImported := false }

def physicalKnoxResidualCosmicVarianceErasedControl :=
  { physicalKnoxNoiseFreeReadout with
    noiseFreeVarianceValue := 0
    sampleVarianceValue := 0 }

def physicalKnoxSingleObservedSkyErasedControl :=
  { physicalKnoxNoiseFreeReadout with oneObservedSkyRetained := false }

def physicalKnoxDetectorWeightErasedControl :=
  { physicalKnoxBeamNoiseReadout with detectorWeightValue := 0 }

def physicalKnoxBeamDeconvolutionErasedControl :=
  { physicalKnoxBeamNoiseReadout with detectorNoiseTermValue := 0 }

def physicalKnoxFixedWeightComparisonErasedControl :=
  { physicalKnoxBeamNoiseReadout with fixedDetectorWeightComparison := false }

def physicalKnoxForegroundCorrelationsClaimedControl :=
  { physicalKnoxBeamNoiseReadout with
    realisticForegroundCorrelationsIncluded := true }

def physicalKnoxFixedCosmologyErasedControl :=
  { physicalKnoxConditionalForecastReadout with
    cosmologicalParametersFixed := false }

def physicalKnoxNuisanceDominanceErasedControl :=
  { physicalKnoxConditionalForecastReadout with
    nuisanceTiltShiftValue := 1 / 100 }

def physicalKnoxHigherMultipoleResolutionClaimedControl :=
  { physicalKnoxConditionalForecastReadout with
    higherMultipoleDegeneracyResolutionEstablished := true }

def physicalKnoxTensorOrderQualificationErasedControl :=
  { physicalKnoxCorrectedTensorReadout with
    tensorConsistencyLowestOrderOnly := false }

def physicalKnoxCosmologicalCorrectionErasedControl :=
  { physicalKnoxCorrectedTensorReadout with
    correctedTensorRatioValue := 1 }

def physicalCosmologicalSamplingPossibility :
    PossibilityStatusContext
      PhysicalCosmologicalSamplingScopeClaim
        PhysicalCosmologicalSamplingSource where
  consideredPossibleAt
    | .higherMultipoleDegeneracyResolution, .knox1995 => True
    | _, _ => False

def physicalCosmologicalSamplingEstablishment :
    EstablishmentStatusContext
      PhysicalCosmologicalSamplingScopeClaim
        PhysicalCosmologicalSamplingSource where
  establishedAt
    | .finitePatchGaussianMomentVariance, .scottSrednickiWhite1993 => True
    | .qualifiedLargeAreaVarianceScaling, .scottSrednickiWhite1993 => True
    | .correlationDependentScanUncertainty,
        .scottSrednickiWhite1993 => True
    | .fullSkyNoiseFreeCosmicVariance, .knox1995 => True
    | .beamDeconvolvedDetectorNoise, .knox1995 => True
    | .conditionalInflationaryForecast, .knox1995 => True
    | .lowestOrderTensorConsistency, .knox1995 => True
    | _, _ => False

theorem physical_scott_finite_patch_gaussian_moments_are_nonvacuous :
    PhysicalScottFinitePatchMomentsAt physicalScottFinitePatchReadout ∧
      PhysicalScottTemperatureAmplitudeInterpretationAt
          physicalScottFinitePatchReadout ∧
        physicalScottFinitePatchReadout.rawSecondMomentValue = 2 ∧
          physicalScottFinitePatchReadout.sampleVarianceValue = 1 ∧
            physicalScottFinitePatchReadout.thirdCentralMomentValue = 1 := by
  norm_num [PhysicalScottFinitePatchMomentsAt,
    PhysicalScottTemperatureAmplitudeInterpretationAt,
    physicalScottFinitePatchReadout]
  all_goals rfl

theorem physical_scott_small_and_large_patch_limits_are_distinct :
    PhysicalScottSmallAreaLimitAt physicalScottSmallAreaLimitReadout ∧
      PhysicalScottLargeAreaScalingAt physicalScottLargeAreaReadout ∧
        physicalScottSmallAreaLimitReadout.sampleVarianceValue = 2 ∧
          physicalScottLargeAreaReadout.sampleVarianceValue = 1 / 200 := by
  norm_num [PhysicalScottSmallAreaLimitAt, PhysicalScottLargeAreaScalingAt,
    physicalScottSmallAreaLimitReadout, physicalScottLargeAreaReadout,
    physicalScottFinitePatchReadout, Real.pi_pos, Real.pi_ne_zero]

theorem physical_scott_independent_patch_heuristic_is_qualified :
    PhysicalScottIndependentPatchHeuristicAt
        physicalScottIndependentPatchReadout ∧
      ¬physicalScottFinitePatchReadout.independentPatchApproximationQualified := by
  norm_num [PhysicalScottIndependentPatchHeuristicAt,
    physicalScottIndependentPatchReadout, physicalScottFinitePatchReadout]

theorem physical_scott_linear_scan_depends_on_cosmological_correlation_angle :
    PhysicalScottLinearScanAt physicalScottLinearScanReadout ∧
      PhysicalScottLinearScanAt physicalScottAlternateLinearScanReadout ∧
        physicalScottLinearScanReadout.scanLengthValue =
            physicalScottAlternateLinearScanReadout.scanLengthValue ∧
          physicalScottLinearScanReadout.correlationAngleValue ≠
              physicalScottAlternateLinearScanReadout.correlationAngleValue ∧
            physicalScottLinearScanReadout.effectiveSolidAngleValue ≠
                physicalScottAlternateLinearScanReadout.effectiveSolidAngleValue ∧
              physicalScottLinearScanReadout.sampleVarianceValue ≠
                physicalScottAlternateLinearScanReadout.sampleVarianceValue := by
  have positiveSquareRoot : 0 < Real.sqrt Real.pi :=
    Real.sqrt_pos.2 Real.pi_pos
  norm_num [PhysicalScottLinearScanAt, physicalScottAlternateLinearScanReadout,
    physicalScottLinearScanReadout, physicalScottFinitePatchReadout]
  simp [positiveSquareRoot.ne', mul_comm]

theorem physical_knox_noise_free_full_sky_cosmic_variance_is_positive :
    PhysicalKnoxNoiseFreeCosmicVarianceAt physicalKnoxNoiseFreeReadout ∧
      physicalKnoxNoiseFreeReadout.independentModeCountValue = 5 ∧
        physicalKnoxNoiseFreeReadout.noiseFreeVarianceValue = 2 / 5 ∧
          0 < physicalKnoxNoiseFreeReadout.noiseFreeVarianceValue := by
  norm_num [PhysicalKnoxNoiseFreeCosmicVarianceAt,
    physicalKnoxNoiseFreeReadout, physicalScottFinitePatchReadout]

theorem physical_knox_beam_deconvolution_retains_finite_detector_noise :
    PhysicalKnoxBeamDetectorNoiseAt physicalKnoxBeamNoiseReadout ∧
      physicalKnoxBeamNoiseReadout.detectorNoiseTermValue = 1 ∧
        physicalKnoxBeamNoiseReadout.estimatorVarianceValue = 8 / 5 ∧
          physicalKnoxNoiseFreeReadout.noiseFreeVarianceValue <
            physicalKnoxBeamNoiseReadout.estimatorVarianceValue := by
  norm_num [PhysicalKnoxBeamDetectorNoiseAt, physicalKnoxBeamNoiseReadout,
    physicalKnoxNoiseFreeReadout, physicalScottFinitePatchReadout]

theorem physical_knox_smaller_beam_at_fixed_detector_weight_is_better :
    PhysicalKnoxBeamDetectorNoiseAt physicalKnoxBeamNoiseReadout ∧
      physicalKnoxBeamNoiseReadout.beamWidthValue <
          physicalKnoxBeamNoiseReadout.comparisonBeamWidthValue ∧
        physicalKnoxBeamNoiseReadout.estimatorVarianceValue <
          physicalKnoxBeamNoiseReadout.comparisonEstimatorVarianceValue := by
  refine ⟨physical_knox_beam_deconvolution_retains_finite_detector_noise.1,
    ?_, ?_⟩
  · norm_num [physicalKnoxBeamNoiseReadout, physicalKnoxNoiseFreeReadout,
      physicalScottFinitePatchReadout]
  · have exponentialGreaterThanOne : 1 < Real.exp (4 : Real) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    norm_num [physicalKnoxBeamNoiseReadout, physicalKnoxNoiseFreeReadout,
      physicalScottFinitePatchReadout]
    nlinarith [sq_nonneg (Real.exp (4 : Real) - 1)]

theorem physical_knox_forecast_precision_is_conditional_and_nuisance_limited :
    PhysicalKnoxConditionalForecastAt physicalKnoxConditionalForecastReadout ∧
      physicalKnoxConditionalForecastReadout.scalarTiltForecastUncertaintyValue =
          16 / 1000 ∧
        physicalKnoxConditionalForecastReadout.scalarTiltForecastUncertaintyValue <
          physicalKnoxConditionalForecastReadout.nuisanceTiltShiftValue := by
  norm_num [PhysicalKnoxConditionalForecastAt,
    physicalKnoxConditionalForecastReadout, physicalKnoxNoiseFreeReadout,
    physicalScottFinitePatchReadout]

theorem physical_knox_tensor_consistency_retains_cosmological_correction :
    PhysicalKnoxCorrectedTensorConsistencyAt physicalKnoxCorrectedTensorReadout ∧
      physicalKnoxCorrectedTensorReadout.tensorRatioValue = 1 ∧
        physicalKnoxCorrectedTensorReadout.correctedTensorRatioValue = 1 / 2 := by
  norm_num [PhysicalKnoxCorrectedTensorConsistencyAt,
    physicalKnoxCorrectedTensorReadout, physicalKnoxNoiseFreeReadout,
    physicalScottFinitePatchReadout]
  all_goals rfl

theorem scott_gaussian_moments_window_convolution_and_skewness_are_independent :
    PhysicalScottFinitePatchMomentsAt physicalScottFinitePatchReadout ∧
      ¬PhysicalScottFinitePatchMomentsAt
          physicalScottGaussianPremiseErasedControl ∧
        ¬PhysicalScottFinitePatchMomentsAt
            physicalScottFourthMomentCoefficientErasedControl ∧
          ¬PhysicalScottFinitePatchMomentsAt
              physicalScottCentralMomentSubtractionErasedControl ∧
            ¬PhysicalScottFinitePatchMomentsAt
                physicalScottWindowNormalizationErasedControl ∧
              ¬PhysicalScottFinitePatchMomentsAt
                  physicalScottBeamConvolutionErasedControl ∧
                ¬PhysicalScottFinitePatchMomentsAt
                    physicalScottUnconvolvedGaussianClaimedControl ∧
                  ¬PhysicalScottFinitePatchMomentsAt
                    physicalScottThirdCentralMomentErasedControl := by
  norm_num [PhysicalScottFinitePatchMomentsAt,
    physicalScottGaussianPremiseErasedControl,
    physicalScottFourthMomentCoefficientErasedControl,
    physicalScottCentralMomentSubtractionErasedControl,
    physicalScottWindowNormalizationErasedControl,
    physicalScottBeamConvolutionErasedControl,
    physicalScottUnconvolvedGaussianClaimedControl,
    physicalScottThirdCentralMomentErasedControl,
    physicalScottFinitePatchReadout, Real.pi_ne_zero]
  all_goals rfl

theorem scott_patch_regimes_scan_area_and_amplitude_interpretation_are_independent :
    PhysicalScottLargeAreaScalingAt physicalScottLargeAreaReadout ∧
      ¬PhysicalScottLargeAreaScalingAt
          physicalScottLargeAreaQualificationErasedControl ∧
        ¬PhysicalScottLargeAreaScalingAt
            physicalScottInsufficientCorrelationLengthsControl ∧
          ¬PhysicalScottLargeAreaScalingAt
              physicalScottLargeAreaCoefficientAlteredControl ∧
            PhysicalScottIndependentPatchHeuristicAt
                physicalScottIndependentPatchReadout ∧
              ¬PhysicalScottIndependentPatchHeuristicAt
                  physicalScottIndependentPatchQualificationErasedControl ∧
                ¬PhysicalScottLinearScanAt
                    physicalScottScanCorrelationDependenceErasedControl ∧
                  ¬PhysicalScottTemperatureAmplitudeInterpretationAt
                    physicalScottVarianceAndAmplitudeConflatedControl := by
  have positiveSquareRoot : 0 < Real.sqrt Real.pi :=
    Real.sqrt_pos.2 Real.pi_pos
  norm_num [PhysicalScottLargeAreaScalingAt,
    PhysicalScottIndependentPatchHeuristicAt, PhysicalScottLinearScanAt,
    PhysicalScottTemperatureAmplitudeInterpretationAt,
    physicalScottLargeAreaQualificationErasedControl,
    physicalScottInsufficientCorrelationLengthsControl,
    physicalScottLargeAreaCoefficientAlteredControl,
    physicalScottIndependentPatchQualificationErasedControl,
    physicalScottScanCorrelationDependenceErasedControl,
    physicalScottVarianceAndAmplitudeConflatedControl,
    physicalScottAlternateLinearScanReadout, physicalScottLinearScanReadout,
    physicalScottIndependentPatchReadout, physicalScottLargeAreaReadout,
    physicalScottFinitePatchReadout, Real.pi_pos, Real.pi_ne_zero]
  constructor
  · intro equalAreas
    nlinarith
  · change (1 : Real) / 2 ≠ 1
    norm_num

theorem knox_full_sky_modes_gaussianity_and_residual_variance_are_independent :
    PhysicalKnoxNoiseFreeCosmicVarianceAt physicalKnoxNoiseFreeReadout ∧
      ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
          physicalKnoxMultipoleModeCountErasedControl ∧
        ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
            physicalKnoxGaussianPremiseErasedControl ∧
          ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
              physicalKnoxIsotropicEnsembleErasedControl ∧
            ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
                physicalKnoxFullSkyCoverageErasedControl ∧
              ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
                  physicalKnoxChiSquareLawErasedControl ∧
                ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
                    physicalKnoxResidualCosmicVarianceErasedControl ∧
                  ¬PhysicalKnoxNoiseFreeCosmicVarianceAt
                    physicalKnoxSingleObservedSkyErasedControl := by
  norm_num [PhysicalKnoxNoiseFreeCosmicVarianceAt,
    physicalKnoxMultipoleModeCountErasedControl,
    physicalKnoxGaussianPremiseErasedControl,
    physicalKnoxIsotropicEnsembleErasedControl,
    physicalKnoxFullSkyCoverageErasedControl,
    physicalKnoxChiSquareLawErasedControl,
    physicalKnoxResidualCosmicVarianceErasedControl,
    physicalKnoxSingleObservedSkyErasedControl,
    physicalKnoxNoiseFreeReadout, physicalScottFinitePatchReadout]

theorem knox_detector_weight_beam_and_foreground_qualification_are_independent :
    PhysicalKnoxBeamDetectorNoiseAt physicalKnoxBeamNoiseReadout ∧
      ¬PhysicalKnoxBeamDetectorNoiseAt physicalKnoxDetectorWeightErasedControl ∧
        ¬PhysicalKnoxBeamDetectorNoiseAt
            physicalKnoxBeamDeconvolutionErasedControl ∧
          ¬PhysicalKnoxBeamDetectorNoiseAt
              physicalKnoxFixedWeightComparisonErasedControl ∧
            ¬PhysicalKnoxBeamDetectorNoiseAt
              physicalKnoxForegroundCorrelationsClaimedControl := by
  norm_num [PhysicalKnoxBeamDetectorNoiseAt,
    physicalKnoxDetectorWeightErasedControl,
    physicalKnoxBeamDeconvolutionErasedControl,
    physicalKnoxFixedWeightComparisonErasedControl,
    physicalKnoxForegroundCorrelationsClaimedControl,
    physicalKnoxBeamNoiseReadout, physicalKnoxNoiseFreeReadout,
    physicalScottFinitePatchReadout]

theorem knox_forecast_nuisance_tensor_order_and_correction_are_independent :
    PhysicalKnoxConditionalForecastAt physicalKnoxConditionalForecastReadout ∧
      ¬PhysicalKnoxConditionalForecastAt physicalKnoxFixedCosmologyErasedControl ∧
        ¬PhysicalKnoxConditionalForecastAt
            physicalKnoxNuisanceDominanceErasedControl ∧
          ¬PhysicalKnoxConditionalForecastAt
              physicalKnoxHigherMultipoleResolutionClaimedControl ∧
            PhysicalKnoxCorrectedTensorConsistencyAt
                physicalKnoxCorrectedTensorReadout ∧
              ¬PhysicalKnoxCorrectedTensorConsistencyAt
                  physicalKnoxTensorOrderQualificationErasedControl ∧
                ¬PhysicalKnoxCorrectedTensorConsistencyAt
                  physicalKnoxCosmologicalCorrectionErasedControl := by
  norm_num [PhysicalKnoxConditionalForecastAt,
    PhysicalKnoxCorrectedTensorConsistencyAt,
    physicalKnoxFixedCosmologyErasedControl,
    physicalKnoxNuisanceDominanceErasedControl,
    physicalKnoxHigherMultipoleResolutionClaimedControl,
    physicalKnoxTensorOrderQualificationErasedControl,
    physicalKnoxCosmologicalCorrectionErasedControl,
    physicalKnoxCorrectedTensorReadout,
    physicalKnoxConditionalForecastReadout, physicalKnoxNoiseFreeReadout,
    physicalScottFinitePatchReadout]
  all_goals rfl

theorem cosmological_sampling_source_overclaims_remain_epistemically_unestablished :
    ¬physicalCosmologicalSamplingEstablishment.establishedAt
        .exactInverseAreaLawForEveryPatch .scottSrednickiWhite1993 ∧
      ¬physicalCosmologicalSamplingEstablishment.establishedAt
          .universalIndependentPatchCounting .scottSrednickiWhite1993 ∧
        ¬physicalCosmologicalSamplingEstablishment.establishedAt
            .detectorNoiseEliminatesCosmicVariance .knox1995 ∧
          ¬physicalCosmologicalSamplingEstablishment.establishedAt
              .unconditionalInflationaryParameterMeasurement .knox1995 ∧
            ¬physicalCosmologicalSamplingEstablishment.establishedAt
                .fullyModeledForegroundCorrelations .knox1995 ∧
              ¬physicalCosmologicalSamplingEstablishment.establishedAt
                  .universalTensorConsistencyRelation .knox1995 ∧
                ¬physicalCosmologicalSamplingEstablishment.establishedAt
                    .exactCosmologicalParameterDetermination .knox1995 ∧
                  physicalCosmologicalSamplingPossibility.TentativeAt
                    physicalCosmologicalSamplingEstablishment
                      .higherMultipoleDegeneracyResolution .knox1995 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCosmologicalSamplingPossibility,
    physicalCosmologicalSamplingEstablishment]

theorem
    sampling_sources_distinguish_finite_patch_moments_full_sky_modes_beams_and_forecast_scope :
    PhysicalScottFinitePatchMomentsAt physicalScottFinitePatchReadout ∧
      PhysicalScottSmallAreaLimitAt physicalScottSmallAreaLimitReadout ∧
        PhysicalScottLargeAreaScalingAt physicalScottLargeAreaReadout ∧
          PhysicalScottIndependentPatchHeuristicAt
              physicalScottIndependentPatchReadout ∧
            PhysicalScottLinearScanAt physicalScottLinearScanReadout ∧
              physicalScottLinearScanReadout.effectiveSolidAngleValue ≠
                  physicalScottAlternateLinearScanReadout.effectiveSolidAngleValue ∧
                PhysicalKnoxNoiseFreeCosmicVarianceAt
                    physicalKnoxNoiseFreeReadout ∧
                  PhysicalKnoxBeamDetectorNoiseAt physicalKnoxBeamNoiseReadout ∧
                    physicalKnoxBeamNoiseReadout.estimatorVarianceValue <
                        physicalKnoxBeamNoiseReadout.comparisonEstimatorVarianceValue ∧
                      PhysicalKnoxConditionalForecastAt
                          physicalKnoxConditionalForecastReadout ∧
                        PhysicalKnoxCorrectedTensorConsistencyAt
                            physicalKnoxCorrectedTensorReadout ∧
                          ¬physicalCosmologicalSamplingEstablishment.establishedAt
                              .unconditionalInflationaryParameterMeasurement
                                .knox1995 ∧
                            physicalCosmologicalSamplingPossibility.TentativeAt
                              physicalCosmologicalSamplingEstablishment
                                .higherMultipoleDegeneracyResolution .knox1995 := by
  refine ⟨physical_scott_finite_patch_gaussian_moments_are_nonvacuous.1,
    physical_scott_small_and_large_patch_limits_are_distinct.1,
    physical_scott_small_and_large_patch_limits_are_distinct.2.1,
    physical_scott_independent_patch_heuristic_is_qualified.1,
    physical_scott_linear_scan_depends_on_cosmological_correlation_angle.1,
    physical_scott_linear_scan_depends_on_cosmological_correlation_angle.2.2.2.2.1,
    physical_knox_noise_free_full_sky_cosmic_variance_is_positive.1,
    physical_knox_beam_deconvolution_retains_finite_detector_noise.1,
    physical_knox_smaller_beam_at_fixed_detector_weight_is_better.2.2,
    physical_knox_forecast_precision_is_conditional_and_nuisance_limited.1,
    physical_knox_tensor_consistency_retains_cosmological_correction.1,
    cosmological_sampling_source_overclaims_remain_epistemically_unestablished.2.2.2.1,
    cosmological_sampling_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.2⟩

end

end Countermodels

namespace ModelSensitivity

def retainedContext :
    PowerSpectrumSamplingVarianceContext Bool Bool Bool Bool Bool where
  selectedEnsembleModel := false
  selectedRealization := false
  selectedObservable := false
  selectedExperiment := false
  possibleRealization := fun _realization model => model = false
  observableAccessibleOn := fun observable _realization => observable = false
  estimateFrom := fun realization _observable => realization
  ensembleTarget := fun model observable => model || observable
  observedRealization := fun realization => realization = false
  instrumentalNoiseExcludedAt :=
    fun realization observable =>
      realization = false ∧ observable = false
  estimatorUnbiasedIn :=
    fun experiment observable =>
      experiment = false ∧ observable = false
  estimatorLawCalculatedIn :=
    fun experiment observable =>
      experiment = false ∧ observable = false
  estimatorVarianceCalculatedIn :=
    fun experiment observable =>
      experiment = false ∧ observable = false
  positiveSamplingVarianceIn :=
    fun experiment observable =>
      experiment = false ∧ observable = false

def retainedModel :
    PowerSpectrumSamplingVarianceCalculationModel
      Bool Bool Bool Bool Bool :=
  retainedContext.selectedCalculation

def changedModel := { retainedModel with model := true }
def changedRealization := { retainedModel with realization := true }
def changedObservable := { retainedModel with observable := true }
def changedExperiment := { retainedModel with experiment := true }

def changedPossibleRealization :=
  { retainedModel with possibleRealization := fun _ _ => False }

def changedObservableAccessibleOn :=
  { retainedModel with observableAccessibleOn := fun _ _ => False }

def changedEstimateFrom :=
  { retainedModel with estimateFrom := fun _ _ => true }

def changedEnsembleTarget :=
  { retainedModel with ensembleTarget := fun _ _ => true }

def changedObservedRealization :=
  { retainedModel with observedRealization := fun _ => False }

def changedInstrumentalNoiseExcludedAt :=
  { retainedModel with instrumentalNoiseExcludedAt := fun _ _ => False }

def changedEstimatorUnbiasedIn :=
  { retainedModel with estimatorUnbiasedIn := fun _ _ => False }

def changedEstimatorLawCalculatedIn :=
  { retainedModel with estimatorLawCalculatedIn := fun _ _ => False }

def changedEstimatorVarianceCalculatedIn :=
  { retainedModel with estimatorVarianceCalculatedIn := fun _ _ => False }

def changedPositiveSamplingVarianceIn :=
  { retainedModel with positiveSamplingVarianceIn := fun _ _ => False }

theorem selected_indices_are_retained :
    (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        changedModel) ∧
      (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        changedRealization) ∧
        (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
          changedObservable) ∧
          ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
            changedExperiment := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      PowerSpectrumSamplingVarianceCalculationModel.model selected
    simp [changedModel, retainedModel, retainedContext, selectedCalculation,
      modelAt] at changed
  · intro selected
    have changed := congrArg
      PowerSpectrumSamplingVarianceCalculationModel.realization selected
    simp [changedRealization, retainedModel, retainedContext,
      selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg
      PowerSpectrumSamplingVarianceCalculationModel.observable selected
    simp [changedObservable, retainedModel, retainedContext,
      selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg
      PowerSpectrumSamplingVarianceCalculationModel.experiment selected
    simp [changedExperiment, retainedModel, retainedContext,
      selectedCalculation, modelAt] at changed

/--
The sensitivity model contains an observed noise-free realization and two
possible realizations with different estimates. Its sampling variation is
therefore substantive rather than an implication made true by missing setup.
-/
theorem retained_model_has_nonvacuous_sampling_variation :
    retainedModel.SingleRealizationEstimatorSetup ∧
      retainedModel.DistinctPossibleEstimates := by
  constructor
  · simp [retainedModel, retainedContext, selectedCalculation, modelAt,
      PowerSpectrumSamplingVarianceCalculationModel.SingleRealizationEstimatorSetup,
      PowerSpectrumSamplingVarianceCalculationModel.SelectedRealizationIsOnlyObservedAt]
  · refine ⟨false, true, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [retainedModel, retainedContext, selectedCalculation, modelAt]

theorem retained_model_has_nonvacuous_sampling_variance_route :
    retainedContext.EstablishedSamplingVarianceAt retainedModel := by
  have setupAndDistinct :=
    retained_model_has_nonvacuous_sampling_variation
  have calculation :
      retainedModel.EstimatorLawAndVarianceCalculation := by
    intro _setup
    refine ⟨?_, ?_, ?_, ?_, setupAndDistinct.2⟩ <;>
      simp [retainedModel, retainedContext, selectedCalculation, modelAt]
  exact
    retainedContext.setup_and_calculation_establish_sampling_variance
      rfl setupAndDistinct.1 calculation

theorem
    retained_model_exhibits_nonvacuous_power_spectrum_sampling_variance :
    retainedModel.NonvacuousPowerSpectrumSamplingVarianceAt :=
  retainedContext
    |>.established_sampling_variance_exhibits_nonvacuous_power_spectrum_sampling_variance
      retained_model_has_nonvacuous_sampling_variance_route

/--
Each selected physical index changes a proposition consumed by the sampling-
variance route, independently of exact whole-model equality.
-/
theorem all_four_selected_physical_indices_are_semantically_active :
    (retainedModel.possibleRealization
        retainedModel.realization retainedModel.model ∧
      ¬changedModel.possibleRealization
        changedModel.realization changedModel.model) ∧
    (retainedModel.observedRealization retainedModel.realization ∧
      ¬changedRealization.observedRealization
        changedRealization.realization) ∧
    (retainedModel.observableAccessibleOn
        retainedModel.observable retainedModel.realization ∧
      ¬changedObservable.observableAccessibleOn
        changedObservable.observable changedObservable.realization) ∧
    (retainedModel.estimatorUnbiasedIn
        retainedModel.experiment retainedModel.observable ∧
      ¬changedExperiment.estimatorUnbiasedIn
        changedExperiment.experiment changedExperiment.observable) := by
  simp [retainedModel, retainedContext, changedModel, changedRealization,
    changedObservable, changedExperiment, selectedCalculation, modelAt]

theorem
    all_four_selected_physical_indices_directly_change_nonvacuous_sampling_variance :
    retainedModel.NonvacuousPowerSpectrumSamplingVarianceAt ∧
      (¬changedModel.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
        (¬changedRealization.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
          (¬changedObservable.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
            ¬changedExperiment.NonvacuousPowerSpectrumSamplingVarianceAt := by
  refine
    ⟨retained_model_exhibits_nonvacuous_power_spectrum_sampling_variance,
      ?_, ?_, ?_, ?_⟩ <;>
    simp [
      PowerSpectrumSamplingVarianceCalculationModel.NonvacuousPowerSpectrumSamplingVarianceAt,
      PowerSpectrumSamplingVarianceCalculationModel.SingleRealizationEstimatorSetup,
      retainedModel, retainedContext, changedModel, changedRealization,
      changedObservable, changedExperiment, selectedCalculation, modelAt]

theorem possible_realization_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedPossibleRealization := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.possibleRealization
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedPossibleRealization, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem observable_accessibility_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedObservableAccessibleOn := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.observableAccessibleOn
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedObservableAccessibleOn, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem estimate_map_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedEstimateFrom := by
  intro selected
  have functionEquality :=
    congrArg PowerSpectrumSamplingVarianceCalculationModel.estimateFrom selected
  exact Bool.noConfusion
    (congrFun (congrFun functionEquality false) false)

theorem ensemble_target_map_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedEnsembleTarget := by
  intro selected
  have functionEquality :=
    congrArg PowerSpectrumSamplingVarianceCalculationModel.ensembleTarget
      selected
  exact Bool.noConfusion
    (congrFun (congrFun functionEquality false) false)

theorem observed_realization_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedObservedRealization := by
  intro selected
  have functionEquality :=
    congrArg PowerSpectrumSamplingVarianceCalculationModel.observedRealization
      selected
  have pointEquality := congrFun functionEquality false
  simp [changedObservedRealization, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem noise_exclusion_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedInstrumentalNoiseExcludedAt := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.instrumentalNoiseExcludedAt
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedInstrumentalNoiseExcludedAt, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem estimator_unbiasedness_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedEstimatorUnbiasedIn := by
  intro selected
  have functionEquality :=
    congrArg PowerSpectrumSamplingVarianceCalculationModel.estimatorUnbiasedIn
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedEstimatorUnbiasedIn, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem estimator_law_calculation_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedEstimatorLawCalculatedIn := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.estimatorLawCalculatedIn
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedEstimatorLawCalculatedIn, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem estimator_variance_calculation_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedEstimatorVarianceCalculatedIn := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.estimatorVarianceCalculatedIn
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedEstimatorVarianceCalculatedIn, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem positive_sampling_variance_is_retained :
    ¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
      changedPositiveSamplingVarianceIn := by
  intro selected
  have functionEquality :=
    congrArg
      PowerSpectrumSamplingVarianceCalculationModel.positiveSamplingVarianceIn
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedPositiveSamplingVarianceIn, retainedModel, retainedContext,
    selectedCalculation, modelAt] at pointEquality

theorem
    nine_route_truth_sensitive_semantic_components_directly_change_nonvacuous_sampling_variance :
    retainedModel.NonvacuousPowerSpectrumSamplingVarianceAt ∧
      (¬changedPossibleRealization.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
        (¬changedObservableAccessibleOn.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
          (¬changedEstimateFrom.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
            (¬changedObservedRealization.NonvacuousPowerSpectrumSamplingVarianceAt) ∧
              (¬(changedInstrumentalNoiseExcludedAt
                |>.NonvacuousPowerSpectrumSamplingVarianceAt)) ∧
                (¬(changedEstimatorUnbiasedIn
                  |>.NonvacuousPowerSpectrumSamplingVarianceAt)) ∧
                  (¬(changedEstimatorLawCalculatedIn
                    |>.NonvacuousPowerSpectrumSamplingVarianceAt)) ∧
                    (¬(changedEstimatorVarianceCalculatedIn
                      |>.NonvacuousPowerSpectrumSamplingVarianceAt)) ∧
                      ¬(changedPositiveSamplingVarianceIn
                        |>.NonvacuousPowerSpectrumSamplingVarianceAt) := by
  refine
    ⟨retained_model_exhibits_nonvacuous_power_spectrum_sampling_variance,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      PowerSpectrumSamplingVarianceCalculationModel.NonvacuousPowerSpectrumSamplingVarianceAt,
      PowerSpectrumSamplingVarianceCalculationModel.SingleRealizationEstimatorSetup,
      PowerSpectrumSamplingVarianceCalculationModel.SelectedRealizationIsOnlyObservedAt,
      PowerSpectrumSamplingVarianceCalculationModel.DistinctPossibleEstimates,
      retainedModel, retainedContext, changedPossibleRealization,
      changedObservableAccessibleOn, changedEstimateFrom,
      changedObservedRealization, changedInstrumentalNoiseExcludedAt,
      changedEstimatorUnbiasedIn, changedEstimatorLawCalculatedIn,
      changedEstimatorVarianceCalculatedIn, changedPositiveSamplingVarianceIn,
      selectedCalculation, modelAt]

/--
The target map is retained because it fixes the meaning of exact ensemble
recovery. But once two possible estimates differ, changing only that target
does not destroy the direct sampling-variance result: variation itself is
target-independent, and it excludes exact recovery for every target.
-/
theorem
    ensemble_target_changes_recovery_meaning_without_erasing_nonvacuous_sampling_variance :
    retainedModel.NonvacuousPowerSpectrumSamplingVarianceAt ∧
      changedEnsembleTarget.NonvacuousPowerSpectrumSamplingVarianceAt ∧
        retainedModel.ensembleTarget
            retainedModel.model retainedModel.observable ≠
          changedEnsembleTarget.ensembleTarget
            changedEnsembleTarget.model changedEnsembleTarget.observable := by
  refine
    ⟨retained_model_exhibits_nonvacuous_power_spectrum_sampling_variance,
      ?_, ?_⟩
  · have setup :
        changedEnsembleTarget.SingleRealizationEstimatorSetup := by
      simp [changedEnsembleTarget, retainedModel, retainedContext,
        selectedCalculation, modelAt,
        PowerSpectrumSamplingVarianceCalculationModel.SingleRealizationEstimatorSetup,
        PowerSpectrumSamplingVarianceCalculationModel.SelectedRealizationIsOnlyObservedAt]
    have distinct :
        changedEnsembleTarget.DistinctPossibleEstimates := by
      refine ⟨false, true, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [changedEnsembleTarget, retainedModel, retainedContext,
          selectedCalculation, modelAt]
    have variation :
        changedEnsembleTarget.toEnsembleSamplingContext.SamplingVariationAt
          changedEnsembleTarget.model changedEnsembleTarget.observable := by
      simpa [
        PowerSpectrumSamplingVarianceCalculationModel.DistinctPossibleEstimates,
        PowerSpectrumSamplingVarianceCalculationModel.toEnsembleSamplingContext,
        EnsembleSamplingContext.SamplingVariationAt] using distinct
    refine ⟨setup, ?_, ?_, ?_, ?_, distinct, variation, ?_⟩
    · simp [changedEnsembleTarget, retainedModel, retainedContext,
        selectedCalculation, modelAt]
    · simp [changedEnsembleTarget, retainedModel, retainedContext,
        selectedCalculation, modelAt]
    · simp [changedEnsembleTarget, retainedModel, retainedContext,
        selectedCalculation, modelAt]
    · simp [changedEnsembleTarget, retainedModel, retainedContext,
        selectedCalculation, modelAt]
    · exact
        sampling_variation_excludes_exact_recovery_from_every_realization
          changedEnsembleTarget.toEnsembleSamplingContext
          changedEnsembleTarget.model changedEnsembleTarget.observable
          variation
  · simp [changedEnsembleTarget, retainedModel, retainedContext,
      selectedCalculation, modelAt]

theorem all_fourteen_calculation_model_components_are_observable :
    (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        changedModel) ∧
      (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
        changedRealization) ∧
        (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
          changedObservable) ∧
          (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
            changedExperiment) ∧
            (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
              changedPossibleRealization) ∧
              (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                changedObservableAccessibleOn) ∧
                (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                  changedEstimateFrom) ∧
                  (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                    changedEnsembleTarget) ∧
                    (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                      changedObservedRealization) ∧
                      (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                        changedInstrumentalNoiseExcludedAt) ∧
                        (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                          changedEstimatorUnbiasedIn) ∧
                          (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                            changedEstimatorLawCalculatedIn) ∧
                            (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                              changedEstimatorVarianceCalculatedIn) ∧
                              (¬retainedContext.SelectedPowerSpectrumSamplingVarianceSemanticsAt
                                changedPositiveSamplingVarianceIn) := by
  exact
    ⟨selected_indices_are_retained.1,
      selected_indices_are_retained.2.1,
      selected_indices_are_retained.2.2.1,
      selected_indices_are_retained.2.2.2,
      possible_realization_is_retained,
      observable_accessibility_is_retained,
      estimate_map_is_retained,
      ensemble_target_map_is_retained,
      observed_realization_is_retained,
      noise_exclusion_is_retained,
      estimator_unbiasedness_is_retained,
      estimator_law_calculation_is_retained,
      estimator_variance_calculation_is_retained,
      positive_sampling_variance_is_retained⟩

end ModelSensitivity

end PowerSpectrumSamplingVarianceContext

end PhysicsLogic.Framework
