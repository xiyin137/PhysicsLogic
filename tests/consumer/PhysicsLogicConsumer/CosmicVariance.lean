import PhysicsLogic.Framework.PowerSpectrumSamplingVariance
import PhysicsLogic.Framework.HomogeneousCosmicExpansion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
Knox 1995, manuscript pp. 5-8 and equation (4): one full-sky multipole
has 2l+1 real Gaussian degrees of freedom. Its noise-debiased quadratic
estimator is unbiased but has residual variance even at zero detector noise.
The Gaussian second/fourth-moment calculation is an explicit mathematical
input. The estimator mean, variance, pushforward law, and sampling-variation
consequences are checked deductions. No sky-map reconstruction, partial-sky
approximation, or foreground-cleaning claim is made here.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.CosmicVariance

open MeasureTheory ProbabilityTheory PhysicsLogic.Framework
open scoped BigOperators

variable {Space : Type} [MeasurableSpace Space] {n : Nat}

def fullSkyModeCount (ell : Nat) : Nat := 2 * ell + 1

theorem full_sky_mode_count_pos (ell : Nat) : 0 < fullSkyModeCount ell := by
  unfold fullSkyModeCount
  omega

def quadraticMean (modes : Fin n -> Real) : Real :=
  (n : Real)⁻¹ * ∑ mode, modes mode ^ 2

def powerEstimator (modes : Fin n -> Space -> Real) (noise : NNReal) : Space -> Real :=
  fun realization => quadraticMean (fun mode => modes mode realization) - noise

def gaussianModeMeasure (n : Nat) (variance : NNReal) : Measure (Fin n -> Real) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 variance)

def GaussianModeLaw (measure : Measure Space) (modes : Fin n -> Space -> Real)
    (signal noise : NNReal) : Prop :=
  measure.map (fun realization mode => modes mode realization) =
    gaussianModeMeasure n (signal + noise)

/-- The full law is a translated quadratic pushforward, not merely two moments.
For nonzero noise, the debiased estimator is not a bare chi-square variable. -/
def gaussianEstimatorLaw (n : Nat) (signal noise : NNReal) : Measure Real :=
  (gaussianModeMeasure n (signal + noise)).map
    (fun modes => quadraticMean modes - noise)

/-- Exact output required from the independent Gaussian moment calculation.
Neither the estimator variance nor the desired sampling conclusion is an input. -/
def GaussianSquaredModeMoments (measure : Measure Space)
    (modes : Fin n -> Space -> Real) (totalPower : Real) : Prop :=
  (∀ mode, MemLp (fun realization => modes mode realization ^ 2) 2 measure) ∧
    (∀ mode, (∫ realization, modes mode realization ^ 2 ∂measure) = totalPower) ∧
      ∀ first second,
        covariance (fun realization => modes first realization ^ 2)
            (fun realization => modes second realization ^ 2) measure =
          if first = second then 2 * totalPower ^ 2 else 0

theorem canonical_gaussian_mode_law (n : Nat) (signal noise : NNReal) :
    GaussianModeLaw (gaussianModeMeasure n (signal + noise))
      (fun mode realization => realization mode) signal noise := by
  simp [GaussianModeLaw]

theorem gaussian_mode_law_determines_estimator_law
    (measure : Measure Space) (modes : Fin n -> Space -> Real)
    (signal noise : NNReal) (measurableModes : ∀ mode, Measurable (modes mode))
    (law : GaussianModeLaw measure modes signal noise) :
    measure.map (powerEstimator modes noise) = gaussianEstimatorLaw n signal noise := by
  have jointMeasurable : Measurable (fun realization mode => modes mode realization) :=
    measurable_pi_iff.mpr measurableModes
  have statisticMeasurable : Measurable
      (fun values : Fin n -> Real => quadraticMean values - noise) := by
    unfold quadraticMean
    fun_prop
  calc
    measure.map (powerEstimator modes noise) =
        (measure.map (fun realization mode => modes mode realization)).map
          (fun values => quadraticMean values - noise) := by
      symm
      exact Measure.map_map statisticMeasurable jointMeasurable
    _ = gaussianEstimatorLaw n signal noise := congrArg
      (fun distribution => distribution.map (fun values => quadraticMean values - noise)) law

theorem quadratic_mean_memLp (measure : Measure Space)
    (modes : Fin n -> Space -> Real) (totalPower : Real)
    (moments : GaussianSquaredModeMoments measure modes totalPower) :
    MemLp (fun realization => quadraticMean (fun mode => modes mode realization))
      2 measure := by
  exact (memLp_finset_sum Finset.univ (fun mode _ => moments.1 mode)).const_mul _

theorem quadratic_mean_expectation (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin n -> Space -> Real) (totalPower : Real) (positiveCount : 0 < n)
    (moments : GaussianSquaredModeMoments measure modes totalPower) :
    (∫ realization, quadraticMean (fun mode => modes mode realization) ∂measure) =
      totalPower := by
  have countNe : (n : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positiveCount
  calc
    (∫ realization, quadraticMean (fun mode => modes mode realization) ∂measure) =
        (n : Real)⁻¹ * ∑ mode, ∫ realization, modes mode realization ^ 2 ∂measure := by
      change (∫ realization, (n : Real)⁻¹ *
        (∑ mode, modes mode realization ^ 2) ∂measure) = _
      rw [MeasureTheory.integral_const_mul (n : Real)⁻¹]
      congr 1
      exact integral_finset_sum Finset.univ
        (fun mode _ => (moments.1 mode).integrable (by norm_num))
    _ = totalPower := by simp [moments.2.1, countNe]

theorem quadratic_mean_variance (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin n -> Space -> Real) (totalPower : Real) (positiveCount : 0 < n)
    (moments : GaussianSquaredModeMoments measure modes totalPower) :
    variance (fun realization => quadraticMean (fun mode => modes mode realization)) measure =
      2 * totalPower ^ 2 / n := by
  have countNe : (n : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positiveCount
  unfold quadraticMean
  rw [variance_const_mul, variance_fun_sum moments.1]
  simp [moments.2.2]
  field_simp [countNe]

theorem power_estimator_memLp (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin n -> Space -> Real) (totalPower : Real) (noise : NNReal)
    (moments : GaussianSquaredModeMoments measure modes totalPower) :
    MemLp (powerEstimator modes noise) 2 measure :=
  (quadratic_mean_memLp measure modes totalPower moments).sub (memLp_const _)

theorem power_estimator_unbiased (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin n -> Space -> Real) (signal noise : NNReal) (positiveCount : 0 < n)
    (moments : GaussianSquaredModeMoments measure modes ((signal + noise : NNReal) : Real)) :
    (∫ realization, powerEstimator modes noise realization ∂measure) = signal := by
  unfold powerEstimator
  rw [integral_sub
    ((quadratic_mean_memLp measure modes _ moments).integrable (by norm_num))
    (integrable_const _), quadratic_mean_expectation measure modes _ positiveCount moments]
  simp

theorem power_estimator_variance (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin n -> Space -> Real) (signal noise : NNReal) (positiveCount : 0 < n)
    (moments : GaussianSquaredModeMoments measure modes ((signal + noise : NNReal) : Real)) :
    variance (powerEstimator modes noise) measure =
      2 * ((signal : Real) + noise) ^ 2 / n := by
  unfold powerEstimator
  rw [variance_sub_const
    (quadratic_mean_memLp measure modes _ moments).1]
  exact quadratic_mean_variance measure modes _ positiveCount moments

/-- Source equation (4), retaining its Gaussian-law premise separately from
the imported joint-moment calculation. -/
theorem full_sky_gaussian_estimator_logic
    (ell : Nat) (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin (fullSkyModeCount ell) -> Space -> Real)
    (signal noise : NNReal) (measurableModes : ∀ mode, Measurable (modes mode))
    (law : GaussianModeLaw measure modes signal noise)
    (calculateMoments : GaussianModeLaw measure modes signal noise ->
      GaussianSquaredModeMoments measure modes ((signal + noise : NNReal) : Real)) :
    (∫ realization, powerEstimator modes noise realization ∂measure) = signal ∧
      variance (powerEstimator modes noise) measure =
        2 * ((signal : Real) + noise) ^ 2 / fullSkyModeCount ell ∧
      measure.map (powerEstimator modes noise) =
        gaussianEstimatorLaw (fullSkyModeCount ell) signal noise :=
  ⟨power_estimator_unbiased measure modes signal noise (full_sky_mode_count_pos ell)
      (calculateMoments law),
    power_estimator_variance measure modes signal noise (full_sky_mode_count_pos ell)
      (calculateMoments law),
    gaussian_mode_law_determines_estimator_law measure modes signal noise measurableModes law⟩

def samplingModel (measure : Measure Space) (modes : Fin n -> Space -> Real)
    (signal noise : NNReal) (observed : Space) (possible accessible : Space -> Prop) :
    PowerSpectrumSamplingVarianceCalculationModel NNReal Space Unit Real NNReal where
  model := signal
  realization := observed
  observable := ()
  experiment := noise
  possibleRealization := fun realization candidate => candidate = signal ∧ possible realization
  observableAccessibleOn := fun _ realization => accessible realization
  estimateFrom := fun realization _ => powerEstimator modes noise realization
  ensembleTarget := fun candidate _ => candidate
  observedRealization := fun realization => realization = observed
  instrumentalNoiseExcludedAt := fun _ _ => noise = 0
  estimatorUnbiasedIn := fun selectedNoise _ =>
    (∫ realization, powerEstimator modes selectedNoise realization ∂measure) = signal
  estimatorLawCalculatedIn := fun selectedNoise _ =>
    measure.map (powerEstimator modes selectedNoise) = gaussianEstimatorLaw n signal selectedNoise
  estimatorVarianceCalculatedIn := fun selectedNoise _ =>
    variance (powerEstimator modes selectedNoise) measure =
      2 * ((signal : Real) + selectedNoise) ^ 2 / n
  positiveSamplingVarianceIn := fun selectedNoise _ =>
    0 < variance (powerEstimator modes selectedNoise) measure

/-- A genuinely measure-grounded client of the public framework and paradigm.
The physical support premise concerns possible accessible skies, not a choice
of two estimates or the desired nonrecovery conclusion. -/
theorem noise_free_cosmic_variance_is_nonvacuous
    (ell : Nat) (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin (fullSkyModeCount ell) -> Space -> Real)
    (signal : NNReal) (positiveSignal : 0 < (signal : Real))
    (observed : Space) (possible accessible : Space -> Prop)
    (selected : possible observed ∧ accessible observed)
    (supported : ∀ᵐ realization ∂measure, possible realization ∧ accessible realization)
    (measurableModes : ∀ mode, Measurable (modes mode))
    (law : GaussianModeLaw measure modes signal 0)
    (calculateMoments : GaussianModeLaw measure modes signal 0 ->
      GaussianSquaredModeMoments measure modes (signal : Real)) :
    (samplingModel measure modes signal 0 observed possible accessible).NonvacuousPowerSpectrumSamplingVarianceAt := by
  let model := samplingModel measure modes signal 0 observed possible accessible
  have moments : GaussianSquaredModeMoments measure modes ((signal + 0 : NNReal) : Real) := by
    simpa using calculateMoments law
  have results := full_sky_gaussian_estimator_logic ell measure modes signal 0
    measurableModes law (fun _ => moments)
  have positiveVariance : 0 < variance (powerEstimator modes 0) measure := by
    rw [results.2.1]
    simp only [NNReal.coe_zero, add_zero]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos positiveSignal))
      (by exact_mod_cast full_sky_mode_count_pos ell)
  have actualSupport : model.EstimatorMeasureSupportedAt measure := by
    filter_upwards [supported] with realization support
    exact ⟨⟨rfl, support.1⟩, support.2⟩
  have distinct := model.actual_positive_variance_gives_distinct_possible_estimates
    measure id inferInstance actualSupport positiveVariance
  have noRecovery := model.actual_positive_variance_excludes_exact_ensemble_recovery
    measure id inferInstance actualSupport positiveVariance
  refine ⟨?_, results.1, results.2.2, results.2.1, positiveVariance,
    distinct, distinct, noRecovery⟩
  exact ⟨⟨rfl, fun _ equality => equality⟩, ⟨rfl, selected.1⟩, selected.2, rfl⟩

/-- A biased constant reading has positive squared error but zero sampling
variance. Error relative to a target does not by itself imply cosmic variance. -/
theorem positive_target_error_does_not_imply_sampling_variance :
    (∫ _ : Real, ((2 : Real) - 1) ^ 2 ∂gaussianReal 0 1) = 1 ∧
      variance (fun _ : Real => (2 : Real)) (gaussianReal 0 1) = 0 := by
  constructor
  · norm_num
    rfl
  · simp [variance, evariance]

section MomentBoundary

local instance : MeasurableSpace (Fin 3) := ⊤

def threePointDistribution : PMF (Fin 3) :=
  PMF.ofFintype (fun state => ENNReal.ofReal (if state = 0 then (2 / 3 : Real) else 1 / 6))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (by intro state _; split_ifs <;> norm_num)]
      have normalized : (∑ state : Fin 3, if state = 0 then (2 / 3 : Real) else 1 / 6) = 1 := by
        norm_num [Fin.sum_univ_succ]
        rfl
      rw [normalized]
      simp)

def threePointMode (state : Fin 3) : Real :=
  if state = 0 then 0 else if state = 1 then Real.sqrt 3 else -Real.sqrt 3

def threePointMeasure : Measure (Fin 3) := threePointDistribution.toMeasure

local instance : IsProbabilityMeasure threePointMeasure := by
  unfold threePointMeasure
  infer_instance

theorem three_point_mode_moments :
    (∫ state, threePointMode state ∂threePointMeasure) = 0 ∧
      (∫ state, threePointMode state ^ 2 ∂threePointMeasure) = 1 ∧
        (∫ state, threePointMode state ^ 4 ∂threePointMeasure) = 3 := by
  have square : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have fourth : Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [square]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [threePointMeasure, PMF.integral_eq_sum, threePointDistribution,
      threePointMode, Fin.sum_univ_succ, smul_eq_mul, square, fourth,
      show (2 : Fin 3) ≠ 1 by decide] <;> rfl

theorem three_point_squared_mode_variance :
    variance (fun state => threePointMode state ^ 2) threePointMeasure = 2 := by
  have squareIntegrable : MemLp (fun state => threePointMode state ^ 2)
      2 threePointMeasure :=
    (memLp_two_iff_integrable_sq
      (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite
  have fourth : (∫ state, (threePointMode state ^ 2) ^ 2 ∂threePointMeasure) = 3 := by
    simpa only [← pow_mul] using three_point_mode_moments.2.2
  rw [variance_eq_sub squareIntegrable]
  change (∫ state, (threePointMode state ^ 2) ^ 2 ∂threePointMeasure) -
    (∫ state, threePointMode state ^ 2 ∂threePointMeasure) ^ 2 = 2
  rw [fourth, three_point_mode_moments.2.1]
  norm_num

theorem three_point_mode_is_not_gaussian :
    threePointMeasure.map threePointMode ≠ gaussianReal 0 1 := by
  have positiveRoot : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have zeroPreimage : threePointMode ⁻¹' ({0} : Set Real) = {0} := by
    ext state
    fin_cases state <;> simp [threePointMode, ne_of_gt positiveRoot]
  have atom : (threePointMeasure.map threePointMode) {0} = (2 / 3 : ENNReal) := by
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), zeroPreimage]
    change threePointDistribution.toMeasure {0} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [threePointDistribution]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  intro sameLaw
  have sameAtom := congrArg (fun distribution : Measure Real => distribution {0}) sameLaw
  change (threePointMeasure.map threePointMode) {0} = (gaussianReal 0 1) {0} at sameAtom
  rw [atom, measure_singleton] at sameAtom
  norm_num at sameAtom

/-- A diagnostic scalar distribution, not a Gaussian CMB model: matching
the Gaussian squared-mode moments and variance does not identify its law. -/
theorem matching_moments_do_not_identify_gaussian_law :
    (∫ state, threePointMode state ∂threePointMeasure) = 0 ∧
      (∫ state, threePointMode state ^ 2 ∂threePointMeasure) = 1 ∧
        (∫ state, threePointMode state ^ 4 ∂threePointMeasure) = 3 ∧
          variance (fun state => threePointMode state ^ 2) threePointMeasure = 2 ∧
            threePointMeasure.map threePointMode ≠ gaussianReal 0 1 :=
  ⟨three_point_mode_moments.1, three_point_mode_moments.2.1,
    three_point_mode_moments.2.2, three_point_squared_mode_variance,
    three_point_mode_is_not_gaussian⟩

namespace InferenceQuantifiers

local instance : MeasurableSpace (Fin 2) := ⊤

def fairLaw : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intro state _; norm_num)]
    have normalized : (∑ _ : Fin 2, (1 / 2 : Real)) = 1 := by
      norm_num [Fin.sum_univ_two]
    rw [normalized]
    simp)

def fairMeasure : Measure (Fin 2) := fairLaw.toMeasure

local instance : IsProbabilityMeasure fairMeasure := by
  unfold fairMeasure
  infer_instance

def target (upper : Bool) : Real := if upper then 10 else 2

def reading (upper : Bool) (state : Fin 2) : Real :=
  target upper + if state = 0 then -1 else 1

def decode (observed : Real) : Real := if observed < 6 then 2 else 10

/-- A two-point sampling experiment, not Gaussian CMB physics. Both raw
estimators are unbiased with positive variance, yet one rule on the observed
number, with no access to the model, recovers either target exactly. -/
theorem positive_unbiased_sampling_variance_does_not_exclude_exact_decoding :
    (∀ upper, (∫ state, reading upper state ∂fairMeasure) = target upper ∧
      variance (reading upper) fairMeasure = 1) ∧
      ∀ upper state, decode (reading upper state) = target upper := by
  refine ⟨?_, ?_⟩
  · intro upper
    have squareIntegrable : MemLp (reading upper) 2 fairMeasure :=
      (memLp_two_iff_integrable_sq
        (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite
    rw [variance_eq_sub squareIntegrable]
    cases upper <;> norm_num [fairMeasure, PMF.integral_eq_sum, fairLaw,
      reading, target, Fin.sum_univ_two, smul_eq_mul]
    · change (1 / 2 : Real) * 1 + 3 / 2 = 2 ∧
        (1 / 2 : Real) * 1 ^ 2 + 9 / 2 - (1 / 2 * 1 + 3 / 2) ^ 2 = 1
      norm_num
    · change (1 / 2 : Real) * 9 + 11 / 2 = 10 ∧
        (1 / 2 : Real) * 9 ^ 2 + 121 / 2 - (1 / 2 * 9 + 11 / 2) ^ 2 = 1
      norm_num
  · intro upper state
    cases upper <;> fin_cases state <;> norm_num [decode, reading, target]
    · change (1 : Real) < 6
      norm_num
    · change (6 : Real) ≤ 9
      norm_num

/-- A contrasting Gaussian experiment: positive-variance Gaussian laws have
the same null sets. Thus even almost-sure exactness cannot hold under two
distinct variance parameters for one decoder. This is a scalar diagnostic,
not a proof of a full-sky optimal error bound or an infinite-data limit. -/
theorem positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder
    (first second : NNReal) (firstPositive : 0 < first) (secondPositive : 0 < second)
    (different : first ≠ second) :
    ¬∃ decodeVariance : Real → Real,
      (∀ᵐ observed ∂gaussianReal 0 first, decodeVariance observed = (first : Real)) ∧
      (∀ᵐ observed ∂gaussianReal 0 second, decodeVariance observed = (second : Real)) := by
  rintro ⟨decodeVariance, recoversFirst, recoversSecond⟩
  have commonNullSets : gaussianReal 0 first ≪ gaussianReal 0 second :=
    (gaussianReal_absolutelyContinuous 0 firstPositive.ne').trans
      (gaussianReal_absolutelyContinuous' 0 secondPositive.ne')
  obtain ⟨observed, firstValue, secondValue⟩ :=
    (recoversFirst.and (commonNullSets.ae_le recoversSecond)).exists
  exact different (NNReal.coe_injective (firstValue.symm.trans secondValue))

/-- Positivity is substantive: the degenerate zero-power law is a point mass,
whereas the positive-power law assigns zero probability to that point. The
same explicit decoder is therefore almost surely exact under both laws. -/
theorem zero_power_boundary_allows_almost_sure_exact_decoding :
    (∀ᵐ observed ∂gaussianReal 0 0,
      (if observed = 0 then 0 else 1 : Real) = 0) ∧
    (∀ᵐ observed ∂gaussianReal 0 1,
      (if observed = 0 then 0 else 1 : Real) = 1) := by
  constructor
  · simp [gaussianReal_zero_var]
  · letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
    filter_upwards [(gaussianReal 0 1).ae_ne 0] with observed nonzero
    simp [nonzero]

end InferenceQuantifiers

namespace FieldReadoutReuse

open PhysicsLogic.Framework

local instance : MeasurableSpace (Fin 2) := ⊤

/-- Two observation slots in the same independent product ensemble. One
patch repeats a correlated mode; the other observes the two distinct modes.
These finite fourth-moment models are not Gaussian sky ensembles. -/
def patchField (repeatFirst : Bool) :
    QuadraticFieldSampling.Readout (Fin 3 × Fin 3) (Fin 2) where
  ensembleMeasure := threePointMeasure.prod threePointMeasure
  observationMeasure := Measure.count
  amplitude := fun mode sample =>
    if repeatFirst then threePointMode sample.1
    else if mode = 0 then threePointMode sample.1 else threePointMode sample.2
  gain := 1
  noisePower := 0

local instance (repeatFirst : Bool) : IsProbabilityMeasure (patchField repeatFirst).ensembleMeasure := by
  change IsProbabilityMeasure (threePointMeasure.prod threePointMeasure)
  infer_instance

local instance (repeatFirst : Bool) : IsFiniteMeasure (patchField repeatFirst).observationMeasure := by
  change IsFiniteMeasure (Measure.count : Measure (Fin 2))
  infer_instance

theorem product_coordinate_power_integrals (power : Nat) :
    (∫ sample : Fin 3 × Fin 3, threePointMode sample.1 ^ power
      ∂threePointMeasure.prod threePointMeasure) =
      (∫ state, threePointMode state ^ power ∂threePointMeasure) ∧
    (∫ sample : Fin 3 × Fin 3, threePointMode sample.2 ^ power
      ∂threePointMeasure.prod threePointMeasure) =
      (∫ state, threePointMode state ^ power ∂threePointMeasure) := by
  constructor
  · simpa using integral_prod_mul (μ := threePointMeasure) (ν := threePointMeasure)
      (fun state => threePointMode state ^ power) (fun _ => 1)
  · simpa using integral_prod_mul (μ := threePointMeasure) (ν := threePointMeasure)
      (fun _ => 1) (fun state => threePointMode state ^ power)

theorem actual_patch_correlations (repeatFirst : Bool) (first second : Fin 2) :
    (patchField repeatFirst).correlation first second =
      if repeatFirst then 1 else if first = second then 1 else 0 := by
  have firstSquare := (product_coordinate_power_integrals 2).1.trans three_point_mode_moments.2.1
  have secondSquare := (product_coordinate_power_integrals 2).2.trans three_point_mode_moments.2.1
  have cross : (∫ sample : Fin 3 × Fin 3, threePointMode sample.1 * threePointMode sample.2
      ∂threePointMeasure.prod threePointMeasure) = 0 := by
    rw [integral_prod_mul threePointMode threePointMode, three_point_mode_moments.1]
    norm_num
  have reverseCross : (∫ sample : Fin 3 × Fin 3, threePointMode sample.2 * threePointMode sample.1
      ∂threePointMeasure.prod threePointMeasure) = 0 := by
    simpa only [mul_comm] using cross
  cases repeatFirst <;> fin_cases first <;> fin_cases second <;>
    norm_num [QuadraticFieldSampling.Readout.correlation, patchField]
  all_goals first
    | simpa only [pow_two] using firstSquare
    | simpa only [pow_two] using secondSquare
    | exact cross
    | exact reverseCross

theorem actual_patch_fourth_moments (repeatFirst : Bool) (first second : Fin 2) :
    (patchField repeatFirst).rawFourthMoment first second =
      if repeatFirst then 3 else if first = second then 3 else 1 := by
  have firstFourth := (product_coordinate_power_integrals 4).1.trans three_point_mode_moments.2.2
  have secondFourth := (product_coordinate_power_integrals 4).2.trans three_point_mode_moments.2.2
  have cross : (∫ sample : Fin 3 × Fin 3, threePointMode sample.1 ^ 2 * threePointMode sample.2 ^ 2
      ∂threePointMeasure.prod threePointMeasure) = 1 := by
    rw [integral_prod_mul (fun state => threePointMode state ^ 2)
      (fun state => threePointMode state ^ 2), three_point_mode_moments.2.1]
    norm_num
  have reverseCross : (∫ sample : Fin 3 × Fin 3,
      threePointMode sample.2 ^ 2 * threePointMode sample.1 ^ 2
      ∂threePointMeasure.prod threePointMeasure) = 1 := by
    simpa only [mul_comm] using cross
  have fourth : ∀ value : Real, value ^ 2 * value ^ 2 = value ^ 4 := by intro value; ring
  cases repeatFirst <;> fin_cases first <;> fin_cases second <;>
    norm_num [QuadraticFieldSampling.Readout.rawFourthMoment, patchField, fourth]
  all_goals first
    | exact firstFourth
    | exact secondFourth
    | exact cross
    | exact reverseCross

theorem finite_patch_fields_are_regular_centered_and_wick (repeatFirst : Bool) :
    (patchField repeatFirst).Regular ∧ (patchField repeatFirst).Centered ∧
      (patchField repeatFirst).WickFourthMoments := by
  have mass : (patchField repeatFirst).observationMass = 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      (patchField repeatFirst).counting_observation_mass rfl
  refine ⟨⟨inferInstance, inferInstance, by rw [mass]; norm_num,
    fun _ => MemLp.of_discrete, Integrable.of_finite, Integrable.of_finite,
    MemLp.of_discrete, Integrable.of_finite⟩, ?_, ?_⟩
  · intro mode
    have firstMean := (product_coordinate_power_integrals 1).1
    have secondMean := (product_coordinate_power_integrals 1).2
    simp only [pow_one, three_point_mode_moments.1] at firstMean secondMean
    cases repeatFirst <;> fin_cases mode <;> norm_num [patchField]
    all_goals first | exact firstMean | exact secondMean
  · filter_upwards [] with pair
    simp only [actual_patch_fourth_moments, actual_patch_correlations]
    cases repeatFirst <;> by_cases same : pair.1 = pair.2 <;> norm_num [same]

theorem actual_equal_area_patches_have_different_correlation_norms :
    (patchField true).correlationSquaredMass = 4 ∧
      (patchField false).correlationSquaredMass = 2 := by
  constructor
  · change (∫ pair : Fin 2 × Fin 2, (patchField true).correlation pair.1 pair.2 ^ 2
      ∂Measure.count.prod Measure.count) = 4
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_count, actual_patch_correlations]
    norm_num [Fin.sum_univ_succ]
  · simpa only [Fintype.card_fin, Nat.cast_ofNat, one_pow, mul_one] using
      (patchField false).counting_diagonal_correlation_squared_mass rfl 1
        (fun first second => by simpa using actual_patch_correlations false first second)

theorem independent_finite_patch_is_nonvacuous :
    (patchField false).NonvacuousQuadraticSampling := by
  have fields := finite_patch_fields_are_regular_centered_and_wick false
  exact (patchField false).counting_positive_diagonal_exhibits_nonvacuous_sampling
    fields.1 fields.2.1 fields.2.2 (by norm_num [patchField]) (by norm_num [patchField]) rfl 1
    (by norm_num) (fun first second => by simpa using actual_patch_correlations false first second)

theorem correlated_finite_patch_is_nonvacuous :
    (patchField true).NonvacuousQuadraticSampling := by
  have fields := finite_patch_fields_are_regular_centered_and_wick true
  refine ⟨fields.1, fields.2.1, fields.2.2, by norm_num [patchField],
    by norm_num [patchField], ?_⟩
  rw [actual_equal_area_patches_have_different_correlation_norms.1]
  norm_num

theorem library_computes_each_patch_mean (repeatFirst : Bool) :
    (∫ sample, (patchField repeatFirst).estimator sample
      ∂(patchField repeatFirst).ensembleMeasure) = 1 := by
  have fields := finite_patch_fields_are_regular_centered_and_wick repeatFirst
  have mean := (patchField repeatFirst).uniform_diagonal_correlation_determines_estimator_mean
    fields.1 1 (by intro mode; rw [actual_patch_correlations]; cases repeatFirst <;> simp)
  simpa only [patchField, sub_zero, one_mul] using mean

theorem library_computes_each_patch_variance (repeatFirst : Bool) :
    variance (patchField repeatFirst).estimator (patchField repeatFirst).ensembleMeasure =
      if repeatFirst then 2 else 1 := by
  have fields := finite_patch_fields_are_regular_centered_and_wick repeatFirst
  have mass : (patchField repeatFirst).observationMass = 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      (patchField repeatFirst).counting_observation_mass rfl
  have actual := (patchField repeatFirst).wick_variance_is_the_squared_correlation_integral
    fields.1 fields.2.2
  rw [mass] at actual
  cases repeatFirst with
  | false =>
      rw [actual_equal_area_patches_have_different_correlation_norms.2] at actual
      norm_num [patchField] at actual ⊢
      exact actual
  | true =>
      rw [actual_equal_area_patches_have_different_correlation_norms.1] at actual
      norm_num [patchField] at actual ⊢
      exact actual

theorem equal_area_and_equal_point_power_do_not_fix_sample_variance :
    (patchField true).observationMass = (patchField false).observationMass ∧
    (∀ mode, (patchField true).correlation mode mode = (patchField false).correlation mode mode) ∧
    variance (patchField true).estimator (patchField true).ensembleMeasure ≠
      variance (patchField false).estimator (patchField false).ensembleMeasure := by
  refine ⟨rfl, ?_, ?_⟩
  · intro mode
    simp [actual_patch_correlations]
  · rw [library_computes_each_patch_variance true, library_computes_each_patch_variance false]
    norm_num

theorem library_wick_sampling_does_not_require_a_gaussian_underlying_mode :
    (patchField false).NonvacuousQuadraticSampling ∧
      threePointMeasure.map threePointMode ≠ gaussianReal 0 1 :=
  ⟨independent_finite_patch_is_nonvacuous, three_point_mode_is_not_gaussian⟩

end FieldReadoutReuse

end MomentBoundary

namespace ClosedUniverseDynamics

set_option backward.isDefEq.respectTransparency false

/-- An independent exact coasting model on t>-1. The effective fluid has
p=-rho/3; this is not claimed to be either original paper's dust/radiation
solution. All equations use one radius and density history. -/
def coastingHistory : HomogeneousFluidHistory where
  radius := fun time => 1 + time
  density := fun time => 6 / (1 + time) ^ 2
  pressure := fun time => -2 / (1 + time) ^ 2
  curvatureSpeed := 1
  coupling := 1
  cosmologicalTerm := 0

theorem coasting_radius_rate (time : Real) : coastingHistory.rate time = 1 := by
  exact ((hasDerivAt_id time).const_add 1).deriv

theorem coasting_radius_acceleration (time : Real) : coastingHistory.acceleration time = 0 := by
  have rateFunction : coastingHistory.rate = fun _ => 1 := funext coasting_radius_rate
  unfold HomogeneousFluidHistory.acceleration
  rw [rateFunction]
  simp

theorem coasting_history_is_regular (time : Real) (inDomain : -1 < time) :
    coastingHistory.RegularAt time := by
  have radiusPositive : 0 < 1 + time := by linarith
  have nonzero : 1 + time ≠ 0 := ne_of_gt radiusPositive
  refine ⟨radiusPositive, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_id time).const_add 1).differentiableAt
  · have rateFunction : coastingHistory.rate = fun _ => 1 := funext coasting_radius_rate
    rw [rateFunction]
    exact differentiableAt_const _
  · dsimp [coastingHistory]
    exact (differentiableAt_const (6 : Real)).div
      (((hasDerivAt_id time).const_add 1).differentiableAt.pow 2)
      (pow_ne_zero 2 nonzero)

theorem coasting_history_solves_both_field_equations
    (time : Real) (inDomain : -1 < time) :
    coastingHistory.ConstraintAt time ∧ coastingHistory.PressureEquationAt time := by
  have nonzero : 1 + time ≠ 0 := ne_of_gt (by linarith : 0 < 1 + time)
  dsimp [HomogeneousFluidHistory.ConstraintAt, HomogeneousFluidHistory.constraintResidual,
    HomogeneousFluidHistory.PressureEquationAt, HomogeneousFluidHistory.pressureResidual]
  rw [coasting_radius_rate, coasting_radius_acceleration]
  dsimp [coastingHistory]
  constructor <;> field_simp <;> ring

theorem library_accepts_the_actual_coasting_fluid
    (time : Real) (inDomain : -1 < time) :
    coastingHistory.NonvacuousHomogeneousFluidEvolutionAt time := by
  exact coastingHistory.field_equations_realize_nonvacuous_fluid_evolution time
    ⟨by norm_num [coastingHistory], by norm_num [coastingHistory]⟩
    (coasting_history_is_regular time inDomain)
    (coastingHistory.constraint_on_open_domain_holds_near (Set.Ioi (-1)) isOpen_Ioi
      (fun nearby nearbyInDomain =>
        (coasting_history_solves_both_field_equations nearby nearbyInDomain).1) time inDomain)
    (coasting_history_solves_both_field_equations time inDomain).2

theorem coasting_energy_density_is_positive_and_pressure_is_not_dust
    (time : Real) (inDomain : -1 < time) :
    0 < coastingHistory.density time ∧
      coastingHistory.density time + 3 * coastingHistory.pressure time = 0 := by
  have denominatorPositive : 0 < (1 + time) ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨div_pos (by norm_num) denominatorPositive, ?_⟩
  dsimp [coastingHistory]
  ring

theorem library_derives_the_actual_density_decay_at_reference_time :
    deriv coastingHistory.density 0 = -12 := by
  have conservation := (library_accepts_the_actual_coasting_fluid 0 (by norm_num)).2.2.2.2
  dsimp [HomogeneousFluidHistory.EnergyConservationAt,
    HomogeneousFluidHistory.energyResidual] at conservation
  rw [coasting_radius_rate] at conservation
  norm_num [coastingHistory] at conservation ⊢
  linarith

theorem actual_expansion_does_not_imply_accelerating_expansion :
    (coastingHistory.NonvacuousHomogeneousFluidEvolutionAt 0 ∧
      0 < coastingHistory.rate 0) ∧ ¬(0 < coastingHistory.acceleration 0) := by
  exact ⟨⟨library_accepts_the_actual_coasting_fluid 0 (by norm_num),
    by rw [coasting_radius_rate]; norm_num⟩,
      by rw [coasting_radius_acceleration]; norm_num⟩

def pressureErasedHistory : HomogeneousFluidHistory :=
  { coastingHistory with pressure := fun _ => 0 }

theorem the_constraint_does_not_test_the_fluid_pressure :
    pressureErasedHistory.ConstraintHoldsNear 0 := by
  have near := coastingHistory.constraint_on_open_domain_holds_near (Set.Ioi (-1)) isOpen_Ioi
    (fun nearby nearbyInDomain =>
      (coasting_history_solves_both_field_equations nearby nearbyInDomain).1) 0 (by norm_num)
  exact near

theorem deleting_pressure_work_breaks_conservation_and_evolution :
    (pressureErasedHistory.RegularAt 0 ∧ pressureErasedHistory.ConstraintHoldsNear 0 ∧
      pressureErasedHistory.rate 0 ≠ 0) ∧
        ¬pressureErasedHistory.EnergyConservationAt 0 ∧
          ¬pressureErasedHistory.PressureEquationAt 0 := by
  refine ⟨⟨coasting_history_is_regular 0 (by norm_num),
    the_constraint_does_not_test_the_fluid_pressure, ?_⟩, ?_, ?_⟩
  · change coastingHistory.rate 0 ≠ 0
    rw [coasting_radius_rate]
    norm_num
  · change ¬(coastingHistory.radius 0 * deriv coastingHistory.density 0 +
      3 * coastingHistory.rate 0 * (coastingHistory.density 0 + 0) = 0)
    rw [library_derives_the_actual_density_decay_at_reference_time, coasting_radius_rate]
    norm_num [coastingHistory]
  · change ¬(2 * coastingHistory.radius 0 * coastingHistory.acceleration 0 +
      coastingHistory.rate 0 ^ 2 + 1 ^ 2 - (0 - 1 * 0) * coastingHistory.radius 0 ^ 2 = 0)
    rw [coasting_radius_rate, coasting_radius_acceleration]
    norm_num

theorem library_recovers_pressure_only_with_the_energy_and_motion_inputs :
    coastingHistory.PressureEquationAt 0 := by
  have actual := library_accepts_the_actual_coasting_fluid 0 (by norm_num)
  have near := coastingHistory.constraint_on_open_domain_holds_near (Set.Ioi (-1)) isOpen_Ioi
    (fun nearby nearbyInDomain =>
      (coasting_history_solves_both_field_equations nearby nearbyInDomain).1) 0 (by norm_num)
  exact coastingHistory.moving_constraint_and_conservation_imply_pressure_equation 0
    actual.2.1 near actual.2.2.2.2 (by rw [coasting_radius_rate]; norm_num)

end ClosedUniverseDynamics

end PhysicsLogicConsumer.CosmicVariance
