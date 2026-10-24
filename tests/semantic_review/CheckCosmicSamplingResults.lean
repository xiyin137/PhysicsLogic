import PhysicsLogicConsumer.CosmicVariance

open MeasureTheory ProbabilityTheory PhysicsLogicConsumer.CosmicVariance

variable {Space : Type} [MeasurableSpace Space]

example : ∀ (ell : Nat) (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin (fullSkyModeCount ell) → Space → Real) (signal noise : NNReal),
    (∀ mode, Measurable (modes mode)) → GaussianModeLaw measure modes signal noise →
    (GaussianModeLaw measure modes signal noise →
      GaussianSquaredModeMoments measure modes ((signal + noise : NNReal) : Real)) →
    (∫ realization, powerEstimator modes noise realization ∂measure) = signal ∧
      variance (powerEstimator modes noise) measure =
        2 * ((signal : Real) + noise) ^ 2 / fullSkyModeCount ell ∧
      measure.map (powerEstimator modes noise) =
        gaussianEstimatorLaw (fullSkyModeCount ell) signal noise :=
  full_sky_gaussian_estimator_logic

example : ∀ (ell : Nat) (measure : Measure Space) [IsProbabilityMeasure measure]
    (modes : Fin (fullSkyModeCount ell) → Space → Real) (signal : NNReal),
    0 < (signal : Real) → ∀ (observed : Space) (possible accessible : Space → Prop),
    possible observed ∧ accessible observed →
    (∀ᵐ sample ∂measure, possible sample ∧ accessible sample) →
    (∀ mode, Measurable (modes mode)) → GaussianModeLaw measure modes signal 0 →
    (GaussianModeLaw measure modes signal 0 → GaussianSquaredModeMoments measure modes (signal : Real)) →
    (samplingModel measure modes signal 0 observed possible accessible).NonvacuousPowerSpectrumSamplingVarianceAt :=
  noise_free_cosmic_variance_is_nonvacuous

example : (∫ state, threePointMode state ∂threePointMeasure) = 0 ∧
    (∫ state, threePointMode state ^ 2 ∂threePointMeasure) = 1 ∧
    (∫ state, threePointMode state ^ 4 ∂threePointMeasure) = 3 ∧
    variance (fun state => threePointMode state ^ 2) threePointMeasure = 2 ∧
    threePointMeasure.map threePointMode ≠ gaussianReal 0 1 :=
  matching_moments_do_not_identify_gaussian_law

open InferenceQuantifiers

example : (∀ upper, (∫ state, reading upper state ∂fairMeasure) = target upper ∧
    variance (reading upper) fairMeasure = 1) ∧
    ∀ upper state, decode (reading upper state) = target upper :=
  positive_unbiased_sampling_variance_does_not_exclude_exact_decoding

example : ∀ (first second : NNReal), 0 < first → 0 < second → first ≠ second →
    ¬∃ decodeVariance : Real → Real,
      (∀ᵐ observed ∂gaussianReal 0 first, decodeVariance observed = (first : Real)) ∧
      (∀ᵐ observed ∂gaussianReal 0 second, decodeVariance observed = (second : Real)) :=
  positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder

example : (∀ᵐ observed ∂gaussianReal 0 0,
    (if observed = 0 then 0 else 1 : Real) = 0) ∧
    (∀ᵐ observed ∂gaussianReal 0 1,
      (if observed = 0 then 0 else 1 : Real) = 1) :=
  zero_power_boundary_allows_almost_sure_exact_decoding

#print axioms positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder
