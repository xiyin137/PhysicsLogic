import PhysicsLogic.Framework.StandardCandleAccelerationInference

/-!
Independent finite posterior tests of the two-component region logic used by
Riess 1998 and Perlmutter 1999. This client constructs its own parameter
points, nuisance values, prior, and chi-square contrast. It is not either
historical likelihood, a supernova refit, or a replacement for their
continuous uniform priors and calibration procedures.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.CosmologicalPosterior

open MeasureTheory Set
open PhysicsLogic.Framework.StandardCandlePosterior

noncomputable section

def slow : Parameters := (4 / 5, 1 / 5)
def fast : Parameters := (4 / 5, 3 / 5)

def prior : Measure (Parameters × Real) :=
  Measure.dirac (slow, 60) + Measure.dirac (slow, 70) +
    Measure.dirac (fast, 60) + Measure.dirac (fast, 70)

def likelihood : LikelihoodModel (Parameters × Real) where
  prior := prior
  chiSquare point := if point.1.2 < 1 / 2 then 2 * Real.log 3 else 0

def cosmology : Measure Parameters := NuisanceMarginalization.marginal likelihood.posterior

theorem the_parameter_points_have_opposite_decelerations :
    deceleration slow = 1 / 5 ∧ deceleration fast = -1 / 5 ∧
      slow ∈ positiveLambda ∧ fast ∈ positiveLambda := by
  norm_num [slow, fast, deceleration, positiveLambda]

theorem the_selected_chi_square_contrast_gives_actual_gaussian_weights (nuisance : Real) :
    likelihood.relativeLikelihood (slow, nuisance) = 1 / 3 ∧
      likelihood.relativeLikelihood (fast, nuisance) = 1 := by
  have exponential : Real.exp (-(2 * Real.log 3) / 2) = 1 / 3 := by
    rw [show -(2 * Real.log 3) / 2 = -Real.log 3 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [LikelihoodModel.relativeLikelihood, likelihood, slow, fast, exponential]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem the_normalizer_is_the_sum_over_both_nuisance_values : likelihood.evidence = 8 / 3 := by
  unfold LikelihoodModel.evidence
  rw [show likelihood.prior = prior from rfl]
  simp only [prior, lintegral_add_measure, lintegral_dirac,
    the_selected_chi_square_contrast_gives_actual_gaussian_weights]
  calc
    (1 / 3 : ENNReal) + 1 / 3 + 1 + 1 = (1 + 1) / 3 + (3 / 3 + 3 / 3) := by
      rw [ENNReal.div_add_div_same, ENNReal.div_self (by norm_num) (by norm_num)]
      ac_rfl
    _ = 8 / 3 := by rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]; norm_num

theorem the_computed_normalizer_is_nonzero_and_finite : likelihood.ProperNormalizationAt := by
  rw [LikelihoodModel.ProperNormalizationAt, the_normalizer_is_the_sum_over_both_nuisance_values]
  constructor
  · norm_num
  · exact ENNReal.div_ne_top (by norm_num) (by norm_num)

theorem the_library_normalizes_the_actual_joint_posterior : likelihood.posterior univ = 1 :=
  likelihood.the_posterior_has_total_mass_one_only_after_resolving_normalization
    the_computed_normalizer_is_nonzero_and_finite

theorem the_joint_prior_has_only_nonnegative_matter :
    ∀ᵐ point ∂likelihood.prior, 0 ≤ point.1.1 := by
  apply ae_iff.mpr
  change prior {point | ¬0 ≤ point.1.1} = 0
  norm_num [prior, Measure.add_apply, Measure.dirac_apply, Set.indicator_apply, slow, fast]

theorem the_library_preserves_physical_support_under_likelihood_reweighting :
    ∀ᵐ point ∂likelihood.posterior, 0 ≤ point.1.1 := by
  exact ae_iff.mpr
    (likelihood.posterior_reweighting_preserves_prior_null_sets
      (ae_iff.mp the_joint_prior_has_only_nonnegative_matter))

theorem the_library_normalizes_the_nuisance_marginal : NormalizedPosteriorAt cosmology :=
  NuisanceMarginalization.a_normalized_joint_posterior_gives_the_actual_physical_marginal
    likelihood.posterior the_library_normalizes_the_actual_joint_posterior
      the_library_preserves_physical_support_under_likelihood_reweighting

theorem the_joint_acceleration_integral_is_computed :
    (∫⁻ point in accelerating ×ˢ (univ : Set Real),
      likelihood.relativeLikelihood point ∂likelihood.prior) = 2 := by
  classical
  rw [show likelihood.prior = prior from rfl]
  have slowNot : slow ∉ accelerating := by norm_num [slow, accelerating, deceleration]
  have fastIn : fast ∈ accelerating := by norm_num [fast, accelerating, deceleration]
  simp only [prior, Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac,
    mem_prod, mem_univ, and_true, slowNot, fastIn, if_true, if_false,
    the_selected_chi_square_contrast_gives_actual_gaussian_weights]
  norm_num

theorem the_library_computes_the_marginal_acceleration_probability : cosmology accelerating = 3 / 4 := by
  rw [cosmology, NuisanceMarginalization.marginalization_retains_the_same_parameter_event
    _ _ the_acceleration_region_is_measurable,
    likelihood.the_selected_posterior_event_is_the_normalized_likelihood_integral
      _ (the_acceleration_region_is_measurable.prod MeasurableSet.univ),
    the_joint_acceleration_integral_is_computed, the_normalizer_is_the_sum_over_both_nuisance_values]
  rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc
    (2 : ENNReal) * (3 / 8) = (2 * 3) / 8 := by simp only [div_eq_mul_inv, mul_assoc]
    _ = 3 / 4 := by
      apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      norm_num

theorem the_library_certifies_nonvacuous_acceleration_evidence :
    NonvacuousAccelerationPosteriorAt cosmology (3 / 4) := by
  have half : (1 / 2 : ENNReal) = 2 / 4 := by
    apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num
  apply NuisanceMarginalization.a_normalized_joint_acceleration_calculation_establishes_nonvacuous_evidence
    likelihood.posterior the_library_normalizes_the_actual_joint_posterior
      the_library_preserves_physical_support_under_likelihood_reweighting
  · rw [half]
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
  · rw [← NuisanceMarginalization.marginalization_retains_the_same_parameter_event
      _ _ the_acceleration_region_is_measurable]
    exact the_library_computes_the_marginal_acceleration_probability.ge

theorem the_library_preserves_the_same_q_event :
    cosmology.map deceleration (Iio 0) = 3 / 4 := by
  rw [the_deceleration_pushforward_retains_the_actual_acceleration_event,
    the_library_computes_the_marginal_acceleration_probability]

theorem the_lambda_region_contains_at_least_the_acceleration_probability :
    (3 / 4 : ENNReal) ≤ cosmology positiveLambda := by
  rw [← the_library_computes_the_marginal_acceleration_probability]
  exact the_same_physical_posterior_gives_no_more_acceleration_mass_than_positive_lambda_mass
    _ the_library_normalizes_the_nuisance_marginal.2

def flatLaw : Measure Real := Measure.dirac (1 / 4)

theorem the_library_uses_one_third_not_zero_for_a_flat_prior :
    (flatLaw.map flatEmbedding) accelerating = 0 ∧
      flatLaw (Ioi 0) = 1 := by
  rw [the_flat_prior_uses_the_actual_one_third_acceleration_threshold]
  norm_num [flatLaw, Measure.dirac_apply, Set.indicator_apply]

def coastingLaw : Measure Parameters := Measure.dirac (2 / 3, 1 / 3)

theorem an_independent_coasting_atom_has_unit_weak_and_zero_strict_mass :
    coastingLaw nondecelerating = 1 ∧ coastingLaw accelerating = 0 := by
  norm_num [coastingLaw, Measure.dirac_apply, Set.indicator_apply,
    nondecelerating, accelerating, deceleration]

theorem the_library_retains_the_boundary_mass_instead_of_silently_dropping_it :
    coastingLaw nondecelerating = coastingLaw accelerating + coastingLaw coasting ∧
      coastingLaw nondecelerating ≠ coastingLaw accelerating := by
  refine ⟨weak_acceleration_probability_retains_the_coasting_mass _, ?_⟩
  rw [an_independent_coasting_atom_has_unit_weak_and_zero_strict_mass.1,
    an_independent_coasting_atom_has_unit_weak_and_zero_strict_mass.2]
  norm_num

open PhysicsLogic.Framework.StandardCandleCalibration

def calibration : Calibration where
  hubbleScale := 72
  absoluteMagnitude := -96 / 5
  distanceMpc := 125

theorem the_clients_calibration_has_positive_physical_domain : calibration.Domain := by
  norm_num [calibration, Calibration.Domain]

theorem the_library_identifies_physical_and_hubble_free_predictions :
    calibration.hubbleFreePrediction = calibration.apparentMagnitude :=
  calibration.hubble_free_prediction_is_the_same_apparent_magnitude
    the_clients_calibration_has_positive_physical_domain

theorem the_library_retains_relative_predictions_but_changes_hubble_scale :
    (calibration.rescale (3 / 2)).Domain ∧
      (calibration.rescale (3 / 2)).hubbleFreeDistance = calibration.hubbleFreeDistance ∧
      (calibration.rescale (3 / 2)).hubbleFreeIntercept = calibration.hubbleFreeIntercept ∧
      (calibration.rescale (3 / 2)).apparentMagnitude = calibration.apparentMagnitude ∧
      (calibration.rescale (3 / 2)).hubbleScale ≠ calibration.hubbleScale := by
  refine ⟨calibration.positive_rescaling_preserves_the_physical_domain
    the_clients_calibration_has_positive_physical_domain _ (by norm_num),
    calibration.positive_rescaling_preserves_hubble_free_distance _ (by norm_num),
    calibration.positive_rescaling_preserves_the_fitted_intercept
      the_clients_calibration_has_positive_physical_domain _ (by norm_num),
    calibration.positive_rescaling_preserves_every_apparent_magnitude
      the_clients_calibration_has_positive_physical_domain _ (by norm_num), ?_⟩
  change (3 / 2 : Real) * 72 ≠ 72
  norm_num

theorem the_rescaling_does_not_preserve_an_independently_fixed_absolute_magnitude :
    (calibration.rescale (3 / 2)).absoluteMagnitude ≠ calibration.absoluteMagnitude := by
  have positive : 0 < decimalLog (3 / 2) :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  change calibration.absoluteMagnitude + 5 * decimalLog (3 / 2) ≠ calibration.absoluteMagnitude
  linarith

theorem the_library_breaks_the_freedom_when_absolute_calibration_is_fixed
    (candidate : Calibration) (domain : candidate.Domain)
    (absolute : candidate.absoluteMagnitude = calibration.absoluteMagnitude)
    (distance : candidate.hubbleFreeDistance = calibration.hubbleFreeDistance)
    (prediction : candidate.apparentMagnitude = calibration.apparentMagnitude) :
    candidate.hubbleScale = 72 :=
  candidate.fixed_absolute_calibration_and_same_predictions_identify_the_hubble_scale
    calibration domain the_clients_calibration_has_positive_physical_domain absolute distance prediction

theorem the_library_reconstructs_a_normalization_without_assuming_its_hubble_scale
    (hubble : Real) (positive : 0 < hubble) :
    (Calibration.fromHubbleFree hubble calibration.hubbleFreeIntercept
      calibration.hubbleFreeDistance).apparentMagnitude = calibration.apparentMagnitude := by
  rw [Calibration.reconstruction_retains_the_fitted_apparent_magnitude
    _ _ _ positive (by norm_num [Calibration.hubbleFreeDistance, calibration])]
  exact the_library_identifies_physical_and_hubble_free_predictions

def shiftedNuisance (point : Parameters × Real) : Parameters × Real :=
  (point.1, point.2 + 7)

theorem the_library_preserves_the_cosmological_law_under_nuisance_pushforward :
    NuisanceMarginalization.marginal (likelihood.posterior.map shiftedNuisance) = cosmology := by
  apply NuisanceMarginalization.nuisance_only_pushforward_preserves_cosmological_marginal
  · unfold shiftedNuisance
    fun_prop
  · intro point
    rfl

theorem the_pushed_law_retains_the_computed_acceleration_probability :
    NuisanceMarginalization.marginal (likelihood.posterior.map shiftedNuisance) accelerating = 3 / 4 := by
  rw [the_library_preserves_the_cosmological_law_under_nuisance_pushforward,
    the_library_computes_the_marginal_acceleration_probability]

/-- A new normalized law is not the coordinate image of the old one merely
because it uses the new nuisance coordinate. Its cosmological content differs. -/
def reassignedLaw : Measure (Parameters × Real) := Measure.dirac (slow, 67)

theorem the_library_rejects_reassigning_a_law_instead_of_pushing_it_forward :
    NormalizedPosteriorAt (NuisanceMarginalization.marginal reassignedLaw) ∧
      NuisanceMarginalization.marginal reassignedLaw ≠
        NuisanceMarginalization.marginal (likelihood.posterior.map shiftedNuisance) := by
  have zero : NuisanceMarginalization.marginal reassignedLaw accelerating = 0 := by
    rw [NuisanceMarginalization.marginalization_retains_the_same_parameter_event
      _ _ the_acceleration_region_is_measurable]
    norm_num [reassignedLaw, Measure.dirac_apply, Set.indicator_apply, slow, accelerating, deceleration]
  constructor
  · apply NuisanceMarginalization.a_normalized_joint_posterior_gives_the_actual_physical_marginal
    · simp [reassignedLaw]
    · apply ae_iff.mpr
      norm_num [reassignedLaw, Measure.dirac_apply, Set.indicator_apply, slow]
  · intro same
    have wrong := congrArg (fun law : Measure Parameters => law accelerating) same
    dsimp only at wrong
    rw [zero, the_pushed_law_retains_the_computed_acceleration_probability] at wrong
    exact (ne_of_gt (ENNReal.div_pos (by norm_num) (by norm_num))) wrong.symm

end

noncomputable section

namespace SelectionReuse

set_option backward.isDefEq.respectTransparency false
open PhysicsLogic.Framework.StandardCandleSelection

def low : Population (Bool × Bool) where
  weight := fun _ => 1 / 4
  detectionEfficiency := fun event => if event.2 then 1 else 1 / 5
  distanceModulus := fun _ => 31
  zeroPoint := -19
  shapeCorrection := fun event => if event.1 then 1 / 5 else 0
  residual := fun event => if event.2 then -1 / 5 else 1 / 5
  phaseDimming := fun event => if event.1 then 1 / 5 else 0

def high : Population (Bool × Bool) :=
  { low with
    distanceModulus := fun _ => 42
    detectionEfficiency := fun event => if event.2 then 1 else 1 / 2 }

theorem the_independent_weighted_populations_are_admissible :
    low.Admissible ∧ high.Admissible := by
  norm_num [Population.Admissible, Population.selectedWeight, low, high,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem the_public_api_realizes_both_selections :
    NonvacuousStandardizedSelection low ∧ NonvacuousStandardizedSelection high :=
  ⟨admissible_detection_weights_realize_standardized_selection _ the_independent_weighted_populations_are_admissible.1,
    admissible_detection_weights_realize_standardized_selection _ the_independent_weighted_populations_are_admissible.2⟩

theorem identical_shape_distributions_retain_distinct_negative_residual_shifts :
    (∀ shape : Bool,
      low.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2 ∧
      high.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2) ∧
      (comparisonOf low high).lowShift = -2 / 15 ∧
      (comparisonOf low high).highShift = -1 / 15 := by
  constructor
  · intro shape
    cases shape <;> norm_num [Population.selectedMean, weightedMean, Population.selectedWeight,
      low, high, Fintype.sum_prod_type, Fintype.sum_bool]
  · norm_num [comparisonOf, BiasComparison.lowShift, BiasComparison.highShift,
      Population.populationMean, Population.selectedMean, Population.distanceError,
      Population.standardizedDistance, Population.peakMagnitude, weightedMean,
      Population.selectedWeight, low, high, Fintype.sum_prod_type, Fintype.sum_bool]

theorem the_library_computes_the_surviving_relative_shift :
    (comparisonOf low high).observedContrast - (comparisonOf low high).referenceContrast = 1 / 15 := by
  have inference := two_realized_populations_retain_the_residual_contrast low high
    the_public_api_realizes_both_selections.1 the_public_api_realizes_both_selections.2
  convert inference using 1
  norm_num [Population.populationMean, Population.selectedMean, weightedMean,
    Population.selectedWeight, low, high, Fintype.sum_prod_type, Fintype.sum_bool]

theorem two_bright_tails_do_not_certify_cancellation :
    (comparisonOf low high).lowShift < 0 ∧ (comparisonOf low high).highShift < 0 ∧
      (comparisonOf low high).observedContrast ≠ (comparisonOf low high).referenceContrast := by
  rw [identical_shape_distributions_retain_distinct_negative_residual_shifts.2.1,
    identical_shape_distributions_retain_distinct_negative_residual_shifts.2.2]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro same
  have wrong := the_library_computes_the_surviving_relative_shift
  rw [same, sub_self] at wrong
  norm_num at wrong

def constantOffset : Population (Bool × Bool) := { low with residual := fun _ => 3 / 50 }

theorem no_selection_shift_is_not_exact_absolute_calibration :
    constantOffset.selectionShift = 0 ∧
      ∀ event, constantOffset.standardizedDistance event - constantOffset.distanceModulus event = 3 / 50 := by
  have admissible : constantOffset.Admissible := the_independent_weighted_populations_are_admissible.1
  have realized := admissible_detection_weights_realize_standardized_selection _ admissible
  refine ⟨constant_residuals_have_no_selection_shift _ realized (3 / 50) (fun _ => rfl), ?_⟩
  intro event
  exact (standardization_removes_the_shape_term_but_retains_residual_scatter constantOffset event).2

#check (the_independent_weighted_populations_are_admissible : low.Admissible ∧ high.Admissible)
#check (the_library_computes_the_surviving_relative_shift :
  (comparisonOf low high).observedContrast - (comparisonOf low high).referenceContrast = 1 / 15)
#check (no_selection_shift_is_not_exact_absolute_calibration :
  constantOffset.selectionShift = 0 ∧
    ∀ event, constantOffset.standardizedDistance event - constantOffset.distanceModulus event = 3 / 50)

end SelectionReuse

end
end PhysicsLogicConsumer.CosmologicalPosterior
