import PhysicsLogic.Framework.CoarseGrainedScaling
import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Paradigm.OrderedLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

/-!
An independently constructed finite Ising star tests the distinction in
Kadanoff 1966, pp. 264-265, and Forster-Nelson-Stephen 1977, pp. 736-737:
exact elimination preserves retained predictions, but a closed ansatz for
the reduced model is a separate claim. One hidden spin couples pairwise to
four retained spins at beta = 1 and K = log(2)/2. Every marginal weight,
correlation, and effective-energy coefficient is computed from that energy.

This finite witness is not the thermodynamic critical Ising model or a
randomly stirred fluid, and does not refute controlled RG truncations.
Only public framework APIs are imported; no production paper or witness
supplies the counterexample.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.CoarseGraining

open PhysicsLogic.Framework
open MeasureTheory
open scoped BigOperators

abbrev Outer := Bool × Bool × Bool × Bool
abbrev Micro := Bool × Outer

def spin (value : Bool) : Real := if value then 1 else -1

def coordinate (configuration : Outer) : Fin 4 -> Real :=
  ![spin configuration.1, spin configuration.2.1,
    spin configuration.2.2.1, spin configuration.2.2.2]

def magnetization (configuration : Outer) : Real :=
  ∑ site, coordinate configuration site

def fourSpin (configuration : Outer) : Real :=
  ∏ site, coordinate configuration site

def star : FiniteCanonicalData Micro where
  beta := 1
  energy := fun configuration =>
    -(Real.log 2 / 2) * spin configuration.1 * magnetization configuration.2

def reducedWeight (configuration : Outer) : Real :=
  ∑ hidden, star.boltzmannWeight (hidden, configuration)

def reducedProbability (configuration : Outer) : Real :=
  ∑ hidden, star.probability (hidden, configuration)

def reducedEnergy (configuration : Outer) : Real :=
  -Real.log (reducedWeight configuration)

def reducedWeightFormula (configuration : Outer) : Real :=
  if configuration.1 = configuration.2.1 ∧
      configuration.1 = configuration.2.2.1 ∧
      configuration.1 = configuration.2.2.2 then 17 / 4
  else if fourSpin configuration = -1 then 5 / 2 else 2

theorem exact_hidden_spin_sum (configuration : Outer) :
    reducedWeight configuration = reducedWeightFormula configuration := by
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have e2 : Real.exp (Real.log 2 * 2) = 4 := by
    rw [show Real.log 2 * 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, e1]
    norm_num
  have en1 : Real.exp (-(Real.log 2)) = 1 / 2 := by rw [Real.exp_neg, e1]; norm_num
  have en2 : Real.exp (-(Real.log 2 * 2)) = 1 / 4 := by rw [Real.exp_neg, e2]; norm_num
  rcases configuration with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  all_goals
    norm_num [reducedWeight, reducedWeightFormula, FiniteCanonicalData.boltzmannWeight,
      star, magnetization, fourSpin, coordinate, spin, Fintype.sum_bool,
      Fin.sum_univ_succ, Fin.prod_univ_succ]
  all_goals try ring_nf
  all_goals try simp only [e1, e2, en1, en2]
  all_goals norm_num

theorem the_star_partition_is_computed : star.partition = 81 / 2 := by
  unfold FiniteCanonicalData.partition
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ configuration, reducedWeight configuration) = _
  simp_rw [exact_hidden_spin_sum]
  norm_num [reducedWeightFormula, fourSpin, coordinate, spin,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ]

theorem the_marginal_is_normalized : (∑ configuration, reducedProbability configuration) = 1 := by
  unfold reducedProbability
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact star.finite_canonical_probabilities_sum_to_one

theorem reduced_probability_is_the_normalized_hidden_spin_sum (configuration : Outer) :
    reducedProbability configuration = reducedWeight configuration / star.partition := by
  simp only [reducedProbability, FiniteCanonicalData.probability, ← Finset.sum_div,
    reducedWeight]

theorem exact_reduced_pair_correlation :
    (∑ configuration, reducedProbability configuration *
      (coordinate configuration 0 * coordinate configuration 1)) = 1 / 9 := by
  simp_rw [reduced_probability_is_the_normalized_hidden_spin_sum,
    the_star_partition_is_computed, exact_hidden_spin_sum]
  norm_num [reducedWeightFormula, fourSpin, coordinate, spin,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ]

theorem exact_reduced_four_spin_correlation :
    (∑ configuration, reducedProbability configuration * fourSpin configuration) = 1 / 81 := by
  simp_rw [reduced_probability_is_the_normalized_hidden_spin_sum,
    the_star_partition_is_computed, exact_hidden_spin_sum]
  norm_num [reducedWeightFormula, fourSpin, coordinate, spin,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ]

def pairwiseEnergy (constant : Real) (field : Fin 4 -> Real)
    (coupling : Fin 4 -> Fin 4 -> Real) (configuration : Outer) : Real :=
  constant + (∑ site, field site * coordinate configuration site) +
    ∑ left, ∑ right, coupling left right *
      coordinate configuration left * coordinate configuration right

def IsPairwiseEnergy (energy : Outer -> Real) : Prop :=
  ∃ constant field coupling, energy = pairwiseEnergy constant field coupling

def fourSpinCoefficient (energy : Outer -> Real) : Real :=
  (∑ configuration, fourSpin configuration * energy configuration) / 16

theorem every_pairwise_energy_has_zero_four_spin_coefficient
    (constant : Real) (field : Fin 4 -> Real) (coupling : Fin 4 -> Fin 4 -> Real) :
    fourSpinCoefficient (pairwiseEnergy constant field coupling) = 0 := by
  simp [fourSpinCoefficient, pairwiseEnergy, fourSpin, coordinate, spin,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem exact_reduced_energy_has_the_computed_four_spin_coefficient :
    fourSpinCoefficient reducedEnergy = Real.log (625 / 544) / 8 := by
  have computed : fourSpinCoefficient reducedEnergy =
      (-(2 * Real.log (17 / 4)) + 8 * Real.log (5 / 2) - 6 * Real.log 2) / 16 := by
    unfold fourSpinCoefficient reducedEnergy
    simp_rw [exact_hidden_spin_sum]
    norm_num [reducedWeightFormula, fourSpin, coordinate, spin,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ]
    ring
  have logarithm :
      -(2 * Real.log (17 / 4)) + 8 * Real.log (5 / 2) - 6 * Real.log 2 =
        2 * Real.log (625 / 544) := by
    rw [Real.log_div (by norm_num : (17 : Real) ≠ 0) (by norm_num),
      Real.log_div (by norm_num : (5 : Real) ≠ 0) (by norm_num),
      Real.log_div (by norm_num : (625 : Real) ≠ 0) (by norm_num)]
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow,
      show (625 : Real) = 5 ^ 4 by norm_num, Real.log_pow,
      show (544 : Real) = 17 * 2 ^ 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [computed, logarithm]
  ring

theorem exact_reduced_energy_has_a_positive_four_spin_coefficient :
    0 < fourSpinCoefficient reducedEnergy := by
  rw [exact_reduced_energy_has_the_computed_four_spin_coefficient]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem exact_spin_elimination_does_not_preserve_pairwise_energy :
    (∑ configuration, reducedProbability configuration) = 1 ∧
      ¬IsPairwiseEnergy reducedEnergy := by
  refine ⟨the_marginal_is_normalized, ?_⟩
  rintro ⟨constant, field, coupling, representation⟩
  have zero := every_pairwise_energy_has_zero_four_spin_coefficient constant field coupling
  rw [← representation] at zero
  have positive := exact_reduced_energy_has_a_positive_four_spin_coefficient
  linarith

def reduction : StatisticalCoarseGraining.Data Micro Outer where
  microscopicLaw := star.law
  retain := Prod.snd

theorem the_star_energy_contains_only_hidden_outer_pair_interactions (configuration : Micro) :
    star.energy configuration =
      ∑ site, -(Real.log 2 / 2) * spin configuration.1 * coordinate configuration.2 site := by
  simp only [star, magnetization, Finset.mul_sum]

theorem the_library_normalizes_the_microscopic_star_law : IsProbabilityMeasure star.law :=
  star.finite_canonical_probability_law_is_normalized

theorem the_library_retains_every_outer_observable_law (observable : Outer -> Real) :
    reduction.NonvacuousRetainedPredictionAt observable :=
  reduction.actual_probability_projection_realizes_nonvacuous_retained_predictions
    observable the_library_normalizes_the_microscopic_star_law measurable_snd (measurable_of_finite _)

theorem the_retained_law_is_the_actual_finite_marginal :
    reduction.retainedLaw = (star.pmf.map Prod.snd).toMeasure :=
  PMF.toMeasure_map Prod.snd star.pmf measurable_snd

theorem the_mapped_pmf_has_the_computed_marginal (configuration : Outer) :
    ((star.pmf.map Prod.snd) configuration).toReal = reducedProbability configuration := by
  have probability : (star.pmf.map Prod.snd) configuration =
      ENNReal.ofReal (reducedProbability configuration) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [FiniteCanonicalData.pmf, PMF.ofFintype_apply]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun hidden _ => le_of_lt (star.finite_canonical_probability_is_positive
        (hidden, configuration)))]
    rfl
  rw [probability, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg (fun hidden _ =>
    le_of_lt (star.finite_canonical_probability_is_positive (hidden, configuration)))

theorem the_retained_mean_is_the_actual_marginal_sum (observable : Outer -> Real) :
    (∫ configuration, observable configuration ∂reduction.retainedLaw) =
      ∑ configuration, reducedProbability configuration * observable configuration := by
  rw [the_retained_law_is_the_actual_finite_marginal, PMF.integral_eq_sum]
  simp only [the_mapped_pmf_has_the_computed_marginal, smul_eq_mul]

theorem the_library_matches_the_computed_microscopic_pair_mean :
    (∫ configuration, coordinate configuration.2 0 * coordinate configuration.2 1 ∂star.law) =
      1 / 9 := by
  let observable : Outer -> Real := fun configuration =>
    coordinate configuration 0 * coordinate configuration 1
  have preserved := reduction.a_nonvacuous_integrable_retained_observable_has_the_microscopic_mean
    observable (the_library_retains_every_outer_observable_law observable) (by
      rw [the_retained_law_is_the_actual_finite_marginal]
      exact Integrable.of_finite)
  rw [the_retained_mean_is_the_actual_marginal_sum] at preserved
  change (∑ configuration, reducedProbability configuration *
      (coordinate configuration 0 * coordinate configuration 1)) = _ at preserved
  rw [exact_reduced_pair_correlation] at preserved
  exact preserved.symm

theorem positive_probability_hidden_spins_cannot_be_reconstructed :
    0 < star.probability (true, true, true, true, true) ∧
      0 < star.probability (false, true, true, true, true) ∧
      ¬reduction.RetainedObservableAt (fun configuration => spin configuration.1) := by
  refine ⟨star.finite_canonical_probability_is_positive _,
    star.finite_canonical_probability_is_positive _, ?_⟩
  exact reduction.different_values_on_one_retained_fiber_obstruct_observable_reconstruction
    _ (true, true, true, true, true) (false, true, true, true, true) rfl (by norm_num [spin])

theorem two_step_reduction_preserves_the_actual_magnetization_law :
    (reduction.followedBy magnetization).retainedLaw = reduction.retainedLaw.map magnetization :=
  reduction.successive_eliminations_have_the_composed_retained_law
    magnetization measurable_snd (measurable_of_finite _)

theorem positive_probability_hidden_spins_cannot_be_reconstructed_almost_surely :
    ¬∃ observable : Outer -> Real,
      (fun configuration : Micro => spin configuration.1) =ᵐ[star.law] observable ∘ Prod.snd := by
  have nonNull (configuration : Micro) : star.law {configuration} ≠ 0 := by
    intro zero
    have mass := congrArg ENNReal.toReal zero
    change (star.pmf.toMeasure {configuration}).toReal = 0 at mass
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      FiniteCanonicalData.finite_canonical_pmf_has_the_computed_probability] at mass
    exact (star.finite_canonical_probability_is_positive configuration).ne' mass
  exact reduction.non_null_fiber_values_obstruct_almost_sure_observable_reconstruction
    (fun configuration => spin configuration.1)
    (true, true, true, true, true) (false, true, true, true, true)
    (nonNull _) (nonNull _) rfl (by norm_num [spin])

/-- A diagnostic with one impossible microscopic state, unlike the finite-temperature star. -/
def nullHiddenControl : StatisticalCoarseGraining.Data Bool Unit where
  microscopicLaw := Measure.dirac true
  retain := fun _ => ()

theorem a_null_fiber_disagreement_blocks_only_pointwise_recovery :
    nullHiddenControl.microscopicLaw {false} = 0 ∧
      nullHiddenControl.microscopicLaw {true} = 1 ∧
        ¬nullHiddenControl.RetainedObservableAt spin ∧
          spin =ᵐ[nullHiddenControl.microscopicLaw]
            (fun _ : Unit => (1 : Real)) ∘ nullHiddenControl.retain := by
  refine ⟨by simp [nullHiddenControl], by simp [nullHiddenControl], ?_, ?_⟩
  · exact nullHiddenControl.different_values_on_one_retained_fiber_obstruct_observable_reconstruction
      spin true false rfl (by norm_num [spin])
  · change ∀ᵐ value ∂Measure.dirac true, spin value = 1
    simp [spin]

def doubledMagnetization : Real ≃ᵐ Real := MeasurableEquiv.mulLeft₀ 2 (by norm_num)

theorem invertible_rescaling_preserves_the_correctly_reexpressed_magnetization_law :
    ((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization).map
        ((fun value : Real => value ^ 2) ∘ doubledMagnetization.symm) =
      (reduction.followedBy magnetization).retainedLaw.map (fun value : Real => value ^ 2) :=
  (reduction.followedBy magnetization)
    |>.an_invertible_reexpression_preserves_the_reexpressed_observable_law
      doubledMagnetization (fun value : Real => value ^ 2) (by fun_prop)

theorem exact_reduced_magnetization_square_mean :
    (∫ configuration, magnetization configuration ^ 2 ∂reduction.retainedLaw) = 16 / 3 := by
  rw [the_retained_mean_is_the_actual_marginal_sum]
  simp_rw [reduced_probability_is_the_normalized_hidden_spin_sum,
    the_star_partition_is_computed, exact_hidden_spin_sum]
  norm_num [magnetization, reducedWeightFormula, fourSpin, coordinate, spin,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem doubling_the_coordinate_changes_an_unreexpressed_second_moment :
    (∫ value, value ^ 2
      ∂((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization)) = 64 / 3 := by
  rw [integral_map_of_stronglyMeasurable doubledMagnetization.measurable (by fun_prop),
    two_step_reduction_preserves_the_actual_magnetization_law,
    integral_map_of_stronglyMeasurable (measurable_of_finite magnetization) (by fun_prop)]
  change (∫ configuration, (2 * magnetization configuration) ^ 2 ∂reduction.retainedLaw) = _
  simp_rw [mul_pow]
  rw [integral_const_mul, exact_reduced_magnetization_square_mean]
  norm_num

theorem preserved_reexpressed_laws_do_not_fix_unreexpressed_observable_values :
    ((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization).map
        ((fun value : Real => value ^ 2) ∘ doubledMagnetization.symm) =
      (reduction.followedBy magnetization).retainedLaw.map (fun value : Real => value ^ 2) ∧
      (∫ value, value ^ 2
        ∂((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization)) ≠
        ∫ configuration, magnetization configuration ^ 2 ∂reduction.retainedLaw := by
  refine ⟨invertible_rescaling_preserves_the_correctly_reexpressed_magnetization_law, ?_⟩
  rw [doubling_the_coordinate_changes_an_unreexpressed_second_moment,
    exact_reduced_magnetization_square_mean]
  norm_num

structure PairwiseModel where
  constant : Real
  field : Fin 4 -> Real
  coupling : Fin 4 -> Fin 4 -> Real

def PairwiseModel.canonical (model : PairwiseModel) : FiniteCanonicalData Outer where
  beta := 1
  energy := pairwiseEnergy model.constant model.field model.coupling

def pairwiseLawFamily (model : PairwiseModel) : Measure Outer := model.canonical.law

theorem the_exact_coarse_law_is_not_closed_in_the_pairwise_gibbs_family :
    ¬reduction.ClosedInModelFamilyAt pairwiseLawFamily := by
  rintro ⟨model, identifiesLaw⟩
  have weights (configuration : Outer) :
      model.canonical.probability configuration = reducedProbability configuration := by
    have equalSingleton := congrArg (fun law : Measure Outer => (law {configuration}).toReal)
      identifiesLaw
    change (model.canonical.pmf.toMeasure {configuration}).toReal =
      (reduction.retainedLaw {configuration}).toReal at equalSingleton
    rw [the_retained_law_is_the_actual_finite_marginal,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      FiniteCanonicalData.finite_canonical_pmf_has_the_computed_probability,
      the_mapped_pmf_has_the_computed_marginal] at equalSingleton
    exact equalSingleton
  apply exact_spin_elimination_does_not_preserve_pairwise_energy.2
  refine ⟨model.constant + Real.log model.canonical.partition - Real.log star.partition,
    model.field, model.coupling, ?_⟩
  funext configuration
  have weightPositive : 0 < reducedWeight configuration :=
    Finset.sum_pos (fun hidden _ => Real.exp_pos _) Finset.univ_nonempty
  have logEquality := congrArg Real.log (weights configuration)
  rw [model.canonical.finite_canonical_log_probability_is_energy_and_partition,
    reduced_probability_is_the_normalized_hidden_spin_sum,
    Real.log_div (ne_of_gt weightPositive) (ne_of_gt star.finite_partition_is_positive)] at logEquality
  change -1 * pairwiseEnergy model.constant model.field model.coupling configuration -
    Real.log model.canonical.partition =
      Real.log (reducedWeight configuration) - Real.log star.partition at logEquality
  unfold reducedEnergy pairwiseEnergy
  unfold pairwiseEnergy at logEquality
  linarith

theorem computed_coarse_graining_preserves_predictions_but_not_pairwise_model_closure :
    reduction.NonvacuousRetainedPredictionAt (fun configuration =>
      coordinate configuration 0 * coordinate configuration 1) ∧
      (∫ configuration, coordinate configuration 0 * coordinate configuration 1
        ∂reduction.retainedLaw) = 1 / 9 ∧
      ¬reduction.ClosedInModelFamilyAt pairwiseLawFamily := by
  refine ⟨the_library_retains_every_outer_observable_law _, ?_,
    the_exact_coarse_law_is_not_closed_in_the_pairwise_gibbs_family⟩
  rw [the_retained_mean_is_the_actual_marginal_sum]
  exact exact_reduced_pair_correlation

/-!
An independent one-dimensional zero-field Ising transition law tests actual
successive decimation. Normalized Boltzmann weights produce the ferro- and
antiferromagnetic kernels; their iterated correlations are calculated from
those kernels. The model has no finite-temperature critical point and is not
used as a realization of Kadanoff's critical scaling assumptions.
-/

namespace MarkovDecimation

open PhysicsLogic.Framework.ObservableScaleTransport

def transition (bond : Real) (source target : Bool) : Real :=
  (1 + bond * spin source * spin target) / 2

theorem the_actual_spin_transition_is_stochastic
    (bond : Real) (lower : -1 ≤ bond) (upper : bond ≤ 1) :
    (∀ source target, 0 ≤ transition bond source target) ∧
      ∀ source, ∑ target, transition bond source target = 1 := by
  constructor
  · intro source target
    cases source <;> cases target <;> simp [transition, spin] <;> linarith
  · intro source
    cases source <;> simp [transition, spin] <;> ring

theorem the_kernel_preserves_the_uniform_spin_distribution (bond : Real) :
    (∀ target, ∑ source, (1 / 2 : Real) * transition bond source target = 1 / 2) ∧
      (∑ source, (1 / 2 : Real) * spin source) = 0 := by
  constructor
  · intro target
    cases target <;> simp [transition, spin] <;> ring
  · norm_num [spin, Fintype.sum_bool]

def ferromagneticPairEnergy (source target : Bool) : Real :=
  if source = target then -Real.log 3 else 0

def antiferromagneticPairEnergy (source target : Bool) : Real :=
  if source = target then 0 else -Real.log 3

set_option backward.isDefEq.respectTransparency false in
theorem the_two_spin_kernels_are_normalized_Ising_boltzmann_weights :
    (∀ source target, transition (1 / 2) source target =
      Real.exp (-ferromagneticPairEnergy source target) / 4) ∧
    (∀ source target, transition (-1 / 2) source target =
      Real.exp (-antiferromagneticPairEnergy source target) / 4) := by
  constructor <;> intro source target <;> cases source <;> cases target <;>
    norm_num [transition, spin, ferromagneticPairEnergy, antiferromagneticPairEnergy,
      Real.exp_log (by norm_num : (0 : Real) < 3)]

theorem eliminating_one_spin_multiplies_the_bond_parameter
    (first second : Real) (source target : Bool) :
    (∑ middle, transition first source middle * transition second middle target) =
      transition (first * second) source target := by
  cases source <;> cases target <;> simp [transition, spin] <;> ring

def iteratedTransition (bond : Real) : Nat -> Bool -> Bool -> Real
  | 0, source, target => if source = target then 1 else 0
  | distance + 1, source, target =>
      ∑ middle, iteratedTransition bond distance source middle * transition bond middle target

set_option backward.isDefEq.respectTransparency false in
theorem the_iterated_transition_retains_the_actual_bond_power (bond : Real) (distance : Nat) :
    ∀ source target, iteratedTransition bond distance source target =
      transition (bond ^ distance) source target := by
  induction distance with
  | zero =>
      intro source target
      cases source <;> cases target <;> norm_num [iteratedTransition, transition, spin]
  | succ distance inductionHypothesis =>
      intro source target
      simp only [iteratedTransition, inductionHypothesis]
      rw [eliminating_one_spin_multiplies_the_bond_parameter, pow_succ]

def correlation (bond : Real) (distance : Nat) : Real :=
  ∑ source, ∑ target, (1 / 2 : Real) * iteratedTransition bond distance source target *
    spin source * spin target

theorem the_spin_correlation_is_computed_from_the_transition_law (bond : Real) (distance : Nat) :
    correlation bond distance = bond ^ distance := by
  simp only [correlation, the_iterated_transition_retains_the_actual_bond_power]
  simp [transition, spin]
  ring

def blockTwo : Data Nat where
  domain := fun distance => ∃ retainedDistance, distance = 2 * retainedDistance
  argument := fun distance => distance / 2
  prefactor := 1

theorem exact_decimation_retains_the_even_separation_correlation (bond : Real) :
    blockTwo.NonvacuousExactAgreementAt (correlation bond) (correlation (bond ^ 2)) := by
  refine ⟨⟨2, 1, rfl⟩, ?_⟩
  intro distance domain
  obtain ⟨retainedDistance, rfl⟩ := domain
  change correlation bond (2 * retainedDistance) =
    1 * correlation (bond ^ 2) (2 * retainedDistance / 2)
  rw [the_spin_correlation_is_computed_from_the_transition_law,
    the_spin_correlation_is_computed_from_the_transition_law]
  have half : 2 * retainedDistance / 2 = retainedDistance := by omega
  rw [half, one_mul, ← pow_mul]

theorem two_decimations_have_an_actual_common_separation :
    (blockTwo.followedBy blockTwo).domain 4 :=
  ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩

theorem the_library_composes_two_actual_Ising_decimations (bond : Real) :
    (blockTwo.followedBy blockTwo).NonvacuousExactAgreementAt
      (correlation bond) (correlation ((bond ^ 2) ^ 2)) :=
  Data.exact_agreements_compose_on_an_inhabited_transformed_domain
    blockTwo blockTwo (correlation bond) (correlation (bond ^ 2))
    (correlation ((bond ^ 2) ^ 2))
    (exact_decimation_retains_the_even_separation_correlation bond)
    (exact_decimation_retains_the_even_separation_correlation (bond ^ 2))
    ⟨4, two_decimations_have_an_actual_common_separation⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_twice_decimated_correlation_has_its_actual_value :
    correlation (1 / 2) 4 = correlation (1 / 16) 1 ∧
      correlation (1 / 2) 4 = 1 / 16 := by
  have comparison := (the_library_composes_two_actual_Ising_decimations (1 / 2)).2
    4 two_decimations_have_an_actual_common_separation
  constructor
  · norm_num [Data.followedBy, blockTwo] at comparison
    exact comparison
  · norm_num [the_spin_correlation_is_computed_from_the_transition_law]

set_option backward.isDefEq.respectTransparency false in
theorem equal_decimated_Ising_laws_do_not_reconstruct_the_nearest_neighbor_correlation :
    (∀ source target, transition ((1 / 2 : Real) ^ 2) source target =
      transition ((-1 / 2 : Real) ^ 2) source target) ∧
    (∀ distance, correlation ((1 / 2 : Real) ^ 2) distance =
      correlation ((-1 / 2 : Real) ^ 2) distance) ∧
      correlation (1 / 2) 1 ≠ correlation (-1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [the_spin_correlation_is_computed_from_the_transition_law]

theorem the_first_even_separation_need_not_survive_a_second_decimation :
    blockTwo.NonvacuousExactAgreementAt (correlation (1 / 2)) (correlation (1 / 4)) ∧
      blockTwo.domain 2 ∧ ¬(blockTwo.followedBy blockTwo).domain 2 := by
  have first := exact_decimation_retains_the_even_separation_correlation (1 / 2)
  refine ⟨?_, ⟨1, rfl⟩, ?_⟩
  · norm_num at first
    exact first
  · rintro ⟨_firstDomain, retainedDistance, impossible⟩
    change 1 = 2 * retainedDistance at impossible
    omega

/-!
Conditioning on retained endpoint spins is not an inverse of decimation.
The original bond supplies the conditional distribution of the eliminated
spin. Together with the retained distribution it reconstructs the joint law,
not the actual eliminated value. This finite diagnostic is not an additional
claim of Kadanoff's critical-cell argument or FNS's fluid calculation.
-/

/-- The quotient is a conditional probability only at a positive-mass endpoint
event in a stochastic model. In particular, Lean's value at a zero denominator
must not be interpreted as a normalized conditional law. -/
def conditionalMiddleProbability (bond : Real) (source target middle : Bool) : Real :=
  transition bond source middle * transition bond middle target /
    transition (bond ^ 2) source target

theorem conditioning_on_supported_endpoints_gives_a_probability_distribution
    (bond : Real) (lower : -1 ≤ bond) (upper : bond ≤ 1)
    (source target : Bool) (supported : 0 < transition (bond ^ 2) source target) :
    (∀ middle, 0 ≤ conditionalMiddleProbability bond source target middle) ∧
      (∑ middle, conditionalMiddleProbability bond source target middle) = 1 := by
  have nonnegative := (the_actual_spin_transition_is_stochastic bond lower upper).1
  constructor
  · intro middle
    exact div_nonneg (mul_nonneg (nonnegative source middle) (nonnegative middle target))
      supported.le
  · simp only [conditionalMiddleProbability, ← Finset.sum_div]
    rw [eliminating_one_spin_multiplies_the_bond_parameter, ← pow_two]
    exact div_self supported.ne'

theorem the_conditional_factor_recovers_each_supported_joint_weight
    (bond : Real) (source target middle : Bool)
    (supported : 0 < transition (bond ^ 2) source target) :
    transition (bond ^ 2) source target * conditionalMiddleProbability bond source target middle =
      transition bond source middle * transition bond middle target := by
  unfold conditionalMiddleProbability
  exact mul_div_cancel₀ _ supported.ne'

/-- Equality for every function of all three spins, not only retained-spin
observables. The conditional model is additional input to this reconstruction;
it is calculated from the original bond, not from the squared bond alone. -/
theorem the_conditional_model_restores_all_three_spin_predictions
    (bond : Real) (lower : -1 ≤ bond) (upper : bond ≤ 1)
    (supported : ∀ source target, 0 < transition (bond ^ 2) source target) :
    (∀ source target,
      (∀ middle, 0 ≤ conditionalMiddleProbability bond source target middle) ∧
        (∑ middle, conditionalMiddleProbability bond source target middle) = 1) ∧
      ∀ observable : Bool → Bool → Bool → Real,
        (∑ source, ∑ middle, ∑ target,
          (1 / 2 : Real) * transition bond source middle * transition bond middle target *
            observable source middle target) =
          ∑ source, ∑ target, (1 / 2 : Real) * transition (bond ^ 2) source target *
            ∑ middle, conditionalMiddleProbability bond source target middle *
              observable source middle target := by
  refine ⟨fun source target => conditioning_on_supported_endpoints_gives_a_probability_distribution
    bond lower upper source target (supported source target), ?_⟩
  intro observable
  apply Finset.sum_congr rfl
  intro source _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro target _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro middle _
  have joint := the_conditional_factor_recovers_each_supported_joint_weight
    bond source target middle (supported source target)
  calc
    _ = (1 / 2 : Real) * (transition bond source middle * transition bond middle target) *
        observable source middle target := by ring
    _ = (1 / 2 : Real) * (transition (bond ^ 2) source target *
        conditionalMiddleProbability bond source target middle) *
          observable source middle target := by rw [joint]
    _ = _ := by ring

theorem equal_decimated_laws_do_not_identify_the_conditional_model :
    (∀ source target, transition ((1 / 2 : Real) ^ 2) source target =
      transition ((-1 / 2 : Real) ^ 2) source target) ∧
      (∀ source target, 0 < transition ((1 / 2 : Real) ^ 2) source target) ∧
        conditionalMiddleProbability (1 / 2) true true true = 9 / 10 ∧
          conditionalMiddleProbability (-1 / 2) true true true = 1 / 10 := by
  refine ⟨by norm_num, ?_, by norm_num [conditionalMiddleProbability, transition, spin],
    by norm_num [conditionalMiddleProbability, transition, spin]⟩
  intro source target
  cases source <;> cases target <;> norm_num [transition, spin]

theorem conditional_prediction_does_not_recover_the_actual_eliminated_spin :
    conditionalMiddleProbability (1 / 2) true true true = 9 / 10 ∧
      conditionalMiddleProbability (1 / 2) true true false = 1 / 10 ∧
        ¬∃ decode : Bool × Bool → Bool, ∀ source middle target,
          0 < (1 / 2 : Real) * transition (1 / 2) source middle *
            transition (1 / 2) middle target → decode (source, target) = middle := by
  refine ⟨by norm_num [conditionalMiddleProbability, transition, spin],
    by norm_num [conditionalMiddleProbability, transition, spin], ?_⟩
  rintro ⟨decode, recovers⟩
  have up := recovers true true true (by norm_num [transition, spin])
  have down := recovers true false true (by norm_num [transition, spin])
  exact Bool.noConfusion (up.symm.trans down)

theorem zero_mass_endpoints_do_not_define_a_normalized_conditional_law :
    transition ((1 : Real) ^ 2) true false = 0 ∧
      (∑ middle, conditionalMiddleProbability 1 true false middle) = 0 ∧
        (∑ middle, conditionalMiddleProbability 1 true false middle) ≠ 1 := by
  norm_num [conditionalMiddleProbability, transition, spin, Fintype.sum_bool]

/-!
Kadanoff p. 264 requires blocks smaller than the correlation length; FNS
pp. 736-737 distinguish finite elimination from asymptotic infrared behavior.
The following exact one-dimensional test does not realize either paper's
critical or hydrodynamic approximation. The alignment index parametrizes
strict stochastic kernels approaching bond = 1, not physical temperature.
The distance 2^steps is in the original lattice units. Its growth is spatial
decimation, not time evolution or thermal relaxation.
-/
namespace LimitingRegime

open Filter Topology PhysicsLogic.Paradigm.OrderedLimits

/-- Each finite index is strictly inside the ferromagnetic kernel domain. -/
def alignmentApproach (index : Nat) : Real := 1 - (1 / 2 : Real) ^ (index + 1)

/-- First coordinate: decimation steps; second: approach to perfect alignment. -/
def limitFamily : ObservableLimitFamily Nat Nat Real where
  valueAt := fun steps index => correlation (alignmentApproach index) (2 ^ steps)
  firstApproach := atTop
  secondApproach := atTop

/-- Row normalization conditions on the source spin. The two-spin joint law
also includes the uniform source probability 1/2 used in `correlation`. -/
theorem strict_bonds_are_normalized_Ising_transition_weights
    (bond : Real) (strict : |bond| < 1) :
    let energy := fun source target : Bool =>
      if source = target then -Real.log (1 + bond) else -Real.log (1 - bond)
    (∀ source target, energy source target =
      -(Real.log (1 + bond) + Real.log (1 - bond)) / 2 -
        ((Real.log (1 + bond) - Real.log (1 - bond)) / 2) * spin source * spin target) ∧
      (∀ source target, transition bond source target = Real.exp (-energy source target) / 2) ∧
        (∀ source target, 0 < transition bond source target) ∧
          ∀ source, ∑ target, transition bond source target = 1 := by
  have bounds := abs_lt.mp strict
  have plus : 0 < 1 + bond := by linarith
  have minus : 0 < 1 - bond := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_, (the_actual_spin_transition_is_stochastic bond bounds.1.le bounds.2.le).2⟩
  · intro source target
    cases source <;> cases target <;> simp [spin] <;> ring
  · intro source target
    cases source <;> cases target <;>
      simp [transition, spin, Real.exp_log plus, Real.exp_log minus] <;> ring
  · intro source target
    cases source <;> cases target <;> simp [transition, spin] <;> linarith

theorem fixed_strict_bond_correlations_decay_under_decimation
    (bond : Real) (strict : |bond| < 1) :
    Tendsto (fun steps : Nat => correlation bond (2 ^ steps)) atTop (𝓝 0) := by
  simp only [the_spin_correlation_is_computed_from_the_transition_law]
  exact (tendsto_pow_atTop_nhds_zero_iff.mpr strict).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : Nat)))

/-- A fixed distance from the boundary gives a common cutoff. -/
theorem a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff
    (radius : Real) (nonnegative : 0 ≤ radius) (belowOne : radius < 1) :
    ∀ epsilon > 0, ∃ cutoff : Nat, ∀ steps, cutoff ≤ steps →
      ∀ bond : Real, |bond| ≤ radius → |correlation bond (2 ^ steps)| < epsilon := by
  have tends := fixed_strict_bond_correlations_decay_under_decimation radius
    (by rwa [abs_of_nonneg nonnegative])
  intro epsilon positive
  obtain ⟨cutoff, small⟩ := (Metric.tendsto_atTop.mp tends) epsilon positive
  refine ⟨cutoff, fun steps later bond within => ?_⟩
  have bound := small steps later
  rw [Real.dist_eq, sub_zero, the_spin_correlation_is_computed_from_the_transition_law,
    abs_pow, abs_of_nonneg nonnegative] at bound
  rw [the_spin_correlation_is_computed_from_the_transition_law, abs_pow]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (abs_nonneg bond) within _) bound

theorem alignment_approach_stays_strict_and_reaches_the_boundary :
    (∀ index, 0 < alignmentApproach index ∧ alignmentApproach index < 1) ∧
      Tendsto alignmentApproach atTop (𝓝 1) := by
  constructor
  · intro index
    have positive : 0 < (1 / 2 : Real) ^ (index + 1) := by positivity
    have below : (1 / 2 : Real) ^ (index + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    unfold alignmentApproach
    constructor <;> linarith
  · have decays := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : Real) ≤ 1 / 2) (by norm_num : (1 / 2 : Real) < 1)
    have shifted := decays.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun index : Nat => 1 - (1 / 2 : Real) ^ (index + 1)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : Real))).sub shifted

theorem each_fixed_decimation_retains_the_aligned_boundary (steps : Nat) :
    Tendsto (fun index => limitFamily.valueAt steps index) atTop (𝓝 1) := by
  simpa [limitFamily, the_spin_correlation_is_computed_from_the_transition_law] using
    alignment_approach_stays_strict_and_reaches_the_boundary.2.pow (2 ^ steps)

theorem arbitrarily_late_decimations_can_retain_large_correlations (steps : Nat) :
    ∃ index, 0 < alignmentApproach index ∧ alignmentApproach index < 1 ∧
      (1 / 2 : Real) < correlation (alignmentApproach index) (2 ^ steps) := by
  obtain ⟨index, large⟩ := ((each_fixed_decimation_retains_the_aligned_boundary steps).eventually_const_lt
    (by norm_num : (1 / 2 : Real) < 1)).exists
  exact ⟨index, (alignment_approach_stays_strict_and_reaches_the_boundary.1 index).1,
    (alignment_approach_stays_strict_and_reaches_the_boundary.1 index).2, large⟩

theorem no_uniform_cutoff_exists_over_all_strict_bonds :
    ¬∀ epsilon > 0, ∃ cutoff : Nat, ∀ steps, cutoff ≤ steps →
      ∀ bond : Real, |bond| < 1 → |correlation bond (2 ^ steps)| < epsilon := by
  intro uniform
  obtain ⟨cutoff, small⟩ := uniform (1 / 2) (by norm_num)
  obtain ⟨index, positive, strict, large⟩ :=
    arbitrarily_late_decimations_can_retain_large_correlations cutoff
  have bound := small cutoff le_rfl (alignmentApproach index)
    (by rwa [abs_of_pos positive])
  exact (not_lt_of_ge (le_abs_self _)) (lt_trans bound large)

theorem decimation_and_alignment_have_distinct_calculated_limits :
    limitFamily.HasFirstThenSecondLimitAt 0 ∧
      limitFamily.swap.HasFirstThenSecondLimitAt 1 := by
  have approaches : limitFamily.NontrivialApproaches := by
    change (atTop : Filter Nat).NeBot ∧ (atTop : Filter Nat).NeBot
    exact ⟨inferInstance, inferInstance⟩
  constructor
  · refine ⟨fun _ => 0, approaches, ?_, tendsto_const_nhds⟩
    apply Eventually.of_forall
    intro index
    exact fixed_strict_bond_correlations_decay_under_decimation (alignmentApproach index)
      (by rw [abs_of_pos (alignment_approach_stays_strict_and_reaches_the_boundary.1 index).1]
          exact (alignment_approach_stays_strict_and_reaches_the_boundary.1 index).2)
  · exact ⟨fun _ => 1, ⟨approaches.2, approaches.1⟩,
      Eventually.of_forall each_fixed_decimation_retains_the_aligned_boundary, tendsto_const_nhds⟩

theorem the_library_excludes_interchanging_decimation_and_alignment :
    limitFamily.NoncommutingLimitsAt ∧ ¬limitFamily.CommutingLimitsAt := by
  have noncommuting : limitFamily.NoncommutingLimitsAt :=
    ⟨0, 1, decimation_and_alignment_have_distinct_calculated_limits.1,
      decimation_and_alignment_have_distinct_calculated_limits.2, by norm_num⟩
  exact ⟨noncommuting, limitFamily.actual_noncommutation_excludes_commutation noncommuting⟩

end LimitingRegime

end MarkovDecimation

end PhysicsLogicConsumer.CoarseGraining
