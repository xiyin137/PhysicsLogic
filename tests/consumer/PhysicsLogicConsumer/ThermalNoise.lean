import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import PhysicsLogic.Paradigm.ResponseCausality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
An independently constructed three-level Gibbs system tests the public thermal
transition API. Two adjacent transitions have the same energy gap but different
complex matrix elements. The counting measures, normalization, and spectra are
constructed here. No paper module or production witness is imported.

This is a finite spectral test of Callen-Welton (1951), sections II-IV, and
Kubo (1957), sections 3-4. The static observable has a nonzero mean, so its
isothermal mean subtraction is independently tested. This supplies no
continuum golden rule, Fourier density, reservoir approximation, or observation
theorem.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.ThermalNoise

open MeasureTheory
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open TransitionSlice

noncomputable section

abbrev ensemble : CanonicalEnsemble where
  State := Fin 3
  stateMeasurable := ⊤
  stateMeasure := Measure.count
  energy := fun state => (state.val : Real) * Real.log 2
  inverseTemperature := 1

def coordinate (initial final : Fin 3) : Complex :=
  match initial.val, final.val with
  | 0, 1 => 1 + Complex.I
  | 1, 0 => 1 - Complex.I
  | 1, 2 => 2
  | 2, 1 => 2
  | _, _ => 0

abbrev spectrum : TransitionSlice where
  ensemble := ensemble
  Transition := Fin 2
  transitionMeasurable := ⊤
  transitionMeasure := Measure.count
  initial := fun transition => if transition = 0 then 0 else 1
  final := fun transition => if transition = 0 then 1 else 2
  firstOperator := coordinate
  secondOperator := coordinate

theorem boltzmann_weights :
    ensemble.boltzmannWeight 0 = 1 ∧
      ensemble.boltzmannWeight 1 = 1 / 2 ∧
      ensemble.boltzmannWeight 2 = 1 / 4 := by
  have oneGap : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have twoGaps : Real.exp (-(2 * Real.log (2 : Real))) = 1 / 4 := by
    rw [show -(2 * Real.log (2 : Real)) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, oneGap]
    norm_num
  norm_num [CanonicalEnsemble.boltzmannWeight, oneGap, twoGaps]

theorem partition_and_probabilities :
    ensemble.partition = 7 / 4 ∧
      ensemble.density 0 = 4 / 7 ∧ ensemble.density 1 = 2 / 7 ∧ ensemble.density 2 = 1 / 7 := by
  have partitionValue : ensemble.partition = 7 / 4 := by
    change (∫ state : Fin 3, ensemble.boltzmannWeight state ∂Measure.count) = _
    rw [MeasureTheory.integral_count, Fin.sum_univ_three,
      boltzmann_weights.1, boltzmann_weights.2.1, boltzmann_weights.2.2]
    norm_num
  refine ⟨partitionValue, ?_, ?_, ?_⟩ <;>
    norm_num [CanonicalEnsemble.density, partitionValue,
      boltzmann_weights.1, boltzmann_weights.2.1, boltzmann_weights.2.2]

theorem canonical_ensemble_is_normalizable : ensemble.Normalizable := by
  refine ⟨?_, by rw [partition_and_probabilities.1]; norm_num⟩
  change Integrable (fun state : Fin 3 => ensemble.boltzmannWeight state) Measure.count
  exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem library_normalizes_the_actual_state_law : IsProbabilityMeasure ensemble.law :=
  ensemble.canonical_law_is_probability canonical_ensemble_is_normalizable

theorem both_transitions_have_the_selected_gap : spectrum.HasGap (Real.log 2) := by
  apply Filter.Eventually.of_forall
  intro transition
  fin_cases transition <;> norm_num [gapAt]
  ring

theorem transition_spectrum_is_thermal : spectrum.ThermalAt (Real.log 2) := by
  refine ⟨canonical_ensemble_is_normalizable, by norm_num,
    both_transitions_have_the_selected_gap, ?_⟩
  change Integrable (fun transition : Fin 2 => spectrum.forwardIntegrand transition) Measure.count
  exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem coordinate_is_hermitian : spectrum.IsSelfAdjointPair := by
  refine ⟨rfl, ?_⟩
  intro initial final
  fin_cases initial <;> fin_cases final <;> norm_num [coordinate, sub_eq_add_neg]

theorem spectra_are_computed_from_two_distinct_matrix_elements :
    spectrum.forwardSpectrum = (16 / 7 : Complex) ∧
      spectrum.backwardSpectrum = (8 / 7 : Complex) ∧
      spectrum.symmetrizedSpectrum = (12 / 7 : Complex) := by
  have forward : spectrum.forwardSpectrum = (16 / 7 : Complex) := by
    unfold forwardSpectrum
    rw [MeasureTheory.integral_count, Fin.sum_univ_two]
    norm_num [forwardIntegrand, matrixProduct, coordinate,
      partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
      Complex.ext_iff]
  have backward : spectrum.backwardSpectrum = (8 / 7 : Complex) := by
    unfold backwardSpectrum
    rw [MeasureTheory.integral_count, Fin.sum_univ_two]
    norm_num [backwardIntegrand, matrixProduct, coordinate,
      partition_and_probabilities.2.2.1, partition_and_probabilities.2.2.2,
      Complex.ext_iff]
  refine ⟨forward, backward, ?_⟩
  apply Complex.ext <;> norm_num [symmetrizedSpectrum, forward, backward]

theorem active_self_spectrum : spectrum.NonvacuousSelfAt (Real.log 2) := by
  refine ⟨transition_spectrum_is_thermal, Real.log_pos (by norm_num), coordinate_is_hermitian, ?_⟩
  have value := congrArg Complex.re (spectrum.self_spectrum_is_real coordinate_is_hermitian)
  rw [spectra_are_computed_from_two_distinct_matrix_elements.1] at value
  norm_num at value
  linarith

theorem independent_two_transition_noise_is_nonvacuous : spectrum.NonvacuousAt (Real.log 2) :=
  spectrum.positive_self_noise_is_nonvacuous _ active_self_spectrum

theorem library_derives_balanced_forward_reverse_spectra :
    spectrum.backwardSpectrum = (1 / 2 : Complex) * spectrum.forwardSpectrum := by
  have balance := spectrum.canonical_spectral_detailed_balance
    (Real.log 2) both_transitions_have_the_selected_gap
  have exponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  simpa only [show spectrum.ensemble.inverseTemperature = 1 from rfl,
    neg_one_mul, exponential, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using balance

theorem library_recovers_quantum_noise_from_relaxation :
    spectrum.symmetrizedSpectrum =
      (oscillatorEnergy 1 (Real.log 2) : Complex) * spectrum.relaxationSpectrum (Real.log 2) :=
  spectrum.canonical_symmetrized_fluctuation_dissipation
    (Real.log 2) transition_spectrum_is_thermal (ne_of_gt (Real.log_pos (by norm_num)))

theorem library_compares_noise_and_dissipation :
    (spectrum.forwardSpectrum + spectrum.backwardSpectrum).re /
      spectrum.commutatorSpectrum.re = 3 := by
  have ratio := spectrum.active_self_noise_has_thermal_sum_difference_ratio
    (Real.log 2) active_self_spectrum
  have exponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [exponential] at ratio
  exact ratio

/-! An independent finite spectral response readout uses the two actual
coordinate transitions above, complex impedance, and hbar=2. This tests the
force-noise prefactors, not a continuum golden-rule or reservoir model. -/
namespace ImpedanceReadout

def planck : Real := 2
def frequency : Real := Real.log 2 / 2
def resistance : Real := 7 / (8 * Real.pi * Real.log 2)
def impedance : Complex := (resistance : Complex) * (1 + Complex.I)
def forceNoise : Real :=
  Complex.normSq impedance * planck * frequency ^ 2 *
    (spectrum.forwardSpectrum + spectrum.backwardSpectrum).re
def noiseWithoutEnergyJacobian : Real :=
  Complex.normSq impedance * frequency ^ 2 *
    (spectrum.forwardSpectrum + spectrum.backwardSpectrum).re

theorem the_response_has_equal_positive_resistive_and_reactive_parts :
    0 < resistance ∧ impedance.re = resistance ∧ impedance.im = resistance ∧
      Complex.normSq impedance = 2 * resistance ^ 2 := by
  refine ⟨by unfold resistance; positivity, ?_, ?_, ?_⟩
  · simp [impedance]
  · simp [impedance]
  · rw [impedance, Complex.normSq_mul, Complex.normSq_ofReal]
    norm_num [Complex.normSq_apply]
    ring

theorem the_absorption_spectrum_has_the_same_real_impedance :
    impedance.re = Real.pi * frequency * Complex.normSq impedance * spectrum.commutatorSpectrum.re := by
  have difference : spectrum.commutatorSpectrum.re = 8 / 7 := by
    rw [commutatorSpectrum, spectra_are_computed_from_two_distinct_matrix_elements.1,
      spectra_are_computed_from_two_distinct_matrix_elements.2.1]
    norm_num
  rw [difference, the_response_has_equal_positive_resistive_and_reactive_parts.2.1,
    the_response_has_equal_positive_resistive_and_reactive_parts.2.2.2]
  unfold frequency resistance
  field_simp

theorem library_fdt_derives_the_independent_force_noise_normalization :
    forceNoise = (2 / Real.pi) * impedance.re * oscillatorEnergy 1 (planck * frequency) := by
  have spectral := congrArg Complex.re (spectrum.canonical_symmetrized_fluctuation_dissipation
    (Real.log 2) transition_spectrum_is_thermal (Real.log_pos (by norm_num)).ne')
  simp only [symmetrizedSpectrum, relaxationSpectrum, Complex.div_ofNat_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_ofReal_re] at spectral
  have full : (spectrum.forwardSpectrum + spectrum.backwardSpectrum).re =
      2 * oscillatorEnergy 1 (Real.log 2) * (spectrum.commutatorSpectrum.re / Real.log 2) := by
    linarith
  have gap : planck * frequency = Real.log 2 := by unfold planck frequency; ring
  rw [forceNoise, full, gap, the_absorption_spectrum_has_the_same_real_impedance]
  unfold planck frequency
  field_simp

theorem the_independent_observed_force_noise_is_positive :
    forceNoise = 21 / (8 * Real.pi ^ 2) ∧ 0 < forceNoise := by
  have full : (spectrum.forwardSpectrum + spectrum.backwardSpectrum).re = 24 / 7 := by
    rw [spectra_are_computed_from_two_distinct_matrix_elements.1,
      spectra_are_computed_from_two_distinct_matrix_elements.2.1]
    norm_num
  have value : forceNoise = 21 / (8 * Real.pi ^ 2) := by
    rw [forceNoise, full, the_response_has_equal_positive_resistive_and_reactive_parts.2.2.2]
    unfold resistance planck frequency
    field_simp
    ring
  exact ⟨value, by rw [value]; positivity⟩

theorem a_nonunit_planck_constant_prevents_omitting_the_energy_jacobian :
    0 < impedance.re ∧ 0 < forceNoise ∧ forceNoise ≠ noiseWithoutEnergyJacobian := by
  have doubled : forceNoise = 2 * noiseWithoutEnergyJacobian := by
    unfold forceNoise noiseWithoutEnergyJacobian planck
    ring
  refine ⟨?_, the_independent_observed_force_noise_is_positive.2, ?_⟩
  · rw [the_response_has_equal_positive_resistive_and_reactive_parts.2.1]
    exact the_response_has_equal_positive_resistive_and_reactive_parts.1
  · have positive := the_independent_observed_force_noise_is_positive.2
    linarith

end ImpedanceReadout

namespace FixedFrequencyFamily

def coupledCoordinate (initial final : Fin 3) : Complex :=
  match initial.val, final.val with
  | 0, 1 => 1 + Complex.I
  | 1, 0 => 1 - Complex.I
  | 0, 2 => 3
  | 2, 0 => 3
  | _, _ => 0

abbrev family : SpectralFamily (Fin 4) where
  ensemble := ensemble
  firstOperator := coupledCoordinate
  secondOperator := coupledCoordinate
  Transition := fun _ => Fin 1
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.count
  initial := fun frequency _ => match frequency.val with
    | 1 => 1
    | 3 => 2
    | _ => 0
  final := fun frequency _ => match frequency.val with
    | 0 => 1
    | 2 => 2
    | _ => 0

def frequencyGap (frequency : Fin 4) : Real :=
  match frequency.val with
  | 0 => Real.log 2
  | 1 => -Real.log 2
  | 2 => 2 * Real.log 2
  | _ => -(2 * Real.log 2)

theorem every_nonzero_matrix_element_has_a_spectral_line (initial final : Fin 3)
    (active : coupledCoordinate initial final ≠ 0) :
    ∃ frequency : Fin 4, family.initial frequency 0 = initial ∧
      family.final frequency 0 = final := by
  fin_cases initial <;> fin_cases final
  all_goals first
    | exact ⟨0, rfl, rfl⟩
    | exact ⟨1, rfl, rfl⟩
    | exact ⟨2, rfl, rfl⟩
    | exact ⟨3, rfl, rfl⟩
    | norm_num [coupledCoordinate] at active

theorem each_line_has_its_hamiltonian_gap (frequency : Fin 4) :
    (family.sliceAt frequency).HasGap (frequencyGap frequency) := by
  apply Filter.Eventually.of_forall
  intro transition
  change ((family.final frequency transition).val : Real) * Real.log 2 -
    ((family.initial frequency transition).val : Real) * Real.log 2 = frequencyGap frequency
  fin_cases frequency <;> norm_num [family, frequencyGap]

theorem every_gap_is_nonzero (frequency : Fin 4) : frequencyGap frequency ≠ 0 := by
  have positive := Real.log_pos (show (1 : Real) < 2 by norm_num)
  fin_cases frequency <;> simp only [frequencyGap] <;> linarith

theorem all_four_lines_are_thermal : family.ThermalOn (fun _ => True) frequencyGap := by
  intro frequency _
  refine ⟨canonical_ensemble_is_normalizable, by norm_num [SpectralFamily.sliceAt],
    each_line_has_its_hamiltonian_gap frequency, ?_⟩
  change Integrable (fun transition : Fin 1 =>
    (family.sliceAt frequency).forwardIntegrand transition) Measure.count
  exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem four_ordered_line_weights_are_computed :
    (family.sliceAt 0).forwardSpectrum = (8 / 7 : Complex) ∧
      (family.sliceAt 1).forwardSpectrum = (4 / 7 : Complex) ∧
      (family.sliceAt 2).forwardSpectrum = (36 / 7 : Complex) ∧
      (family.sliceAt 3).forwardSpectrum = (9 / 7 : Complex) := by
  have evaluated (frequency : Fin 4) :
      (family.sliceAt frequency).forwardSpectrum =
        (ensemble.density (family.initial frequency 0) : Complex) *
          (coupledCoordinate (family.initial frequency 0) (family.final frequency 0) *
            coupledCoordinate (family.final frequency 0) (family.initial frequency 0)) := by
    change (∫ transition : Fin 1, (family.sliceAt frequency).forwardIntegrand transition
      ∂Measure.count) = _
    rw [MeasureTheory.integral_count, Fin.sum_univ_one]
    rfl
  simp only [evaluated]
  change (ensemble.density (0 : Fin 3) : Complex) * ((1 + Complex.I) * (1 - Complex.I)) = 8 / 7 ∧
    (ensemble.density (1 : Fin 3) : Complex) * ((1 - Complex.I) * (1 + Complex.I)) = 4 / 7 ∧
    (ensemble.density (0 : Fin 3) : Complex) * (3 * 3) = 36 / 7 ∧
    (ensemble.density (2 : Fin 3) : Complex) * (3 * 3) = 9 / 7
  norm_num [
    partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
    partition_and_probabilities.2.2.2, Complex.ext_iff]

theorem actual_four_frequency_family_is_nonvacuous :
    family.NonvacuousOn (fun _ => True) frequencyGap := by
  refine ⟨all_four_lines_are_thermal, 0, trivial, all_four_lines_are_thermal 0 trivial,
    every_gap_is_nonzero 0, ?_⟩
  rw [four_ordered_line_weights_are_computed.1]
  norm_num

theorem library_uses_one_normalized_state_for_all_four_lines :
    IsProbabilityMeasure family.ensemble.law := by
  rcases actual_four_frequency_family_is_nonvacuous.2 with ⟨frequency, _, active⟩
  exact family.common_system_has_one_canonical_law frequency (frequencyGap frequency) active

theorem library_derives_fdt_at_both_signs_and_two_gap_magnitudes :
    ∀ frequency : Fin 4,
      (family.sliceAt frequency).symmetrizedSpectrum =
        (oscillatorEnergy 1 (frequencyGap frequency) : Complex) *
          (family.sliceAt frequency).relaxationSpectrum (frequencyGap frequency) := by
  intro frequency
  exact family.fixed_system_fluctuation_dissipation (fun _ => True) frequencyGap
    all_four_lines_are_thermal frequency trivial (every_gap_is_nonzero frequency)

theorem library_nonzero_lines_retain_the_full_canonical_response (frequency : Fin 4) :
    (family.sliceAt frequency).canonicalResponseSpectrum =
      (family.sliceAt frequency).relaxationSpectrum (frequencyGap frequency) :=
  (family.sliceAt frequency).canonical_response_equals_relaxation_at_nonzero_gap
    (frequencyGap frequency) (each_line_has_its_hamiltonian_gap frequency) (every_gap_is_nonzero frequency)

theorem library_selects_all_four_lines_with_one_time_evolution
    (frequency : Fin 4) (time : Real) :
    (fun transition => Complex.exp (-Complex.I * ((frequencyGap frequency * time : Real) : Complex)) *
      (family.sliceAt frequency).orderedTwoTimeIntegrand 1 0 time transition)
      =ᵐ[(family.sliceAt frequency).transitionMeasure] (family.sliceAt frequency).forwardIntegrand := by
  exact (family.sliceAt frequency).negative_fourier_kernel_selects_the_energy_gap
    1 (frequencyGap frequency) time (by norm_num)
    (by simpa only [one_mul] using each_line_has_its_hamiltonian_gap frequency)

theorem library_preserves_nonzero_spectra_under_invariant_subtraction
    (frequency : Fin 4) :
    (family.sliceAt frequency).withoutInvariantParts.forwardSpectrum =
        (family.sliceAt frequency).forwardSpectrum ∧
      (family.sliceAt frequency).withoutInvariantParts.backwardSpectrum =
        (family.sliceAt frequency).backwardSpectrum :=
  (family.sliceAt frequency).nonzero_spectra_survive_invariant_subtraction
    (frequencyGap frequency) (each_line_has_its_hamiltonian_gap frequency)
    (every_gap_is_nonzero frequency)

abbrev bandResolution : BandResolution family where
  frequencyMeasurable := ⊤
  frequencyMeasure := Measure.count
  energyGap := frequencyGap

theorem each_ordered_line_is_its_actual_pair_kernel (frequency : Fin 4) :
    (family.sliceAt frequency).forwardSpectrum =
        family.canonicalForwardIntegrand (family.initial frequency 0, family.final frequency 0) ∧
      (family.sliceAt frequency).backwardSpectrum =
        family.canonicalBackwardIntegrand (family.initial frequency 0, family.final frequency 0) := by
  constructor
  · change (∫ transition : Fin 1, (family.sliceAt frequency).forwardIntegrand transition
      ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_one]
    rfl
  · change (∫ transition : Fin 1, (family.sliceAt frequency).backwardIntegrand transition
      ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_one]
    rfl

theorem every_measurable_band_reconstructs_both_pair_sums
    (band : Set Real) (measurableBand : MeasurableSet band) :
    bandResolution.forwardBand band = family.canonicalForwardBand band ∧
      bandResolution.backwardBand band = family.canonicalBackwardBand band := by
  classical
  constructor
  · change (∫ frequency in frequencyGap ⁻¹' band,
        (family.sliceAt frequency).forwardSpectrum ∂Measure.count) =
      ∫ states in family.pairEnergyGap ⁻¹' band, family.canonicalForwardIntegrand states
        ∂(Measure.count.prod Measure.count)
    rw [← integral_indicator ((measurable_of_finite frequencyGap) measurableBand),
      ← integral_indicator ((measurable_of_finite family.pairEnergyGap) measurableBand),
      integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Set.indicator_apply, Set.mem_preimage, each_ordered_line_is_its_actual_pair_kernel]
    norm_num [frequencyGap, family, SpectralFamily.pairEnergyGap,
      SpectralFamily.canonicalForwardIntegrand, coupledCoordinate,
      partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
      partition_and_probabilities.2.2.2, Complex.ext_iff]
    split_ifs <;> norm_num [Complex.ext_iff]
    change (8 / 7 : Real) + 7 = 57 / 7
    norm_num
  · change (∫ frequency in frequencyGap ⁻¹' band,
        (family.sliceAt frequency).backwardSpectrum ∂Measure.count) =
      ∫ states in family.pairEnergyGap ⁻¹' band, family.canonicalBackwardIntegrand states
        ∂(Measure.count.prod Measure.count)
    rw [← integral_indicator ((measurable_of_finite frequencyGap) measurableBand),
      ← integral_indicator ((measurable_of_finite family.pairEnergyGap) measurableBand),
      integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Set.indicator_apply, Set.mem_preimage, each_ordered_line_is_its_actual_pair_kernel]
    norm_num [frequencyGap, family, SpectralFamily.pairEnergyGap,
      SpectralFamily.canonicalBackwardIntegrand, coupledCoordinate,
      partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
      partition_and_probabilities.2.2.2, Complex.ext_iff]
    split_ifs <;> norm_num [Complex.ext_iff]

theorem four_line_resolution_has_exact_canonical_multiplicity :
    bandResolution.ReconstructsCanonicalOn Set.univ := by
  refine ⟨MeasurableSet.univ, by infer_instance, measurable_of_finite _, ?_⟩
  intro band measurableBand _
  refine ⟨⟨measurable_of_finite _, measurableBand, Integrable.of_finite,
    Integrable.of_finite⟩, ?_, ?_,
    (every_measurable_band_reconstructs_both_pair_sums band measurableBand).1,
    (every_measurable_band_reconstructs_both_pair_sums band measurableBand).2⟩
  · change Integrable _ ((Measure.count.prod Measure.count).restrict
      (family.pairEnergyGap ⁻¹' band))
    exact Integrable.of_finite
  · change Integrable _ ((Measure.count.prod Measure.count).restrict
      (family.pairEnergyGap ⁻¹' band))
    exact Integrable.of_finite

theorem library_identifies_the_two_countably_additive_spectral_measures :
    bandResolution.forwardSpectralMeasure Set.univ = family.canonicalForwardSpectralMeasure Set.univ ∧
      bandResolution.backwardSpectralMeasure Set.univ = family.canonicalBackwardSpectralMeasure Set.univ :=
  bandResolution.reconstruction_identifies_full_spectral_measures Set.univ
    four_line_resolution_has_exact_canonical_multiplicity

theorem library_derives_the_exact_thermal_relation_on_each_nonzero_band
    (band : Set Real) (measurableBand : MeasurableSet band)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (family.canonicalForwardBand band + family.canonicalBackwardBand band) / 2 =
      bandResolution.weightedRelaxationBand band :=
  bandResolution.canonical_band_noise_is_weighted_resolved_relaxation Set.univ band
    four_line_resolution_has_exact_canonical_multiplicity measurableBand (Set.subset_univ band)
    (fun frequency _ => all_four_lines_are_thermal frequency trivial) nonzero

theorem positive_band_integral_has_exactly_two_lines (weight : Fin 4 → Complex) :
    (∫ frequency in bandResolution.frequencyBand (Set.Ioi 0), weight frequency ∂Measure.count) =
      weight 0 + weight 2 := by
  classical
  change (∫ frequency in frequencyGap ⁻¹' Set.Ioi 0, weight frequency ∂Measure.count) = _
  rw [← integral_indicator ((measurable_of_finite frequencyGap) measurableSet_Ioi)]
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have doublePositive : 0 < 2 * Real.log (2 : Real) := mul_pos (by norm_num) positive
  simp only [integral_count, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Set.indicator_apply, Set.mem_preimage, Set.mem_Ioi]
  norm_num [frequencyGap, positive, doublePositive,
    not_lt.mpr (neg_nonpos.mpr positive.le), not_lt.mpr (neg_nonpos.mpr doublePositive.le)]

theorem the_two_positive_lines_have_the_opposite_population_weights :
    (family.sliceAt 0).backwardSpectrum = (4 / 7 : Complex) ∧
      (family.sliceAt 2).backwardSpectrum = (9 / 7 : Complex) := by
  rw [(each_ordered_line_is_its_actual_pair_kernel 0).2,
    (each_ordered_line_is_its_actual_pair_kernel 2).2]
  norm_num [SpectralFamily.canonicalBackwardIntegrand, family, coupledCoordinate,
    partition_and_probabilities.2.2.1, partition_and_probabilities.2.2.2, Complex.ext_iff]

theorem positive_band_weights_are_computed :
    bandResolution.forwardBand (Set.Ioi 0) = (44 / 7 : Complex) ∧
      bandResolution.backwardBand (Set.Ioi 0) = (13 / 7 : Complex) ∧
      bandResolution.symmetrizedBand (Set.Ioi 0) = (57 / 14 : Complex) := by
  have forward : bandResolution.forwardBand (Set.Ioi 0) = (44 / 7 : Complex) := by
    change (∫ frequency in bandResolution.frequencyBand (Set.Ioi 0),
      (family.sliceAt frequency).forwardSpectrum ∂Measure.count) = _
    rw [positive_band_integral_has_exactly_two_lines, four_ordered_line_weights_are_computed.1,
      four_ordered_line_weights_are_computed.2.2.1]
    norm_num
  have backward : bandResolution.backwardBand (Set.Ioi 0) = (13 / 7 : Complex) := by
    change (∫ frequency in bandResolution.frequencyBand (Set.Ioi 0),
      (family.sliceAt frequency).backwardSpectrum ∂Measure.count) = _
    rw [positive_band_integral_has_exactly_two_lines,
      the_two_positive_lines_have_the_opposite_population_weights.1,
      the_two_positive_lines_have_the_opposite_population_weights.2]
    norm_num
  refine ⟨forward, backward, ?_⟩
  rw [BandResolution.symmetrizedBand, forward, backward]
  norm_num

theorem library_positive_band_has_nonzero_canonical_weight :
    bandResolution.NonvacuousBandAt Set.univ (Set.Ioi 0) ∧
      family.canonicalForwardBand (Set.Ioi 0) ≠ 0 := by
  have active : bandResolution.NonvacuousBandAt Set.univ (Set.Ioi 0) :=
    ⟨four_line_resolution_has_exact_canonical_multiplicity, canonical_ensemble_is_normalizable,
      by change (0 : Real) < 1; norm_num, measurableSet_Ioi, Set.subset_univ _,
      by rw [positive_band_weights_are_computed.1]; norm_num⟩
  exact ⟨active, bandResolution.nonvacuous_band_has_nonzero_canonical_weight Set.univ (Set.Ioi 0) active⟩

theorem positive_band_relaxation_is_not_weighted_at_one_nominal_frequency :
    bandResolution.weightedRelaxationBand (Set.Ioi 0) = (57 / 14 : Complex) ∧
      (oscillatorEnergy 1 (Real.log 2) : Complex) * bandResolution.relaxationBand (Set.Ioi 0) =
        (15 / 4 : Complex) ∧
      bandResolution.weightedRelaxationBand (Set.Ioi 0) ≠
        (oscillatorEnergy 1 (Real.log 2) : Complex) * bandResolution.relaxationBand (Set.Ioi 0) := by
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have gapNonzero : (Real.log (2 : Real) : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt positive)
  have weighted : bandResolution.weightedRelaxationBand (Set.Ioi 0) = (57 / 14 : Complex) := by
    have relation := bandResolution.band_fdt_keeps_the_energy_factor_inside_the_integral
      (Set.Ioi 0) (four_line_resolution_has_exact_canonical_multiplicity.2.2.2
        (Set.Ioi 0) measurableSet_Ioi (Set.subset_univ _)).1
      (fun frequency _ => all_four_lines_are_thermal frequency trivial)
      (fun _ inBand => ne_of_gt inBand)
    rw [← relation, positive_band_weights_are_computed.2.2]
  have factor : oscillatorEnergy 1 (Real.log 2) = 3 * Real.log 2 / 2 := by
    have exponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    norm_num [oscillatorEnergy, ne_of_gt positive, exponential]
    ring
  have nominal : (oscillatorEnergy 1 (Real.log 2) : Complex) *
      bandResolution.relaxationBand (Set.Ioi 0) = (15 / 4 : Complex) := by
    change (oscillatorEnergy 1 (Real.log 2) : Complex) *
      (∫ frequency in bandResolution.frequencyBand (Set.Ioi 0),
        (family.sliceAt frequency).relaxationSpectrum (frequencyGap frequency) ∂Measure.count) = _
    rw [positive_band_integral_has_exactly_two_lines, factor]
    simp only [relaxationSpectrum, commutatorSpectrum,
      four_ordered_line_weights_are_computed.1, four_ordered_line_weights_are_computed.2.2.1,
      the_two_positive_lines_have_the_opposite_population_weights.1,
      the_two_positive_lines_have_the_opposite_population_weights.2, frequencyGap,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
    ring
  refine ⟨weighted, nominal, ?_⟩
  rw [weighted, nominal]
  norm_num

end FixedFrequencyFamily

namespace StaticNumberObservable

def numberOperator (initial final : Fin 3) : Complex :=
  if initial = final then (initial.val : Complex) else 0

abbrev family : SpectralFamily Unit where
  ensemble := ensemble
  firstOperator := numberOperator
  secondOperator := numberOperator
  Transition := fun _ => Fin 3
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.count
  initial := fun _ => id
  final := fun _ => id

abbrev spectrum : TransitionSlice := family.sliceAt ()

theorem the_static_slice_is_thermal : spectrum.ThermalAt 0 := by
  refine ⟨canonical_ensemble_is_normalizable, by change (0 : Real) < 1; norm_num, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro state
    change ensemble.energy state - ensemble.energy state = 0
    exact sub_self _
  · change Integrable (fun state : Fin 3 => spectrum.forwardIntegrand state) Measure.count
    exact Integrable.of_finite

theorem number_mean_and_static_weights_are_computed :
    ensemble.operatorMean numberOperator = (4 / 7 : Complex) ∧
      spectrum.forwardSpectrum = (6 / 7 : Complex) ∧
      family.canonicalForwardBand Set.univ = (6 / 7 : Complex) := by
  refine ⟨?_, ?_, ?_⟩
  · change (∫ state : Fin 3, (ensemble.density state : Complex) * numberOperator state state
      ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_three]
    norm_num [numberOperator, partition_and_probabilities.2.1,
      partition_and_probabilities.2.2.1, partition_and_probabilities.2.2.2, Complex.ext_iff]
  · change (∫ state : Fin 3, (ensemble.density state : Complex) *
      (numberOperator state state * numberOperator state state) ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_three]
    norm_num [numberOperator, partition_and_probabilities.2.1,
      partition_and_probabilities.2.2.1, partition_and_probabilities.2.2.2, Complex.ext_iff]
  · change (∫ states in (Set.univ : Set (Fin 3 × Fin 3)),
      (ensemble.density states.1 : Complex) *
        (numberOperator states.1 states.2 * numberOperator states.2 states.1)
          ∂(Measure.count.prod Measure.count)) = _
    rw [Measure.restrict_univ, integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_three]
    norm_num [numberOperator, partition_and_probabilities.2.1,
      partition_and_probabilities.2.2.1, partition_and_probabilities.2.2.2,
      Complex.ext_iff, Fin.ext_iff]

theorem invariant_and_full_canonical_weights_are_computed :
    family.invariantCorrelationWeight = (6 / 7 : Complex) ∧
      family.canonicalResponseBand Set.univ = (6 / 7 : Complex) := by
  have projected : invariantPart ensemble numberOperator = numberOperator := by
    funext initial final
    by_cases same : initial = final
    · subst final
      simp [invariantPart]
    · simp [invariantPart, numberOperator, same]
  have invariant : family.invariantPairIntegrand = family.canonicalForwardIntegrand := by
    funext states
    change (ensemble.density states.1 : Complex) *
      (invariantPart ensemble numberOperator states.1 states.2 *
        invariantPart ensemble numberOperator states.2 states.1) = _
    rw [projected]
    rfl
  have canonical : family.canonicalResponsePairIntegrand = family.canonicalForwardIntegrand := by
    funext states
    rcases states with ⟨initial, final⟩
    by_cases same : initial = final
    · subst final
      simp [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.pairEnergyGap,
        canonical_thermal_kernel_at_zero]
    · simp [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.canonicalForwardIntegrand,
        numberOperator, same]
  constructor
  · unfold SpectralFamily.invariantCorrelationWeight
    rw [invariant]
    simpa only [SpectralFamily.canonicalForwardBand, Set.preimage_univ, Measure.restrict_univ]
      using number_mean_and_static_weights_are_computed.2.2
  · unfold SpectralFamily.canonicalResponseBand
    rw [canonical]
    exact number_mean_and_static_weights_are_computed.2.2

theorem library_zero_gap_canonical_response_is_nonvacuous :
    spectrum.NonvacuousCanonicalResponseAt 0 :=
  spectrum.actual_ordered_weight_gives_nonvacuous_canonical_response 0 the_static_slice_is_thermal
    (by rw [number_mean_and_static_weights_are_computed.2.1]; norm_num)

theorem library_zero_gap_response_retains_full_static_weight :
    spectrum.canonicalResponseSpectrum = (6 / 7 : Complex) ∧ spectrum.commutatorSpectrum = 0 := by
  have response := spectrum.canonical_response_at_zero_retains_invariant_weight
    the_static_slice_is_thermal.2.2.1
  refine ⟨?_, response.2.2⟩
  rw [response.1, number_mean_and_static_weights_are_computed.2.1]
  change (1 : Complex) * (6 / 7) = 6 / 7
  norm_num

theorem library_zero_gap_symmetrized_identity_uses_the_full_response :
    spectrum.symmetrizedSpectrum =
      (oscillatorEnergy 1 0 : Complex) * spectrum.canonicalResponseSpectrum :=
  spectrum.symmetrized_spectrum_is_weighted_full_canonical_response 0 the_static_slice_is_thermal

def isolatedValue : Complex := family.canonicalResponseBand ({0}ᶜ)

def isothermalValue : Complex :=
  family.canonicalResponseBand Set.univ - (ensemble.inverseTemperature : Complex) *
    (ensemble.operatorMean numberOperator * ensemble.operatorMean numberOperator)

theorem library_isolation_removes_the_invariant_response : isolatedValue = 0 := by
  letI : IsFiniteMeasure family.canonicalPairMeasure := by
    change IsFiniteMeasure ((Measure.count.prod Measure.count) : Measure (Fin 3 × Fin 3))
    infer_instance
  have zeroBand := family.canonical_response_zero_band_is_beta_invariant_weight (measurable_of_finite _)
  have split := family.canonical_response_splits_zero_and_nonzero_gaps
    (measurable_of_finite _) Integrable.of_finite
  rw [zeroBand, invariant_and_full_canonical_weights_are_computed.1,
    invariant_and_full_canonical_weights_are_computed.2] at split
  change (1 : Complex) * (6 / 7) + isolatedValue = 6 / 7 at split
  have cancelled : (6 / 7 : Complex) + isolatedValue = (6 / 7 : Complex) + 0 := by
    simpa only [one_mul, add_zero] using split
  exact add_left_cancel cancelled

theorem actual_mean_subtraction_gives_a_different_isothermal_response :
    isothermalValue = (26 / 49 : Complex) ∧ isolatedValue ≠ isothermalValue ∧
      family.canonicalResponseBand Set.univ ≠ isothermalValue := by
  have value : isothermalValue = (26 / 49 : Complex) := by
    rw [isothermalValue, invariant_and_full_canonical_weights_are_computed.2,
      number_mean_and_static_weights_are_computed.1]
    change (6 / 7 : Complex) - 1 * ((4 / 7) * (4 / 7)) = 26 / 49
    norm_num
  refine ⟨value, ?_, ?_⟩
  · rw [library_isolation_removes_the_invariant_response, value]
    norm_num
  · rw [invariant_and_full_canonical_weights_are_computed.2, value]
    norm_num

theorem library_rejects_an_ordinary_density_for_the_static_atom :
    family.canonicalForwardSpectralMeasure Set.univ {0} = (6 / 7 : Complex) ∧
      ¬family.HasOrdinaryEnergyGapDensityOn Set.univ := by
  letI : IsFiniteMeasure family.canonicalPairMeasure := by
    change IsFiniteMeasure ((Measure.count.prod Measure.count) : Measure (Fin 3 × Fin 3))
    infer_instance
  have measurableEnergy : Measurable family.ensemble.energy := measurable_of_finite _
  have bands := family.canonical_spectral_measures_apply Set.univ {0} measurableEnergy
    (measurableSet_singleton 0) Integrable.of_finite Integrable.of_finite
  have atom : family.canonicalForwardSpectralMeasure Set.univ {0} = (6 / 7 : Complex) := by
    rw [bands.1, Set.inter_univ, ← family.invariant_correlation_is_zero_gap_band measurableEnergy,
      invariant_and_full_canonical_weights_are_computed.1]
  refine ⟨atom, ?_⟩
  intro ordinary
  have zero := family.ordinary_energy_gap_density_has_no_atoms Set.univ ordinary 0
  rw [atom] at zero
  norm_num at zero

end StaticNumberObservable

namespace RetardedFilter

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter PhysicsLogic.Paradigm.ResponseCausality
open scoped Topology

/-- An independently constructed effective relaxation model. This tests the
section-2 causal-response distinction, not an isolated Hamiltonian, a Gibbs
preparation, or a theorem identifying a continuously observed trajectory. -/
def kernel (lag : Real) : Real := (3 / 2) * Real.exp (-lag / 2)

def mean (force : Real -> Real) (time : Real) : Real :=
  ∫ source in Iic time, kernel (time - source) * force source

def drive : Real -> Real := Real.exp

theorem the_exponential_drive_has_the_actual_retarded_integrand (time source : Real) :
    kernel (time - source) * drive source =
      ((3 / 2 : Real) * Real.exp (-time / 2)) * Real.exp ((3 / 2 : Real) * source) := by
  simp only [kernel, drive]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem the_exponential_response_has_an_actual_finite_past_integral (time : Real) :
    IntegrableOn (fun source => kernel (time - source) * drive source) (Iic time) := by
  have finite := (integrableOn_exp_mul_Iic (a := (3 / 2 : Real)) (by norm_num) time).const_mul
    ((3 / 2 : Real) * Real.exp (-time / 2))
  simpa only [the_exponential_drive_has_the_actual_retarded_integrand] using finite

theorem the_actual_exponential_response_is_computed (time : Real) : mean drive time = Real.exp time := by
  simp only [mean, the_exponential_drive_has_the_actual_retarded_integrand]
  rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : Real) < 3 / 2) time]
  have cancellation : (3 / 2 : Real) * Real.exp (-time / 2) *
      (Real.exp ((3 / 2 : Real) * time) / (3 / 2)) =
      Real.exp (-time / 2) * Real.exp ((3 / 2 : Real) * time) := by ring
  rw [cancellation, ← Real.exp_add]
  congr 1
  ring

theorem the_computed_mean_solves_the_actual_relaxation_equation (time : Real) :
    HasDerivAt (mean drive) ((3 * drive time - mean drive time) / 2) time := by
  have equality : mean drive = Real.exp := funext the_actual_exponential_response_is_computed
  rw [equality]
  convert Real.hasDerivAt_exp time using 1
  dsimp [drive]
  ring

theorem the_kernel_and_prepared_drive_are_strictly_positive (lag time : Real) :
    0 < kernel lag ∧ 0 < drive time ∧ 0 < mean drive time := by
  rw [the_actual_exponential_response_is_computed]
  exact ⟨mul_pos (by norm_num) (Real.exp_pos _), Real.exp_pos _, Real.exp_pos _⟩

def context (force : Real -> Real) : ResponseCausalityContext Unit Unit Unit Unit Real Unit where
  notLaterThan := (· ≤ ·)
  stimulusPresentAt := fun _ _ _ time _ => force time ≠ 0
  responsePresentAt := fun _ _ time _ => mean force time ≠ 0
  responseKernelSupportsAt := fun _ source time _ => source ≤ time ∧ kernel (time - source) ≠ 0
  responseDependsOnAt := fun _ _ _ _ source time _ =>
    force source ≠ 0 ∧ mean force time ≠ 0 ∧ source ≤ time ∧ kernel (time - source) ≠ 0

theorem the_library_establishes_the_computed_nonvacuous_retarded_response :
    (context drive).RetardedResponseAt () () () () () := by
  apply (context drive).retarded_kernel_representation_with_witness_realizes_retarded_response () () () () ()
  · intro source time supported
    exact supported.1
  · intro source time
    rfl
  · have positive := the_kernel_and_prepared_drive_are_strictly_positive 1 (-1)
    refine ⟨-1, 0, positive.2.1.ne', ?_, by norm_num, ?_⟩
    · change mean drive 0 ≠ 0
      rw [the_actual_exponential_response_is_computed]
      exact (Real.exp_pos 0).ne'
    · simpa [context] using positive.1.ne'

theorem the_library_excludes_a_future_source_for_the_actual_response :
    ¬(context drive).FutureDependenceAt () () () () () :=
  (context drive).retarded_response_excludes_future_dependence () () () () ()
    the_library_establishes_the_computed_nonvacuous_retarded_response

def changedFutureDrive (time : Real) : Real := drive time + (Ioi 0).indicator (fun _ => 1) time

theorem the_two_drives_really_differ_on_a_future_interval (time : Real) (future : 0 < time) :
    changedFutureDrive time - drive time = 1 := by
  simp [changedFutureDrive, future]

theorem the_actual_means_agree_when_only_the_future_force_changes : mean changedFutureDrive 0 = mean drive 0 := by
  apply setIntegral_congr_fun measurableSet_Iic
  intro source inPast
  have absent : source ∉ Ioi (0 : Real) := by
    change ¬0 < source
    exact not_lt_of_ge inPast
  simp [changedFutureDrive, absent]

theorem the_initial_mean_is_a_nonzero_history_integral_not_a_future_prediction :
    mean changedFutureDrive 0 = 1 ∧ mean drive 0 = 1 ∧ changedFutureDrive 1 ≠ drive 1 := by
  rw [the_actual_means_agree_when_only_the_future_force_changes, the_actual_exponential_response_is_computed]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have difference := the_two_drives_really_differ_on_a_future_interval 1 (by norm_num)
  intro equality
  rw [equality, sub_self] at difference
  norm_num at difference


end RetardedFilter

namespace OperatorEvolution

set_option backward.isDefEq.respectTransparency false

def density : Matrix (Fin 3) (Fin 3) Complex :=
  Matrix.diagonal (fun state => (ensemble.density state : Complex))

def propagator (time : Real) : Matrix (Fin 3) (Fin 3) Complex :=
  Matrix.diagonal (fun state => Complex.exp (-Complex.I * ((ensemble.energy state * time / 3 : Real) : Complex)))

def evolved (operator : Matrix (Fin 3) (Fin 3) Complex) (time : Real) : Matrix (Fin 3) (Fin 3) Complex :=
  propagator (-time) * operator * propagator time

theorem the_actual_matrix_evolution_is_the_public_energy_formula
    (operator : Matrix (Fin 3) (Fin 3) Complex) (time : Real) :
    evolved operator time = ensemble.heisenbergMatrix 3 time operator := by
  ext initial final
  simp only [evolved, propagator, Matrix.mul_diagonal, Matrix.diagonal_mul,
    CanonicalEnsemble.heisenbergMatrix]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem the_library_recovers_the_unevolved_operator (operator : Matrix (Fin 3) (Fin 3) Complex) :
    evolved operator 0 = operator := by
  rw [the_actual_matrix_evolution_is_the_public_energy_formula]
  exact ensemble.heisenberg_matrix_at_zero 3 operator

theorem the_library_composes_the_same_actual_operator
    (operator : Matrix (Fin 3) (Fin 3) Complex) (left right : Real) :
    evolved operator (left + right) = evolved (evolved operator right) left := by
  simp only [the_actual_matrix_evolution_is_the_public_energy_formula]
  exact ensemble.heisenberg_matrix_time_composition 3 left right operator

theorem the_library_normalizes_the_actual_matrix_density : Matrix.trace density = 1 := by
  have normalized := ensemble.normalized_density_integrates_to_one canonical_ensemble_is_normalizable
  change (∫ state : Fin 3, ensemble.density state ∂Measure.count) = 1 at normalized
  rw [integral_count] at normalized
  simp only [density, Matrix.trace_diagonal, ← Complex.ofReal_sum, normalized, Complex.ofReal_one]

def observable : Matrix (Fin 3) (Fin 3) Complex := coordinate

def orderedTrace (time : Real) : Complex := Matrix.trace (density * observable * evolved observable time)

theorem the_actual_matrix_trace_retains_both_ordered_spectral_weights (time : Real) :
    orderedTrace time =
      Complex.exp (Complex.I * ((Real.log 2 * time / 3 : Real) : Complex)) * spectrum.forwardSpectrum +
      Complex.exp (-Complex.I * ((Real.log 2 * time / 3 : Real) : Complex)) * spectrum.backwardSpectrum := by
  rw [spectra_are_computed_from_two_distinct_matrix_elements.1,
    spectra_are_computed_from_two_distinct_matrix_elements.2.1]
  unfold orderedTrace
  rw [the_actual_matrix_evolution_is_the_public_energy_formula]
  change (∑ initial : Fin 3, ∑ final : Fin 3,
    (density * observable) initial final *
    ensemble.heisenbergMatrix 3 time observable final initial) = _
  simp only [density, Matrix.diagonal_mul, CanonicalEnsemble.heisenbergMatrix,
    Fin.sum_univ_three]
  norm_num [observable, coordinate, partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
    partition_and_probabilities.2.2.2]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem the_independent_readout_has_nonzero_equal_time_fluctuation :
    orderedTrace 0 = 24 / 7 := by
  rw [the_actual_matrix_trace_retains_both_ordered_spectral_weights,
    spectra_are_computed_from_two_distinct_matrix_elements.1,
    spectra_are_computed_from_two_distinct_matrix_elements.2.1]
  norm_num

end OperatorEvolution

namespace CanonicalTrace

open CanonicalOperatorCorrelation CanonicalOperatorCorrelation.Operators
set_option backward.isDefEq.respectTransparency false

abbrev Op := Matrix (Fin 3) (Fin 3) Complex

def operators : Operators Op ensemble where
  hbar := 3
  hamiltonian := Matrix.diagonal (fun state => (ensemble.energy state : Complex))
  exponential := fun parameter => Matrix.diagonal (fun state => Complex.exp (parameter * (ensemble.energy state : Complex)))
  coefficients := LinearMap.id
  trace := Matrix.traceLinearMap (Fin 3) Complex Complex

def observable : Op := coordinate
def family := Finite.family ensemble.energy 1 observable observable

theorem the_library_identifies_the_actual_hamiltonian_exponential :
    operators.ExponentialActionAt :=
  Finite.the_matrix_exponential_has_its_actual_energy_action ensemble.energy 1 3

theorem the_library_identifies_the_actual_partition_trace :
    operators.trace operators.gibbsWeight = (ensemble.partition : Complex) :=
  Finite.the_matrix_gibbs_trace_is_the_partition ensemble.energy 1 3

theorem the_library_certifies_the_same_operator_representation : operators.RepresentationAt :=
  Finite.actual_finite_matrices_realize_the_common_hamiltonian_representation ensemble.energy 1 3
    (by norm_num) (by norm_num)

theorem the_library_uses_the_actual_matrix_density_for_every_observable (test : Op) :
    operators.normalizedMean test = Matrix.trace (OperatorEvolution.density * test) :=
  Finite.the_normalized_operator_trace_uses_the_actual_gibbs_density ensemble.energy 1 3 test

theorem the_library_derives_the_actual_imaginary_time_trace (time : Real) :
    IntervalIntegrable (operators.thermalIntegrand observable observable time) volume 0 1 ∧
      operators.thermalIntegral observable observable time = timeCorrelation family 3 time :=
  Finite.the_finite_thermal_trace_has_the_actual_full_spectral_kernel ensemble.energy 1 3 time observable observable

theorem the_library_supplies_the_actual_imaginary_time_interchange (time : Real) :
    IntegralInterchangeAt family 3 time :=
  Finite.finite_matrices_supply_the_actual_imaginary_time_interchange ensemble.energy 1 3 time observable observable

theorem the_full_imaginary_time_trace_has_its_independently_computed_origin :
    operators.thermalIntegral observable observable 0 = (16 / (7 * Real.log 2) : Complex) := by
  have gapPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have positiveWeight : canonicalThermalKernel 1 (Real.log 2) = 1 / (2 * Real.log 2) := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ gapPositive.ne', neg_one_mul,
      Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  have negativeWeight : canonicalThermalKernel 1 (-Real.log 2) = 1 / Real.log 2 := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ (neg_ne_zero.mpr gapPositive.ne')]
    norm_num [Real.exp_log (by norm_num : (0 : Real) < 2)]
  rw [(the_library_derives_the_actual_imaginary_time_trace 0).2]
  unfold timeCorrelation family
  rw [Finite.finite_pair_integrals_are_the_actual_double_sums]
  simp only [Fin.sum_univ_three]
  dsimp only [timeIntegrand, phase, SpectralFamily.canonicalResponsePairIntegrand,
    SpectralFamily.canonicalForwardIntegrand, SpectralFamily.pairEnergyGap, family, Finite.family]
  have oneGap : (2 : Real) * Real.log 2 - Real.log 2 = Real.log 2 := by ring
  have minusGap : Real.log 2 - (2 : Real) * Real.log 2 = -Real.log 2 := by ring
  norm_num [observable, coordinate, positiveWeight, negativeWeight, canonical_thermal_kernel_at_zero,
    oneGap, minusGap, partition_and_probabilities.2.1, partition_and_probabilities.2.2.1,
    partition_and_probabilities.2.2.2]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem the_library_exhibits_nonvacuous_independent_operator_correlation :
    NonvacuousCanonicalCorrelationAt family operators observable observable 0 := by
  have hermitian : star observable = observable := by
    ext initial final
    exact (coordinate_is_hermitian.2 final initial).symm
  apply represented_operators_and_trace_domains_derive_a_nonvacuous_correlation family operators observable observable
    the_library_certifies_the_same_operator_representation hermitian hermitian rfl rfl 0
  · intro lambda
    exact Finite.actual_finite_matrix_products_have_the_required_trace_sum ensemble.energy 1 3 _ _
  · exact the_library_supplies_the_actual_imaginary_time_interchange 0
  · change timeCorrelation family 3 0 ≠ 0
    rw [← (the_library_derives_the_actual_imaginary_time_trace 0).2,
      the_full_imaginary_time_trace_has_its_independently_computed_origin]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'))

end CanonicalTrace

end
end PhysicsLogicConsumer.ThermalNoise

namespace PhysicsLogicConsumer.ThermalNoise.CanonicalPreparation

open PhysicsLogic.Framework
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Four actual levels, two with lower energy. The test deliberately uses
nonuniform populations and inverse temperature two. -/
def data : FiniteCanonicalData (Fin 4) where
  beta := 2
  energy := ![0, -Real.log 2 / 2, -Real.log 2 / 2, 0]

def coupling : Fin 4 → Real := ![-1, 0, 0, 1]
def residual : Fin 4 → Real := ![2, -1, -1, 2]

theorem the_actual_canonical_populations_are_nonuniform (state : Fin 4) :
    data.probability state = ![1 / 6, 1 / 3, 1 / 3, 1 / 6] state := by
  have twice (value : Real) : 2 * (value / 2) = value := by ring
  fin_cases state <;>
    norm_num [FiniteCanonicalData.probability, FiniteCanonicalData.partition,
      FiniteCanonicalData.boltzmannWeight, data, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, twice,
      Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem the_independent_preparation_has_centered_orthogonal_readouts :
    data.mean coupling = 0 ∧ data.mean residual = 0 ∧
      data.mean (fun state => coupling state * residual state) = 0 ∧
      data.covariance coupling coupling = 1 / 3 := by
  norm_num [FiniteCanonicalData.mean, FiniteCanonicalData.covariance,
    the_actual_canonical_populations_are_nonuniform, coupling, residual,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

theorem the_library_derives_distinct_linear_responses_for_the_same_ensemble :
    data.NonvacuousFieldResponseAt coupling residual 0 ∧
      HasDerivAt (fun field => (data.withField coupling field).mean residual) 0 0 ∧
      HasDerivAt (fun field => (data.withField coupling field).mean (fun state => coupling state + 7))
        (2 / 3) 0 := by
  have moments := the_independent_preparation_has_centered_orthogonal_readouts
  have residualResponse := data.centered_orthogonality_removes_only_the_linear_preparation_response
    coupling residual moments.2.1 moments.2.2.1
  have offsetResponse := data.zero_field_response_is_the_original_connected_correlation
    coupling (fun state => coupling state + 7)
  rw [data.adding_a_constant_to_the_measured_observable_preserves_response coupling coupling 7,
    moments.2.2.2] at offsetResponse
  refine ⟨data.normalized_canonical_preparation_realizes_the_field_response coupling residual 0
    (by norm_num [data]), residualResponse.2, ?_⟩
  convert offsetResponse using 1 <;> norm_num [data]

theorem the_same_positive_preparation_has_a_nonlinear_residual_response :
    (data.withField coupling (Real.log 2 / 2)).NonvacuousFiniteCanonicalWeightsAt ∧
      (data.withField coupling (Real.log 2 / 2)).mean residual = 2 / 13 := by
  have twice (value : Real) : 2 * (value / 2) = value := by ring
  refine ⟨data.every_field_has_actual_normalized_positive_populations coupling _, ?_⟩
  have inverse : Real.exp (-Real.log 2) = (1 / 2 : Real) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [FiniteCanonicalData.mean, FiniteCanonicalData.probability,
    FiniteCanonicalData.partition, FiniteCanonicalData.boltzmannWeight,
    FiniteCanonicalData.withField, data, coupling, residual,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
    twice, inverse, Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem zero_linear_response_is_not_exact_finite_field_cancellation :
    data.NonvacuousFieldResponseAt coupling residual 0 ∧
      HasDerivAt (fun field => (data.withField coupling field).mean residual) 0 0 ∧
      (data.withField coupling (Real.log 2 / 2)).NonvacuousFiniteCanonicalWeightsAt ∧
      (data.withField coupling (Real.log 2 / 2)).mean residual ≠ 0 := by
  have linear := the_library_derives_distinct_linear_responses_for_the_same_ensemble
  have nonlinear := the_same_positive_preparation_has_a_nonlinear_residual_response
  refine ⟨linear.1, linear.2.1, nonlinear.1, ?_⟩
  rw [nonlinear.2]
  norm_num

theorem the_independent_ensemble_has_actual_controlled_preparation_predictions
    (tolerance : Real) (positive : 0 < tolerance) :
    ∃ radius, data.ControlsLinearPreparation coupling residual radius tolerance ∧
      data.preparationApproximationContext.ControlledApproximation
        (data.linearPreparation coupling residual)
        (fun field => (data.withField coupling field).mean residual)
        radius (fun field => |field| < radius) (tolerance * radius) := by
  obtain ⟨radius, control⟩ := data.every_positive_tolerance_has_a_model_dependent_preparation_window
    coupling residual tolerance positive
  exact ⟨radius, control, data.a_preparation_window_controls_actual_predictions
    coupling residual radius tolerance (by norm_num [data]) control⟩

theorem tripling_the_coupling_transports_the_error_regime
    (radius tolerance : Real)
    (control : data.ControlsLinearPreparation coupling residual radius tolerance) :
    data.ControlsLinearPreparation (fun state => 3 * coupling state) residual
      (radius / 3) (tolerance * 3) := by
  simpa only [abs_of_pos (by norm_num : (0 : Real) < 3)] using
    data.a_coupling_rescaling_changes_both_the_window_and_error_per_field
      coupling residual radius tolerance 3 (by norm_num) control

theorem the_same_finite_bias_occurs_at_one_third_the_field
    : (data.withField (fun state => 3 * coupling state) (Real.log 2 / 6)).NonvacuousFiniteCanonicalWeightsAt ∧
      (data.withField (fun state => 3 * coupling state) (Real.log 2 / 6)).mean residual = 2 / 13 := by
  refine ⟨data.every_field_has_actual_normalized_positive_populations _ _, ?_⟩
  rw [FiniteCanonicalData.rescaling_the_coupling_rescales_the_actual_field]
  have sameField : 3 * (Real.log 2 / 6) = Real.log 2 / 2 := by ring
  rw [sameField]
  exact the_same_positive_preparation_has_a_nonlinear_residual_response.2

#check (tripling_the_coupling_transports_the_error_regime :
  ∀ radius tolerance : Real,
    data.ControlsLinearPreparation coupling residual radius tolerance →
      data.ControlsLinearPreparation (fun state => 3 * coupling state) residual
        (radius / 3) (tolerance * 3))

#check (the_same_finite_bias_occurs_at_one_third_the_field :
  (data.withField (fun state => 3 * coupling state) (Real.log 2 / 6)).NonvacuousFiniteCanonicalWeightsAt ∧
    (data.withField (fun state => 3 * coupling state) (Real.log 2 / 6)).mean residual = 2 / 13)

#check (the_library_derives_distinct_linear_responses_for_the_same_ensemble :
  data.NonvacuousFieldResponseAt coupling residual 0 ∧
    HasDerivAt (fun field => (data.withField coupling field).mean residual) 0 0 ∧
    HasDerivAt (fun field => (data.withField coupling field).mean (fun state => coupling state + 7))
      (2 / 3) 0)
#check (zero_linear_response_is_not_exact_finite_field_cancellation :
  data.NonvacuousFieldResponseAt coupling residual 0 ∧
    HasDerivAt (fun field => (data.withField coupling field).mean residual) 0 0 ∧
    (data.withField coupling (Real.log 2 / 2)).NonvacuousFiniteCanonicalWeightsAt ∧
    (data.withField coupling (Real.log 2 / 2)).mean residual ≠ 0)

end
end PhysicsLogicConsumer.ThermalNoise.CanonicalPreparation
