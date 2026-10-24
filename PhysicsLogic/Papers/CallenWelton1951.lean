import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Callen and Welton 1951

This module parses *Irreversibility and Generalized Noise*. It keeps the
quantum perturbation calculation, the equilibrium fluctuation calculation,
their generalized noise-dissipation relation, and the Brownian, vacuum
radiation, and acoustic applications as separate paper-local routes.

The canonical transition weights, actual periodic cycle power, commutator
velocity matrix, response/noise comparison, finite spectral integrals, and
quantitative classical error are checked. Dense-spectrum/golden-rule power
correspondence, physical spectral reconstruction, measured readouts, and
application calculations remain explicit inputs. The quantum route has no
unconditional classical-regime restriction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallenWelton1951

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime
open MeasureTheory Set Filter

noncomputable section

universe
  uRegime uSystem uForce uResponse uFrequency uTemperature uHamiltonian
  uPerturbation uEnergyLevel uPowerValue uImpedance uDissipationValue
  uNoiseValue uFrictionValue uFieldValue uPressureValue uEnergyDensityValue
  uThermodynamicValue uExtensiveVariable

/-- Callen-Welton's common quantum spectral-sum derivation. -/
inductive CallenWeltonNoiseDissipationDerivation where
  | transitionAndEquilibriumSpectralSums
deriving DecidableEq, Repr

inductive CallenWeltonNoiseTheory where
  | generalizedQuantumNoiseTheory

inductive CallenWeltonNoiseWorld where
  | selectedEquilibriumGeneralizedSystem

namespace QuantumResponse

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped Topology

def oscillatorEnergy (thermalScale gap : Real) : Real :=
  gap / 2 + gap / (Real.exp (gap / thermalScale) - 1)

theorem the_thermal_occupation_is_positive_and_bounded_by_equipartition
    (thermalScale gap : Real) (thermal : 0 < thermalScale) (positive : 0 < gap) :
    0 < gap / (Real.exp (gap / thermalScale) - 1) ∧
      gap / (Real.exp (gap / thermalScale) - 1) ≤ thermalScale := by
  have exponent : 0 < gap / thermalScale := div_pos positive thermal
  have denominator : 0 < Real.exp (gap / thermalScale) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr exponent)
  refine ⟨div_pos positive denominator, (div_le_iff₀ denominator).mpr ?_⟩
  have exponential := Real.add_one_le_exp (gap / thermalScale)
  have scaled := mul_le_mul_of_nonneg_left exponential thermal.le
  rw [mul_add, mul_div_cancel₀ _ thermal.ne', mul_one] at scaled
  nlinarith

theorem the_exact_quantum_energy_has_a_controlled_classical_error
    (thermalScale gap : Real) (thermal : 0 < thermalScale) (positive : 0 < gap) :
    |oscillatorEnergy thermalScale gap - thermalScale| ≤ gap / 2 := by
  have upper := (the_thermal_occupation_is_positive_and_bounded_by_equipartition
    thermalScale gap thermal positive).2
  have exponential := Real.add_one_le_exp (-(gap / thermalScale))
  rw [Real.exp_neg] at exponential
  have scaled := mul_le_mul_of_nonneg_left exponential thermal.le
  have positiveExp := Real.exp_pos (gap / thermalScale)
  have reciprocal : thermalScale * (Real.exp (gap / thermalScale))⁻¹ =
      thermalScale / Real.exp (gap / thermalScale) := by ring
  have left : thermalScale * (-(gap / thermalScale) + 1) = thermalScale - gap := by
    field_simp
    ring
  rw [reciprocal, left] at scaled
  have lowerProduct := (le_div_iff₀ positiveExp).mp scaled
  have denominator : 0 < Real.exp (gap / thermalScale) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos positive thermal))
  have lower : thermalScale - gap ≤ gap / (Real.exp (gap / thermalScale) - 1) := by
    apply (le_div_iff₀ denominator).mpr
    nlinarith
  rw [abs_le]
  dsimp [oscillatorEnergy]
  constructor <;> linarith

theorem a_small_quantum_to_thermal_ratio_gives_a_relative_error_bound
    (thermalScale gap tolerance : Real) (thermal : 0 < thermalScale)
    (positive : 0 < gap) (small : gap ≤ 2 * tolerance * thermalScale) :
    |oscillatorEnergy thermalScale gap - thermalScale| ≤ tolerance * thermalScale := by
  have bound := the_exact_quantum_energy_has_a_controlled_classical_error
    thermalScale gap thermal positive
  linarith

theorem the_energy_factor_is_the_existing_canonical_spectral_factor
    (thermalScale gap : Real) (thermal : 0 < thermalScale) (positive : 0 < gap) :
    oscillatorEnergy thermalScale gap =
      PhysicsLogic.Framework.ThermalTransitionSpectrum.oscillatorEnergy (1 / thermalScale) gap := by
  rw [PhysicsLogic.Framework.ThermalTransitionSpectrum.oscillator_energy_eq_zero_point_plus_planck
    (one_div_pos.mpr thermal) positive.ne']
  unfold oscillatorEnergy
  rw [one_div_mul_eq_div]

def realWave (amplitude : Complex) (phase : Real) : Real :=
  amplitude.re * Real.cos phase - amplitude.im * Real.sin phase

def cyclePower (force velocity : Complex) : Real :=
  (∫ phase in 0..(2 * Real.pi), realWave force phase * realWave velocity phase) / (2 * Real.pi)

theorem the_cycle_mean_is_the_actual_in_phase_power (force velocity : Complex) :
    cyclePower force velocity = (force.re * velocity.re + force.im * velocity.im) / 2 := by
  have expansion (phase : Real) : realWave force phase * realWave velocity phase =
      (force.re * velocity.re) * Real.cos phase ^ 2 -
        (force.re * velocity.im + force.im * velocity.re) * (Real.sin phase * Real.cos phase) +
          (force.im * velocity.im) * Real.sin phase ^ 2 := by
    unfold realWave
    ring
  have first : IntervalIntegrable (fun phase => (force.re * velocity.re) * Real.cos phase ^ 2)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have mixed : IntervalIntegrable (fun phase =>
      (force.re * velocity.im + force.im * velocity.re) * (Real.sin phase * Real.cos phase))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have last : IntervalIntegrable (fun phase => (force.im * velocity.im) * Real.sin phase ^ 2)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  unfold cyclePower
  simp_rw [expansion]
  rw [intervalIntegral.integral_add (first.sub mixed) last,
    intervalIntegral.integral_sub first mixed]
  simp_rw [intervalIntegral.integral_const_mul]
  simp only [integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq,
    Real.sin_zero, Real.sin_two_pi, mul_zero, sub_zero, zero_add]
  field_simp
  ring

theorem complex_impedance_separates_dissipation_from_reactance
    (impedance velocity : Complex) :
    cyclePower (impedance * velocity) velocity = impedance.re * Complex.normSq velocity / 2 := by
  rw [the_cycle_mean_is_the_actual_in_phase_power]
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem complex_force_response_gives_the_original_peak_amplitude_coefficient
    (impedance force : Complex) (nonzero : impedance ≠ 0) :
    cyclePower force (force / impedance) =
      Complex.normSq force * impedance.re / (2 * Complex.normSq impedance) := by
  have identifies : impedance * (force / impedance) = force := by
    field_simp
  have power := complex_impedance_separates_dissipation_from_reactance impedance (force / impedance)
  rw [identifies, Complex.normSq_div] at power
  rw [power]
  ring

structure PeriodicDrive where
  impedance : Complex
  peakAmplitude : Real
  frequency : Real

namespace PeriodicDrive

def PhysicalAt (drive : PeriodicDrive) : Prop := 0 < drive.frequency ∧ drive.impedance ≠ 0
def forceAmplitude (drive : PeriodicDrive) : Complex := ⟨0, -drive.peakAmplitude⟩
def velocityAmplitude (drive : PeriodicDrive) : Complex := drive.forceAmplitude / drive.impedance
def force (drive : PeriodicDrive) (time : Real) : Real :=
  realWave drive.forceAmplitude (drive.frequency * time)
def velocity (drive : PeriodicDrive) (time : Real) : Real :=
  realWave drive.velocityAmplitude (drive.frequency * time)
def period (drive : PeriodicDrive) : Real := 2 * Real.pi / drive.frequency
def meanPower (drive : PeriodicDrive) : Real :=
  (∫ time in 0..drive.period, drive.force time * drive.velocity time) / drive.period

theorem the_force_has_the_original_sinusoidal_time_dependence (drive : PeriodicDrive) (time : Real) :
    drive.force time = drive.peakAmplitude * Real.sin (drive.frequency * time) := by
  simp [force, forceAmplitude, realWave]

theorem positive_frequency_has_a_positive_period (drive : PeriodicDrive) (physical : drive.PhysicalAt) :
    0 < drive.period := div_pos (by positivity) physical.1

theorem the_time_average_equals_the_phase_cycle_average
    (drive : PeriodicDrive) (physical : drive.PhysicalAt) :
    drive.meanPower = cyclePower drive.forceAmplitude drive.velocityAmplitude := by
  have substitution := intervalIntegral.integral_comp_mul_left
    (fun phase => realWave drive.forceAmplitude phase * realWave drive.velocityAmplitude phase)
    physical.1.ne' (a := 0) (b := drive.period)
  have endpoint : drive.frequency * drive.period = 2 * Real.pi := by
    unfold period
    field_simp [physical.1.ne']
  simp only [mul_zero, endpoint, smul_eq_mul] at substitution
  unfold meanPower force velocity cyclePower
  rw [substitution]
  unfold period
  field_simp [physical.1.ne']

theorem the_actual_period_average_derives_equation_two_thirteen
    (drive : PeriodicDrive) (physical : drive.PhysicalAt) :
    drive.meanPower = drive.peakAmplitude ^ 2 * drive.impedance.re / (2 * Complex.normSq drive.impedance) := by
  rw [drive.the_time_average_equals_the_phase_cycle_average physical]
  rw [velocityAmplitude, complex_force_response_gives_the_original_peak_amplitude_coefficient
    drive.impedance drive.forceAmplitude physical.2]
  simp [forceAmplitude, Complex.normSq_apply]
  ring

end PeriodicDrive

open PhysicsLogic.Framework.ThermalTransitionSpectrum

/-- The dense-spectrum/golden-rule interpretation is an external physical
input. These are calculated rates and densities from the same canonical
transition slice, not asserted final force-noise or resistance values. -/
structure CanonicalExperiment where
  slice : TransitionSlice
  reducedPlanck : Real
  thermalScale : Real
  drive : PeriodicDrive

namespace CanonicalExperiment

def gap (experiment : CanonicalExperiment) : Real :=
  experiment.reducedPlanck * experiment.drive.frequency
def PhysicalAt (experiment : CanonicalExperiment) : Prop :=
  0 < experiment.reducedPlanck ∧ 0 < experiment.thermalScale ∧ experiment.drive.PhysicalAt ∧
    experiment.slice.ThermalAt experiment.gap ∧ experiment.slice.IsSelfAdjointPair ∧
      experiment.slice.ensemble.inverseTemperature = 1 / experiment.thermalScale
def absorptionRate (experiment : CanonicalExperiment) : Real :=
  Real.pi / (2 * experiment.reducedPlanck) * experiment.drive.peakAmplitude ^ 2 *
    experiment.slice.forwardSpectrum.re
def emissionRate (experiment : CanonicalExperiment) : Real :=
  Real.pi / (2 * experiment.reducedPlanck) * experiment.drive.peakAmplitude ^ 2 *
    experiment.slice.backwardSpectrum.re
def absorbedPower (experiment : CanonicalExperiment) : Real :=
  experiment.gap * (experiment.absorptionRate - experiment.emissionRate)
def PowerCorrespondenceAt (experiment : CanonicalExperiment) : Prop :=
  experiment.drive.meanPower = experiment.absorbedPower
def velocityNoiseDensity (experiment : CanonicalExperiment) : Real :=
  experiment.reducedPlanck * experiment.drive.frequency ^ 2 *
    (experiment.slice.forwardSpectrum + experiment.slice.backwardSpectrum).re
def forceNoiseDensity (experiment : CanonicalExperiment) : Real :=
  Complex.normSq experiment.drive.impedance * experiment.velocityNoiseDensity

theorem absorption_and_emission_rates_have_the_actual_canonical_ratio
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt) :
    experiment.emissionRate =
      Real.exp (-experiment.gap / experiment.thermalScale) * experiment.absorptionRate := by
  have sums := experiment.slice.self_spectrum_has_canonical_sum_and_difference
    experiment.gap physical.2.2.2.1.2.2.1 physical.2.2.2.2.1
  have exponent : -experiment.slice.ensemble.inverseTemperature * experiment.gap =
      -experiment.gap / experiment.thermalScale := by
    rw [physical.2.2.2.2.2]
    ring
  unfold emissionRate absorptionRate
  rw [sums.1, sums.2.1, exponent]
  ring

theorem rate_difference_and_energy_transfer_derive_quadratic_absorption
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt) :
    experiment.absorbedPower = Real.pi / 2 * experiment.drive.peakAmplitude ^ 2 *
      experiment.drive.frequency * experiment.slice.commutatorSpectrum.re := by
  unfold absorbedPower gap absorptionRate emissionRate TransitionSlice.commutatorSpectrum
  simp only [Complex.sub_re]
  field_simp [physical.1.ne']

theorem a_nonzero_drive_compares_quantum_absorption_with_actual_cycle_power
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt)
    (nonzero : experiment.drive.peakAmplitude ≠ 0)
    (correspondence : experiment.PowerCorrespondenceAt) :
    experiment.drive.impedance.re = Real.pi * experiment.drive.frequency *
      Complex.normSq experiment.drive.impedance * experiment.slice.commutatorSpectrum.re := by
  rw [PowerCorrespondenceAt,
    experiment.drive.the_actual_period_average_derives_equation_two_thirteen physical.2.2.1,
    experiment.rate_difference_and_energy_transfer_derive_quadratic_absorption physical] at correspondence
  have modulus := (Complex.normSq_pos.mpr physical.2.2.1.2).ne'
  field_simp [modulus] at correspondence
  nlinarith [pow_ne_zero 2 nonzero]

theorem the_original_matrix_prefactors_derive_quantum_force_noise
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt)
    (nonzero : experiment.drive.peakAmplitude ≠ 0)
    (correspondence : experiment.PowerCorrespondenceAt) :
    experiment.forceNoiseDensity = (2 / Real.pi) * experiment.drive.impedance.re *
      QuantumResponse.oscillatorEnergy experiment.thermalScale experiment.gap := by
  have resistance := experiment.a_nonzero_drive_compares_quantum_absorption_with_actual_cycle_power
    physical nonzero correspondence
  have sums := experiment.slice.self_spectrum_has_canonical_sum_and_difference
    experiment.gap physical.2.2.2.1.2.2.1 physical.2.2.2.2.1
  have positiveGap : 0 < experiment.gap := mul_pos physical.1 physical.2.2.1.1
  have denominator := thermal_denominator_nonzero physical.2.2.2.1.2.1 positiveGap.ne'
  rw [forceNoiseDensity, velocityNoiseDensity, resistance, sums.2.2.1, sums.2.2.2,
    the_energy_factor_is_the_existing_canonical_spectral_factor _ _ physical.2.1 positiveGap,
    ← physical.2.2.2.2.2, PhysicsLogic.Framework.ThermalTransitionSpectrum.oscillatorEnergy,
    if_neg positiveGap.ne']
  generalize Real.exp (-experiment.slice.ensemble.inverseTemperature * experiment.gap) = ratio at *
  unfold gap
  field_simp [denominator]

theorem canonical_absorption_is_passive_even_when_a_selected_matrix_element_vanishes
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt)
    (nonzero : experiment.drive.peakAmplitude ≠ 0)
    (correspondence : experiment.PowerCorrespondenceAt) : 0 ≤ experiment.drive.impedance.re := by
  rw [experiment.a_nonzero_drive_compares_quantum_absorption_with_actual_cycle_power
    physical nonzero correspondence]
  have sums := experiment.slice.self_spectrum_has_canonical_sum_and_difference
    experiment.gap physical.2.2.2.1.2.2.1 physical.2.2.2.2.1
  rw [sums.2.2.1]
  have ratio : Real.exp (-experiment.slice.ensemble.inverseTemperature * experiment.gap) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr physical.2.2.2.1.2.1)
      (mul_pos physical.1 physical.2.2.1.1)
  exact mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le physical.2.2.1.1.le)
    (Complex.normSq_nonneg _)) (mul_nonneg (sub_nonneg.mpr ratio.le)
      (experiment.slice.self_spectral_weight_nonnegative physical.2.2.2.1.1))

end CanonicalExperiment

namespace CanonicalExperiment

def velocityMatrix (experiment : CanonicalExperiment)
    (operator : experiment.slice.ensemble.State -> experiment.slice.ensemble.State -> Complex)
    (initial final : experiment.slice.ensemble.State) : Complex :=
  Complex.I / (experiment.reducedPlanck : Complex) *
    experiment.slice.ensemble.energyCommutator operator initial final

def velocitySlice (experiment : CanonicalExperiment) : TransitionSlice :=
  { experiment.slice with
    firstOperator := experiment.velocityMatrix experiment.slice.firstOperator
    secondOperator := experiment.velocityMatrix experiment.slice.secondOperator }

theorem the_heisenberg_coordinate_derivative_is_the_commutator_velocity
    (experiment : CanonicalExperiment)
    (operator : experiment.slice.ensemble.State -> experiment.slice.ensemble.State -> Complex)
    (initial final : experiment.slice.ensemble.State) :
    HasDerivAt
      (fun time => experiment.slice.ensemble.heisenbergMatrix experiment.reducedPlanck time operator initial final)
      (experiment.velocityMatrix operator initial final) 0 := by
  have derivative := (((((hasDerivAt_id (0 : Real)).const_mul
      (experiment.slice.ensemble.energy initial - experiment.slice.ensemble.energy final)).div_const
      experiment.reducedPlanck).ofReal_comp.const_mul Complex.I).cexp.mul_const (operator initial final))
  convert derivative using 1
  simp only [velocityMatrix, CanonicalEnsemble.energyCommutator, id_eq, mul_one, mul_zero, zero_div,
    Complex.ofReal_zero, Complex.exp_zero, one_mul, Complex.ofReal_div]
  ring

theorem energy_diagonal_coordinate_entries_have_zero_velocity
    (experiment : CanonicalExperiment)
    (operator : experiment.slice.ensemble.State -> experiment.slice.ensemble.State -> Complex)
    (state : experiment.slice.ensemble.State) : experiment.velocityMatrix operator state state = 0 := by
  simp [velocityMatrix, CanonicalEnsemble.energyCommutator]

theorem the_two_velocity_matrix_elements_supply_the_squared_gap
    (experiment : CanonicalExperiment) (transition : experiment.slice.Transition) :
    experiment.velocitySlice.matrixProduct transition =
      (((experiment.slice.gapAt transition / experiment.reducedPlanck) ^ 2 : Real) : Complex) *
        experiment.slice.matrixProduct transition := by
  dsimp [velocitySlice, velocityMatrix, TransitionSlice.matrixProduct,
    CanonicalEnsemble.energyCommutator, TransitionSlice.gapAt]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem the_velocity_transition_spectra_are_the_coordinate_spectra_times_frequency_squared
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt) :
    experiment.velocitySlice.forwardSpectrum = (experiment.drive.frequency ^ 2 : Real) * experiment.slice.forwardSpectrum ∧
      experiment.velocitySlice.backwardSpectrum = (experiment.drive.frequency ^ 2 : Real) * experiment.slice.backwardSpectrum := by
  have products : ∀ᵐ transition ∂experiment.slice.transitionMeasure,
      experiment.velocitySlice.matrixProduct transition =
        (experiment.drive.frequency ^ 2 : Real) * experiment.slice.matrixProduct transition := by
    filter_upwards [physical.2.2.2.1.2.2.1] with transition gapValue
    rw [experiment.the_two_velocity_matrix_elements_supply_the_squared_gap, gapValue]
    have ratio : experiment.gap / experiment.reducedPlanck = experiment.drive.frequency := by
      unfold gap
      field_simp [physical.1.ne']
    rw [ratio]
  constructor
  · unfold TransitionSlice.forwardSpectrum
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [products] with transition product
    change (experiment.slice.ensemble.density (experiment.slice.initial transition) : Complex) *
      experiment.velocitySlice.matrixProduct transition = _
    rw [product]
    dsimp [TransitionSlice.forwardIntegrand]
    ring
  · unfold TransitionSlice.backwardSpectrum
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [products] with transition product
    change (experiment.slice.ensemble.density (experiment.slice.final transition) : Complex) *
      experiment.velocitySlice.matrixProduct transition = _
    rw [product]
    dsimp [TransitionSlice.backwardIntegrand]
    ring

theorem velocity_squares_and_the_energy_gap_jacobian_give_the_original_noise_prefactor
    (experiment : CanonicalExperiment) (physical : experiment.PhysicalAt) :
    experiment.velocityNoiseDensity = experiment.reducedPlanck *
      (experiment.velocitySlice.forwardSpectrum + experiment.velocitySlice.backwardSpectrum).re := by
  rw [experiment.the_velocity_transition_spectra_are_the_coordinate_spectra_times_frequency_squared physical |>.1,
    experiment.the_velocity_transition_spectra_are_the_coordinate_spectra_times_frequency_squared physical |>.2]
  simp only [velocityNoiseDensity, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

end CanonicalExperiment

theorem a_positive_energy_gap_change_has_the_actual_planck_jacobian
    (hbar : Real) (positive : 0 < hbar) (spectrum : Real -> Real)
    (finite : IntegrableOn spectrum (Ioi 0) volume) :
    IntegrableOn (fun omega => spectrum (hbar * omega)) (Ioi 0) volume ∧
      (∫ gap in Ioi 0, spectrum gap) = hbar * ∫ omega in Ioi 0, spectrum (hbar * omega) := by
  have integrableChange := integrableOn_Ioi_comp_mul_left_iff spectrum 0 positive
  have change := integral_comp_mul_left_Ioi spectrum 0 positive
  rw [mul_zero] at integrableChange change
  refine ⟨integrableChange.mpr finite, ?_⟩
  rw [change, smul_eq_mul]
  field_simp

/-- A real measure replaces an arbitrary integral-valued function. A
source-continuum representation is separate from finite spectral controls. -/
structure SpectralReadout (Frequency : Type uFrequency) where
  frequencyMeasurable : MeasurableSpace Frequency
  frequencyMeasure : @Measure Frequency frequencyMeasurable
  reducedPlanck : Real
  thermalScale : Real
  frequency : Frequency -> Real
  resistance : Frequency -> Real
  forceNoise : Frequency -> Real

namespace SpectralReadout

variable {Frequency : Type uFrequency}

def energy (readout : SpectralReadout Frequency) (frequency : Frequency) : Real :=
  QuantumResponse.oscillatorEnergy readout.thermalScale (readout.reducedPlanck * readout.frequency frequency)
def quantumPrediction (readout : SpectralReadout Frequency) (frequency : Frequency) : Real :=
  (2 / Real.pi) * readout.resistance frequency * readout.energy frequency
def classicalPrediction (readout : SpectralReadout Frequency) (frequency : Frequency) : Real :=
  (2 / Real.pi) * readout.resistance frequency * readout.thermalScale
def totalNoise (readout : SpectralReadout Frequency) : Real :=
  ∫ frequency, readout.forceNoise frequency ∂readout.frequencyMeasure
def classicalTotal (readout : SpectralReadout Frequency) : Real :=
  ∫ frequency, readout.classicalPrediction frequency ∂readout.frequencyMeasure
def PhysicalAt (readout : SpectralReadout Frequency) : Prop :=
  0 < readout.reducedPlanck ∧ 0 < readout.thermalScale ∧
    ∀ᵐ frequency ∂readout.frequencyMeasure, 0 < readout.frequency frequency ∧ 0 ≤ readout.resistance frequency
def QuantumRelationAt (readout : SpectralReadout Frequency) : Prop :=
  readout.forceNoise =ᵐ[readout.frequencyMeasure] readout.quantumPrediction
def FiniteAt (readout : SpectralReadout Frequency) : Prop :=
  Integrable readout.forceNoise readout.frequencyMeasure ∧
    Integrable (fun frequency => readout.resistance frequency * readout.energy frequency) readout.frequencyMeasure ∧
      Integrable readout.resistance readout.frequencyMeasure
def ClassicalRegimeAt (readout : SpectralReadout Frequency) (tolerance : Real) : Prop :=
  0 ≤ tolerance ∧ ∀ᵐ frequency ∂readout.frequencyMeasure,
    readout.resistance frequency ≠ 0 ->
      readout.reducedPlanck * readout.frequency frequency ≤ 2 * tolerance * readout.thermalScale
def AngularFrequencyRepresentationAt (readout : SpectralReadout Frequency) : Prop :=
  letI := readout.frequencyMeasurable
  MeasurableEmbedding readout.frequency ∧
    Measure.map readout.frequency readout.frequencyMeasure = volume.restrict (Ioi (0 : Real))

theorem the_spectral_relation_gives_the_finite_original_noise_integral
    (readout : SpectralReadout Frequency) (finite : readout.FiniteAt)
    (relation : readout.QuantumRelationAt) :
    readout.FiniteAt ∧ readout.totalNoise = (2 / Real.pi) *
      ∫ frequency, readout.resistance frequency * readout.energy frequency ∂readout.frequencyMeasure := by
  refine ⟨finite, ?_⟩
  rw [totalNoise, integral_congr_ae relation, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by unfold quantumPrediction; ring)

theorem the_classical_reference_is_an_actual_resistance_integral
    (readout : SpectralReadout Frequency) : readout.classicalTotal =
      (2 / Real.pi) * readout.thermalScale * ∫ frequency, readout.resistance frequency ∂readout.frequencyMeasure := by
  rw [classicalTotal, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by unfold classicalPrediction; ring)

theorem the_classical_reference_is_integrable
    (readout : SpectralReadout Frequency) (finite : readout.FiniteAt) :
    Integrable readout.classicalPrediction readout.frequencyMeasure :=
  (finite.2.2.const_mul (2 / Real.pi)).mul_const readout.thermalScale

theorem the_quantum_to_classical_spectral_error_is_controlled_in_the_response_band
    (readout : SpectralReadout Frequency) (physical : readout.PhysicalAt)
    (tolerance : Real) (regime : readout.ClassicalRegimeAt tolerance) :
    ∀ᵐ frequency ∂readout.frequencyMeasure,
      |readout.quantumPrediction frequency - readout.classicalPrediction frequency| ≤
        tolerance * readout.classicalPrediction frequency := by
  filter_upwards [physical.2.2, regime.2] with frequency domain small
  by_cases zero : readout.resistance frequency = 0
  · simp [quantumPrediction, classicalPrediction, zero]
  · have energyBound := a_small_quantum_to_thermal_ratio_gives_a_relative_error_bound
      readout.thermalScale (readout.reducedPlanck * readout.frequency frequency) tolerance
      physical.2.1 (mul_pos physical.1 domain.1) (small zero)
    have factor : 0 ≤ (2 / Real.pi) * readout.resistance frequency :=
      mul_nonneg (by positivity) domain.2
    have bound := mul_le_mul_of_nonneg_left energyBound factor
    unfold quantumPrediction classicalPrediction energy
    rw [← mul_sub, abs_mul, abs_of_nonneg factor]
    nlinarith

theorem a_passband_classical_regime_controls_the_actual_integrated_noise_error
    (readout : SpectralReadout Frequency) (physical : readout.PhysicalAt)
    (finite : readout.FiniteAt) (relation : readout.QuantumRelationAt)
    (tolerance : Real) (regime : readout.ClassicalRegimeAt tolerance) :
    |readout.totalNoise - readout.classicalTotal| ≤ tolerance * readout.classicalTotal := by
  have classical := readout.the_classical_reference_is_integrable finite
  have difference := finite.1.sub classical
  have pointwise : ∀ᵐ frequency ∂readout.frequencyMeasure,
      |readout.forceNoise frequency - readout.classicalPrediction frequency| ≤
        tolerance * readout.classicalPrediction frequency := by
    filter_upwards [relation,
      readout.the_quantum_to_classical_spectral_error_is_controlled_in_the_response_band physical tolerance regime]
      with frequency represented bound
    rw [represented]
    exact bound
  change |(∫ frequency, readout.forceNoise frequency ∂readout.frequencyMeasure) -
    ∫ frequency, readout.classicalPrediction frequency ∂readout.frequencyMeasure| ≤ _
  rw [← integral_sub finite.1 classical]
  calc
    _ ≤ ∫ frequency, |readout.forceNoise frequency - readout.classicalPrediction frequency| ∂readout.frequencyMeasure := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun frequency => readout.forceNoise frequency - readout.classicalPrediction frequency))
    _ ≤ ∫ frequency, tolerance * readout.classicalPrediction frequency ∂readout.frequencyMeasure :=
      integral_mono_ae difference.abs (classical.const_mul tolerance) pointwise
    _ = tolerance * readout.classicalTotal := by rw [integral_const_mul]; rfl

end SpectralReadout

namespace SpectralReadout

theorem the_angular_reference_integrates_actual_positive_frequencies
    {Frequency : Type*} (readout : SpectralReadout Frequency)
    (representation : readout.AngularFrequencyRepresentationAt) (integrand : Real -> Real) :
    (∫ frequency, integrand (readout.frequency frequency) ∂readout.frequencyMeasure) =
      ∫ omega in Ioi 0, integrand omega := by
  letI := readout.frequencyMeasurable
  have mapIntegral := representation.1.integral_map (μ := readout.frequencyMeasure) integrand
  rw [representation.2] at mapIntegral
  exact mapIntegral.symm

end SpectralReadout

end QuantumResponse

structure CallenWeltonTypes where
  Regime : Type uRegime
  System : Type uSystem
  ExtensiveVariable : Type uExtensiveVariable
  Force : Type uForce
  Response : Type uResponse
  Frequency : Type uFrequency
  Temperature : Type uTemperature
  Hamiltonian : Type uHamiltonian
  Perturbation : Type uPerturbation
  EnergyLevel : Type uEnergyLevel
  FrictionValue : Type uFrictionValue
  FieldValue : Type uFieldValue
  PressureValue : Type uPressureValue
  EnergyDensityValue : Type uEnergyDensityValue
  ThermodynamicValue : Type uThermodynamicValue

namespace CallenWeltonTypes

abbrev PowerValue (_ : CallenWeltonTypes) := Real
abbrev Impedance (_ : CallenWeltonTypes) := Complex
abbrev DissipationValue (_ : CallenWeltonTypes) := Real
abbrev NoiseValue (_ : CallenWeltonTypes) := Real

end CallenWeltonTypes

/-- Equations (4.8)-(4.11) retain actual spectral integrals, distinct quantum
and classical readouts, and a quantitative passband comparison. -/
structure GeneralizedNyquistFormulaReadout (Frequency : Type uFrequency) where
  selectedFrequency : Frequency
  frequencyMeasurable : MeasurableSpace Frequency
  frequencyMeasure : @Measure Frequency frequencyMeasurable
  reducedPlanckConstantValue : Real
  boltzmannConstantValue : Real
  selectedTemperatureValue : Real
  selectedMeanSquareForceValue : Real
  selectedClassicalMeanSquareForceValue : Real
  frequencyValueAt : Frequency -> Real
  dissipationValueAt : Frequency -> Real
  oscillatorMeanEnergyValueAt : Frequency -> Real
  positiveFrequencyNoiseSpectrumValueAt : Frequency -> Real
  classicalRelativeTolerance : Real

namespace GeneralizedNyquistFormulaReadout

set_option backward.isDefEq.respectTransparency false

variable {Frequency : Type uFrequency}

def toSpectralReadout (readout : GeneralizedNyquistFormulaReadout Frequency) :
    QuantumResponse.SpectralReadout Frequency where
  frequencyMeasurable := readout.frequencyMeasurable
  frequencyMeasure := readout.frequencyMeasure
  reducedPlanck := readout.reducedPlanckConstantValue
  thermalScale := readout.boltzmannConstantValue * readout.selectedTemperatureValue
  frequency := readout.frequencyValueAt
  resistance := readout.dissipationValueAt
  forceNoise := readout.positiveFrequencyNoiseSpectrumValueAt

def positiveFrequencyIntegral (readout : GeneralizedNyquistFormulaReadout Frequency)
    (integrand : Frequency -> Real) : Real := ∫ frequency, integrand frequency ∂readout.frequencyMeasure

def highTemperatureOrLowFrequencyAt (readout : GeneralizedNyquistFormulaReadout Frequency)
    (frequency : Frequency) : Prop :=
  0 ≤ readout.classicalRelativeTolerance ∧
    readout.reducedPlanckConstantValue * readout.frequencyValueAt frequency ≤
      2 * readout.classicalRelativeTolerance * readout.boltzmannConstantValue * readout.selectedTemperatureValue

def highTemperatureApproximatesAt (readout : GeneralizedNyquistFormulaReadout Frequency)
    (quantum classical : Real) : Prop := |quantum - classical| ≤ readout.classicalRelativeTolerance * classical

def FormulaDomainAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧ 0 < readout.boltzmannConstantValue ∧
    0 < readout.selectedTemperatureValue ∧ 0 < readout.frequencyValueAt readout.selectedFrequency

def EquationFourNineOscillatorMeanEnergyAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  ∀ frequency, 0 < readout.frequencyValueAt frequency ->
    readout.oscillatorMeanEnergyValueAt frequency =
      readout.reducedPlanckConstantValue * readout.frequencyValueAt frequency / 2 +
        readout.reducedPlanckConstantValue * readout.frequencyValueAt frequency /
          (Real.exp (readout.reducedPlanckConstantValue * readout.frequencyValueAt frequency /
            (readout.boltzmannConstantValue * readout.selectedTemperatureValue)) - 1)

def EquationFourEightGeneralizedNyquistAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  readout.selectedMeanSquareForceValue = (2 / Real.pi) *
      readout.positiveFrequencyIntegral (fun frequency =>
        readout.dissipationValueAt frequency * readout.oscillatorMeanEnergyValueAt frequency) ∧
    ∀ frequency, 0 < readout.frequencyValueAt frequency ->
      readout.positiveFrequencyNoiseSpectrumValueAt frequency =
        (2 / Real.pi) * readout.dissipationValueAt frequency * readout.oscillatorMeanEnergyValueAt frequency

def EquationsFourTenAndFourElevenClassicalLimitAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  (∀ frequency, 0 < readout.frequencyValueAt frequency ->
    readout.highTemperatureOrLowFrequencyAt frequency ->
      readout.highTemperatureApproximatesAt (readout.oscillatorMeanEnergyValueAt frequency)
        (readout.boltzmannConstantValue * readout.selectedTemperatureValue)) ∧
  readout.selectedClassicalMeanSquareForceValue = (2 / Real.pi) * readout.boltzmannConstantValue *
    readout.selectedTemperatureValue * readout.positiveFrequencyIntegral readout.dissipationValueAt ∧
  (readout.toSpectralReadout.ClassicalRegimeAt readout.classicalRelativeTolerance ->
    |readout.selectedMeanSquareForceValue - readout.selectedClassicalMeanSquareForceValue| ≤
      readout.classicalRelativeTolerance * readout.selectedClassicalMeanSquareForceValue)

def SourceFormulaAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  readout.FormulaDomainAt ∧ readout.EquationFourNineOscillatorMeanEnergyAt ∧
    readout.EquationFourEightGeneralizedNyquistAt ∧
      readout.EquationsFourTenAndFourElevenClassicalLimitAt ∧ readout.toSpectralReadout.FiniteAt

/-- The measured mean square is the integral of the independently calculated
force spectrum. The classical number is a reference-model integral, not an
asserted equality with the quantum observation. -/
def ReadoutInputsAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  readout.FormulaDomainAt ∧ readout.toSpectralReadout.PhysicalAt ∧
    readout.toSpectralReadout.FiniteAt ∧ 0 ≤ readout.classicalRelativeTolerance ∧
      readout.EquationFourNineOscillatorMeanEnergyAt ∧
        readout.selectedMeanSquareForceValue = readout.toSpectralReadout.totalNoise ∧
          readout.selectedClassicalMeanSquareForceValue = readout.toSpectralReadout.classicalTotal

def CalculatedSpectrumAt (readout : GeneralizedNyquistFormulaReadout Frequency) : Prop :=
  ∀ frequency, 0 < readout.frequencyValueAt frequency ->
    readout.positiveFrequencyNoiseSpectrumValueAt frequency = readout.toSpectralReadout.quantumPrediction frequency

theorem the_calculated_pointwise_spectrum_also_represents_the_measured_spectral_integral
    (readout : GeneralizedNyquistFormulaReadout Frequency) (physical : readout.toSpectralReadout.PhysicalAt)
    (spectrum : readout.CalculatedSpectrumAt) : readout.toSpectralReadout.QuantumRelationAt := by
  filter_upwards [physical.2.2] with frequency domain
  exact spectrum frequency domain.1

theorem the_calculated_spectrum_and_actual_readout_derive_equations_four_eight_through_four_eleven
    (readout : GeneralizedNyquistFormulaReadout Frequency) (inputs : readout.ReadoutInputsAt)
    (spectrum : readout.CalculatedSpectrumAt) : readout.SourceFormulaAt := by
  rcases inputs with ⟨domain, physical, finite, tolerance, energy, meanSquare, classical⟩
  have represented := readout.the_calculated_pointwise_spectrum_also_represents_the_measured_spectral_integral
    physical spectrum
  have quantumTotal := readout.toSpectralReadout.the_spectral_relation_gives_the_finite_original_noise_integral
    finite represented
  have sameEnergy (frequency : Frequency) (positive : 0 < readout.frequencyValueAt frequency) :
      readout.oscillatorMeanEnergyValueAt frequency = readout.toSpectralReadout.energy frequency :=
    energy frequency positive
  refine ⟨domain, energy, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, finite⟩
  · rw [meanSquare, quantumTotal.2]
    apply congrArg ((2 / Real.pi) * ·)
    apply integral_congr_ae
    filter_upwards [physical.2.2] with frequency frequencyDomain
    rw [sameEnergy frequency frequencyDomain.1]
    rfl
  · intro frequency positive
    rw [spectrum frequency positive, sameEnergy frequency positive]
    rfl
  · intro frequency positive regime
    change |readout.oscillatorMeanEnergyValueAt frequency -
      readout.boltzmannConstantValue * readout.selectedTemperatureValue| ≤ _
    rw [energy frequency positive]
    apply QuantumResponse.a_small_quantum_to_thermal_ratio_gives_a_relative_error_bound
      _ _ _ (mul_pos domain.2.1 domain.2.2.1) (mul_pos domain.1 positive)
    simpa only [mul_assoc] using regime.2
  · rw [classical, readout.toSpectralReadout.the_classical_reference_is_an_actual_resistance_integral]
    dsimp [toSpectralReadout, positiveFrequencyIntegral]
    ring
  · intro regime
    rw [meanSquare, classical]
    exact readout.toSpectralReadout.a_passband_classical_regime_controls_the_actual_integrated_noise_error
      physical finite represented _ regime

theorem equation_four_nine_makes_selected_oscillator_energy_positive
    (readout : GeneralizedNyquistFormulaReadout Frequency)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationFourNineOscillatorMeanEnergyAt) :
    0 < readout.oscillatorMeanEnergyValueAt readout.selectedFrequency := by
  have hbarPositive := domain.1
  have boltzmannPositive := domain.2.1
  have temperaturePositive := domain.2.2.1
  have frequencyPositive := domain.2.2.2
  have exponentPositive :
      0 <
        readout.reducedPlanckConstantValue *
            readout.frequencyValueAt readout.selectedFrequency /
          (readout.boltzmannConstantValue *
            readout.selectedTemperatureValue) := by
    positivity
  have exponentialGreaterThanOne :
      1 <
        Real.exp
          (readout.reducedPlanckConstantValue *
              readout.frequencyValueAt readout.selectedFrequency /
            (readout.boltzmannConstantValue *
              readout.selectedTemperatureValue)) :=
    (Real.one_lt_exp_iff).2 exponentPositive
  rw [equation readout.selectedFrequency frequencyPositive]
  have denominatorPositive :
      0 <
        Real.exp
            (readout.reducedPlanckConstantValue *
                readout.frequencyValueAt readout.selectedFrequency /
              (readout.boltzmannConstantValue *
                readout.selectedTemperatureValue)) -
          1 := by
    linarith
  have zeroPointPositive :
      0 <
        readout.reducedPlanckConstantValue *
            readout.frequencyValueAt readout.selectedFrequency / 2 := by
    positivity
  have occupationPositive :
      0 <
        (readout.reducedPlanckConstantValue *
            readout.frequencyValueAt readout.selectedFrequency) /
          (Real.exp
              (readout.reducedPlanckConstantValue *
                  readout.frequencyValueAt readout.selectedFrequency /
                (readout.boltzmannConstantValue *
                  readout.selectedTemperatureValue)) -
            1) := by
    positivity
  linarith

/-- A finite spectral control with an actual Dirac measure; it does not
realize the dense-spectrum continuum representation of the source. -/
def physicalOriginalQuantumNyquistReadout : GeneralizedNyquistFormulaReadout Unit where
  selectedFrequency := ()
  frequencyMeasurable := ⊤
  frequencyMeasure := Measure.dirac ()
  reducedPlanckConstantValue := 1
  boltzmannConstantValue := 1
  selectedTemperatureValue := 1
  selectedMeanSquareForceValue := 3 * Real.log 2
  selectedClassicalMeanSquareForceValue := 2
  frequencyValueAt := fun _ => Real.log 2
  dissipationValueAt := fun _ => Real.pi
  oscillatorMeanEnergyValueAt := fun _ => 3 * Real.log 2 / 2
  positiveFrequencyNoiseSpectrumValueAt := fun _ => 3 * Real.log 2
  classicalRelativeTolerance := 1 / 2

theorem the_one_bin_formula_readout_has_actual_finite_integrals :
    physicalOriginalQuantumNyquistReadout.ReadoutInputsAt := by
  have logPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num [physicalOriginalQuantumNyquistReadout], ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, physicalOriginalQuantumNyquistReadout, logPositive]
  · refine ⟨by norm_num [toSpectralReadout, physicalOriginalQuantumNyquistReadout],
      by norm_num [toSpectralReadout, physicalOriginalQuantumNyquistReadout], ?_⟩
    exact Eventually.of_forall (fun _ => ⟨logPositive, Real.pi_pos.le⟩)
  · constructor
    · exact integrable_dirac (by finiteness)
    · constructor <;> exact integrable_dirac (by finiteness)
  · intro frequency _
    cases frequency
    dsimp [physicalOriginalQuantumNyquistReadout]
    simp only [one_mul, mul_one, div_one, Real.exp_log (by norm_num : (0 : Real) < 2)]
    ring
  · simp [QuantumResponse.SpectralReadout.totalNoise, toSpectralReadout, physicalOriginalQuantumNyquistReadout]
  · simp [QuantumResponse.SpectralReadout.classicalTotal, QuantumResponse.SpectralReadout.classicalPrediction,
      toSpectralReadout, physicalOriginalQuantumNyquistReadout]

theorem the_one_bin_noise_is_the_calculated_quantum_spectrum :
    physicalOriginalQuantumNyquistReadout.CalculatedSpectrumAt := by
  intro frequency _
  cases frequency
  dsimp [physicalOriginalQuantumNyquistReadout, toSpectralReadout,
    QuantumResponse.SpectralReadout.quantumPrediction, QuantumResponse.SpectralReadout.energy,
    QuantumResponse.oscillatorEnergy]
  simp only [one_mul, mul_one, div_one, Real.exp_log (by norm_num : (0 : Real) < 2)]
  field_simp
  ring

theorem original_quantum_nyquist_formula_and_inhabited_classical_regime_are_consistent :
    physicalOriginalQuantumNyquistReadout.SourceFormulaAt ∧
      physicalOriginalQuantumNyquistReadout.highTemperatureOrLowFrequencyAt () ∧
        0 < physicalOriginalQuantumNyquistReadout.frequencyValueAt () / 2 ∧
          0 < physicalOriginalQuantumNyquistReadout.oscillatorMeanEnergyValueAt () -
            physicalOriginalQuantumNyquistReadout.frequencyValueAt () / 2 := by
  have logPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have logUpper : Real.log (2 : Real) < 1 := by
    have bound := Real.log_lt_sub_one_of_pos (x := (2 : Real)) (by norm_num) (by norm_num)
    linarith
  refine ⟨physicalOriginalQuantumNyquistReadout
    |>.the_calculated_spectrum_and_actual_readout_derive_equations_four_eight_through_four_eleven
      the_one_bin_formula_readout_has_actual_finite_integrals the_one_bin_noise_is_the_calculated_quantum_spectrum,
    ?_, ?_, ?_⟩
  · norm_num [highTemperatureOrLowFrequencyAt, physicalOriginalQuantumNyquistReadout]
    exact logUpper.le
  · dsimp [physicalOriginalQuantumNyquistReadout]
    positivity
  · dsimp [physicalOriginalQuantumNyquistReadout]
    linarith

namespace Countermodels

/-- A named generalized relation can coexist with a false oscillator factor. -/
def wrongNamedGeneralizedNyquistReadout :
    GeneralizedNyquistFormulaReadout Unit where
  selectedFrequency := ()
  frequencyMeasurable := ⊤
  frequencyMeasure := Measure.dirac ()
  reducedPlanckConstantValue := 1
  boltzmannConstantValue := 1
  selectedTemperatureValue := 1
  selectedMeanSquareForceValue := 0
  selectedClassicalMeanSquareForceValue := 0
  frequencyValueAt := fun _ => 1
  dissipationValueAt := fun _ => 1
  oscillatorMeanEnergyValueAt := fun _ => 0
  positiveFrequencyNoiseSpectrumValueAt := fun _ => 0
  classicalRelativeTolerance := 1 / 2

def NamedGeneralizedNyquistOutputAt
    (readout : GeneralizedNyquistFormulaReadout Unit) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧
    0 < readout.boltzmannConstantValue ∧
      0 < readout.selectedTemperatureValue ∧
        0 < readout.frequencyValueAt readout.selectedFrequency ∧
          0 ≤ readout.dissipationValueAt readout.selectedFrequency

theorem named_generalized_relation_does_not_supply_printed_nyquist_formula :
    NamedGeneralizedNyquistOutputAt wrongNamedGeneralizedNyquistReadout /\
      Not wrongNamedGeneralizedNyquistReadout.SourceFormulaAt := by
  refine ⟨by norm_num [NamedGeneralizedNyquistOutputAt,
    wrongNamedGeneralizedNyquistReadout], ?_⟩
  intro formulas
  have positive :=
    equation_four_nine_makes_selected_oscillator_energy_positive
      wrongNamedGeneralizedNyquistReadout formulas.1 formulas.2.1
  norm_num [wrongNamedGeneralizedNyquistReadout] at positive

end Countermodels

end GeneralizedNyquistFormulaReadout

namespace QuantumResponse

set_option backward.isDefEq.respectTransparency false

namespace Countermodels

open PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels

def matchedTwoLevelExperiment : CanonicalExperiment where
  slice := twoLevelSelfSlice
  reducedPlanck := 1
  thermalScale := 1
  drive := {
    impedance := ((3 / (Real.pi * Real.log 2) : Real) : Complex)
    peakAmplitude := 1
    frequency := Real.log 2 }

theorem the_two_level_response_has_positive_physical_parameters :
    matchedTwoLevelExperiment.PhysicalAt := by
  have positive : 0 < 3 / (Real.pi * Real.log 2) := by positivity
  refine ⟨by norm_num [matchedTwoLevelExperiment], by norm_num [matchedTwoLevelExperiment], ?_, ?_,
    two_level_self_pair_is_hermitian, by norm_num [matchedTwoLevelExperiment]⟩
  · exact ⟨Real.log_pos (by norm_num), Complex.ofReal_ne_zero.mpr positive.ne'⟩
  · simpa [CanonicalExperiment.gap, matchedTwoLevelExperiment] using two_level_transition_is_thermal

theorem the_two_level_response_compares_actual_cycle_power_and_absorbed_energy :
    matchedTwoLevelExperiment.PowerCorrespondenceAt := by
  have physical := the_two_level_response_has_positive_physical_parameters
  have difference : matchedTwoLevelExperiment.slice.commutatorSpectrum.re = 1 / 3 := by
    change (twoLevelSelfSlice.forwardSpectrum - twoLevelSelfSlice.backwardSpectrum).re = _
    rw [two_level_ordered_and_symmetrized_spectra.1, two_level_ordered_and_symmetrized_spectra.2.1]
    norm_num
  rw [CanonicalExperiment.PowerCorrespondenceAt,
    matchedTwoLevelExperiment.drive.the_actual_period_average_derives_equation_two_thirteen physical.2.2.1,
    matchedTwoLevelExperiment.rate_difference_and_energy_transfer_derive_quadratic_absorption physical,
    difference]
  dsimp only [matchedTwoLevelExperiment]
  simp only [Complex.ofReal_re, Complex.normSq_ofReal, one_pow, one_mul, mul_one]
  field_simp

theorem the_two_level_force_noise_is_computed_and_strictly_positive :
    matchedTwoLevelExperiment.forceNoiseDensity = 9 / Real.pi ^ 2 ∧
      0 < matchedTwoLevelExperiment.forceNoiseDensity := by
  have sum : (matchedTwoLevelExperiment.slice.forwardSpectrum +
      matchedTwoLevelExperiment.slice.backwardSpectrum).re = 1 := by
    change (twoLevelSelfSlice.forwardSpectrum + twoLevelSelfSlice.backwardSpectrum).re = _
    rw [two_level_ordered_and_symmetrized_spectra.1, two_level_ordered_and_symmetrized_spectra.2.1]
    norm_num
  have calculated : matchedTwoLevelExperiment.forceNoiseDensity = 9 / Real.pi ^ 2 := by
    rw [CanonicalExperiment.forceNoiseDensity, CanonicalExperiment.velocityNoiseDensity, sum]
    dsimp only [matchedTwoLevelExperiment]
    simp only [Complex.normSq_ofReal, one_mul, mul_one]
    field_simp
    norm_num
  exact ⟨calculated, by rw [calculated]; positivity⟩

theorem a_nonzero_canonical_probe_has_the_actual_quantum_noise_relation :
    matchedTwoLevelExperiment.PhysicalAt ∧ matchedTwoLevelExperiment.PowerCorrespondenceAt ∧
      matchedTwoLevelExperiment.drive.peakAmplitude ≠ 0 ∧
      matchedTwoLevelExperiment.forceNoiseDensity = (2 / Real.pi) *
        matchedTwoLevelExperiment.drive.impedance.re *
          oscillatorEnergy matchedTwoLevelExperiment.thermalScale matchedTwoLevelExperiment.gap := by
  exact ⟨the_two_level_response_has_positive_physical_parameters,
    the_two_level_response_compares_actual_cycle_power_and_absorbed_energy,
    by norm_num [matchedTwoLevelExperiment],
    matchedTwoLevelExperiment.the_original_matrix_prefactors_derive_quantum_force_noise
      the_two_level_response_has_positive_physical_parameters (by norm_num [matchedTwoLevelExperiment])
      the_two_level_response_compares_actual_cycle_power_and_absorbed_energy⟩

def unprobedDoubleImpedance : CanonicalExperiment :=
  { matchedTwoLevelExperiment with drive := {
    matchedTwoLevelExperiment.drive with
    impedance := 2 * matchedTwoLevelExperiment.drive.impedance
    peakAmplitude := 0 } }

theorem the_unprobed_system_has_the_same_canonical_fluctuations :
    unprobedDoubleImpedance.PhysicalAt ∧
      unprobedDoubleImpedance.forceNoiseDensity = 4 * matchedTwoLevelExperiment.forceNoiseDensity := by
  have physical := the_two_level_response_has_positive_physical_parameters
  refine ⟨⟨physical.1, physical.2.1, ⟨physical.2.2.1.1,
      mul_ne_zero (by norm_num) physical.2.2.1.2⟩, physical.2.2.2⟩, ?_⟩
  simp [CanonicalExperiment.forceNoiseDensity, CanonicalExperiment.velocityNoiseDensity,
    unprobedDoubleImpedance, Complex.normSq_mul]
  ring

theorem zero_drive_power_balance_does_not_determine_the_noise_resistance_relation :
    unprobedDoubleImpedance.PhysicalAt ∧ unprobedDoubleImpedance.PowerCorrespondenceAt ∧
      unprobedDoubleImpedance.forceNoiseDensity ≠ (2 / Real.pi) *
        unprobedDoubleImpedance.drive.impedance.re *
          oscillatorEnergy unprobedDoubleImpedance.thermalScale unprobedDoubleImpedance.gap := by
  refine ⟨the_unprobed_system_has_the_same_canonical_fluctuations.1, ?_, ?_⟩
  · rw [CanonicalExperiment.PowerCorrespondenceAt,
      unprobedDoubleImpedance.drive.the_actual_period_average_derives_equation_two_thirteen
        the_unprobed_system_has_the_same_canonical_fluctuations.1.2.2.1,
      unprobedDoubleImpedance.rate_difference_and_energy_transfer_derive_quadratic_absorption
        the_unprobed_system_has_the_same_canonical_fluctuations.1]
    simp [unprobedDoubleImpedance]
  · have scaled : (2 / Real.pi) * unprobedDoubleImpedance.drive.impedance.re *
        oscillatorEnergy unprobedDoubleImpedance.thermalScale unprobedDoubleImpedance.gap =
      2 * ((2 / Real.pi) * matchedTwoLevelExperiment.drive.impedance.re *
        oscillatorEnergy matchedTwoLevelExperiment.thermalScale matchedTwoLevelExperiment.gap) := by
      simp [unprobedDoubleImpedance, CanonicalExperiment.gap, Complex.mul_re]
      ring
    rw [the_unprobed_system_has_the_same_canonical_fluctuations.2, scaled,
      ← a_nonzero_canonical_probe_has_the_actual_quantum_noise_relation.2.2.2]
    have positive := the_two_level_force_noise_is_computed_and_strictly_positive.2
    linarith

theorem a_reactive_periodic_response_has_no_in_phase_dissipation :
    Complex.normSq Complex.I = 1 ∧ cyclePower Complex.I 1 = 0 ∧
      cyclePower Complex.I 1 ≠ Complex.normSq Complex.I / 2 := by
  norm_num [the_cycle_mean_is_the_actual_in_phase_power]

theorem peak_amplitude_and_rms_amplitude_do_not_have_the_same_power_coefficient :
    cyclePower 1 1 = 1 / 2 ∧ cyclePower 1 1 ≠ 1 := by
  norm_num [the_cycle_mean_is_the_actual_in_phase_power]

/-- Finite readouts test the formula and its conditional classical clause;
they are not asserted to realize the original continuum density. -/
def oneBinReadout (thermal gap resistance tolerance : Real) : GeneralizedNyquistFormulaReadout Unit where
  selectedFrequency := ()
  frequencyMeasurable := ⊤
  frequencyMeasure := Measure.dirac ()
  reducedPlanckConstantValue := 1
  boltzmannConstantValue := 1
  selectedTemperatureValue := thermal
  selectedMeanSquareForceValue := (2 / Real.pi) * resistance * oscillatorEnergy thermal gap
  selectedClassicalMeanSquareForceValue := (2 / Real.pi) * resistance * thermal
  frequencyValueAt := fun _ => gap
  dissipationValueAt := fun _ => resistance
  oscillatorMeanEnergyValueAt := fun _ => oscillatorEnergy thermal gap
  positiveFrequencyNoiseSpectrumValueAt := fun _ => (2 / Real.pi) * resistance * oscillatorEnergy thermal gap
  classicalRelativeTolerance := tolerance

theorem the_finite_bin_uses_an_actual_measure_and_computed_quantum_formula
    (thermal gap resistance tolerance : Real) (thermalPositive : 0 < thermal)
    (gapPositive : 0 < gap) (resistanceNonnegative : 0 ≤ resistance) (toleranceNonnegative : 0 ≤ tolerance) :
    (oneBinReadout thermal gap resistance tolerance).SourceFormulaAt := by
  apply GeneralizedNyquistFormulaReadout.the_calculated_spectrum_and_actual_readout_derive_equations_four_eight_through_four_eleven
  · refine ⟨?_, ?_, ?_, toleranceNonnegative, ?_, ?_, ?_⟩
    · norm_num [GeneralizedNyquistFormulaReadout.FormulaDomainAt, oneBinReadout,
        thermalPositive, gapPositive]
    · refine ⟨by norm_num [oneBinReadout, GeneralizedNyquistFormulaReadout.toSpectralReadout],
        by simpa [oneBinReadout, GeneralizedNyquistFormulaReadout.toSpectralReadout] using thermalPositive, ?_⟩
      exact Eventually.of_forall (fun _ => ⟨gapPositive, resistanceNonnegative⟩)
    · constructor
      · exact integrable_dirac (by finiteness)
      · constructor <;> exact integrable_dirac (by finiteness)
    · intro frequency positive
      simp [oneBinReadout, oscillatorEnergy]
    · simp [oneBinReadout, GeneralizedNyquistFormulaReadout.toSpectralReadout, SpectralReadout.totalNoise]
    · simp [oneBinReadout, GeneralizedNyquistFormulaReadout.toSpectralReadout,
        SpectralReadout.classicalTotal, SpectralReadout.classicalPrediction]
  · intro frequency positive
    simp [oneBinReadout, GeneralizedNyquistFormulaReadout.toSpectralReadout,
      SpectralReadout.quantumPrediction, SpectralReadout.energy]

theorem the_exact_quantum_formula_is_valid_outside_the_selected_classical_regime :
    (oneBinReadout (1 / 2) (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
      ¬(oneBinReadout (1 / 2) (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt () := by
  refine ⟨the_finite_bin_uses_an_actual_measure_and_computed_quantum_formula _ _ _ _
    (by norm_num) (Real.log_pos (by norm_num)) Real.pi_pos.le (by norm_num), ?_⟩
  intro regime
  have small := regime.2
  norm_num [oneBinReadout] at small
  linarith [Real.log_two_gt_d9]

theorem a_controlled_classical_approximation_is_not_an_exact_quantum_equality :
    (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
      (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt () ∧
      (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedMeanSquareForceValue ≠
        (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedClassicalMeanSquareForceValue := by
  refine ⟨the_finite_bin_uses_an_actual_measure_and_computed_quantum_formula _ _ _ _
    (by norm_num) (Real.log_pos (by norm_num)) Real.pi_pos.le (by norm_num), ?_, ?_⟩
  · norm_num [GeneralizedNyquistFormulaReadout.highTemperatureOrLowFrequencyAt, oneBinReadout]
    linarith [Real.log_two_lt_d9]
  · simp [oneBinReadout, oscillatorEnergy, Real.exp_log (show (0 : Real) < 2 by norm_num)]
    linarith [Real.log_two_gt_d9]

theorem the_computed_oscillator_energy_is_not_exactly_classical_in_the_comparison_regime :
    (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
      (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt () ∧
      (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).oscillatorMeanEnergyValueAt () ≠
        (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).boltzmannConstantValue *
          (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedTemperatureValue := by
  refine ⟨a_controlled_classical_approximation_is_not_an_exact_quantum_equality.1,
    a_controlled_classical_approximation_is_not_an_exact_quantum_equality.2.1, ?_⟩
  simp [oneBinReadout, oscillatorEnergy, Real.exp_log (show (0 : Real) < 2 by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem a_finite_spectral_bin_is_not_the_original_continuum_frequency_measure :
    (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
      ¬(oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).toSpectralReadout.AngularFrequencyRepresentationAt := by
  refine ⟨a_controlled_classical_approximation_is_not_an_exact_quantum_equality.1, ?_⟩
  intro representation
  have equality := congrArg (fun measure : Measure Real => measure {Real.log 2}) representation.2
  change (Measure.map (fun _ : Unit => Real.log 2) (Measure.dirac ())) {Real.log 2} =
    (volume.restrict (Ioi (0 : Real))) {Real.log 2} at equality
  simp [Measure.map_dirac, Measure.restrict_apply (measurableSet_singleton _),
    Real.log_pos (show (1 : Real) < 2 by norm_num)] at equality

def twoBandReadout : SpectralReadout Bool where
  frequencyMeasurable := ⊤
  frequencyMeasure := Measure.count
  reducedPlanck := 1
  thermalScale := 1
  frequency := fun high => if high then 8 * Real.log 2 else Real.log 2
  resistance := fun _ => 1
  forceNoise := fun high => (2 / Real.pi) * oscillatorEnergy 1 (if high then 8 * Real.log 2 else Real.log 2)

theorem the_two_frequency_bins_have_finite_actual_quantum_noise :
    twoBandReadout.PhysicalAt ∧ twoBandReadout.FiniteAt ∧ twoBandReadout.QuantumRelationAt := by
  refine ⟨⟨by norm_num [twoBandReadout], by norm_num [twoBandReadout], ?_⟩, ?_, ?_⟩
  · apply Eventually.of_forall
    intro high
    cases high <;> constructor <;> dsimp [twoBandReadout] <;> positivity
  · constructor
    · exact integrable_count_iff.mpr (hasSum_fintype _).summable
    · constructor <;> exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · apply Eventually.of_forall
    intro high
    simp [twoBandReadout, SpectralReadout.quantumPrediction, SpectralReadout.energy]

theorem the_two_bin_means_are_the_sums_of_their_actual_spectral_weights :
    twoBandReadout.totalNoise = (2 / Real.pi) *
      (oscillatorEnergy 1 (Real.log 2) + oscillatorEnergy 1 (8 * Real.log 2)) ∧
      twoBandReadout.classicalTotal = (2 / Real.pi) * 2 := by
  constructor
  · change (∫ high : Bool, (2 / Real.pi) *
      oscillatorEnergy 1 (if high then 8 * Real.log 2 else Real.log 2) ∂Measure.count) = _
    rw [integral_count, Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_false, if_true]
    ring
  · change (∫ _ : Bool, (2 / Real.pi) * 1 * 1 ∂Measure.count) = _
    rw [integral_count, Fintype.sum_bool]
    ring

theorem one_low_selected_frequency_does_not_control_the_integrated_classical_error :
    twoBandReadout.PhysicalAt ∧ twoBandReadout.FiniteAt ∧ twoBandReadout.QuantumRelationAt ∧
      twoBandReadout.reducedPlanck * twoBandReadout.frequency false ≤
        2 * (1 / 2 : Real) * twoBandReadout.thermalScale ∧
      ¬(|twoBandReadout.totalNoise - twoBandReadout.classicalTotal| ≤
        (1 / 2 : Real) * twoBandReadout.classicalTotal) := by
  refine ⟨the_two_frequency_bins_have_finite_actual_quantum_noise.1,
    the_two_frequency_bins_have_finite_actual_quantum_noise.2.1,
    the_two_frequency_bins_have_finite_actual_quantum_noise.2.2, ?_, ?_⟩
  · dsimp [twoBandReadout]
    linarith [Real.log_two_lt_d9]
  · have low : 1 < oscillatorEnergy 1 (Real.log 2) := by
      simp [oscillatorEnergy, Real.exp_log (show (0 : Real) < 2 by norm_num)]
      linarith [Real.log_two_gt_d9]
    have occupation := (the_thermal_occupation_is_positive_and_bounded_by_equipartition
      1 (8 * Real.log 2) (by norm_num) (by positivity)).1
    have high : 2 < oscillatorEnergy 1 (8 * Real.log 2) := by
      unfold oscillatorEnergy
      linarith [Real.log_two_gt_d9]
    intro bound
    rw [the_two_bin_means_are_the_sums_of_their_actual_spectral_weights.1,
      the_two_bin_means_are_the_sums_of_their_actual_spectral_weights.2] at bound
    have upper := le_trans (le_abs_self _) bound
    have scaled := mul_lt_mul_of_pos_left (show
      3 < oscillatorEnergy 1 (Real.log 2) + oscillatorEnergy 1 (8 * Real.log 2) by linarith)
      (show (0 : Real) < 2 / Real.pi by positivity)
    nlinarith

def unfilteredQuantumContinuum : SpectralReadout Real where
  frequencyMeasurable := inferInstance
  frequencyMeasure := volume.restrict (Ioi 0)
  reducedPlanck := 1
  thermalScale := 1
  frequency := id
  resistance := fun _ => 1
  forceNoise := fun omega => (2 / Real.pi) * oscillatorEnergy 1 omega

theorem the_unfiltered_continuum_has_the_actual_angular_measure_and_pointwise_quantum_relation :
    unfilteredQuantumContinuum.PhysicalAt ∧ unfilteredQuantumContinuum.QuantumRelationAt ∧
      unfilteredQuantumContinuum.AngularFrequencyRepresentationAt := by
  refine ⟨⟨by norm_num [unfilteredQuantumContinuum], by norm_num [unfilteredQuantumContinuum], ?_⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with omega positive
    exact ⟨positive, by norm_num [unfilteredQuantumContinuum]⟩
  · apply Eventually.of_forall
    intro omega
    simp [unfilteredQuantumContinuum, SpectralReadout.quantumPrediction, SpectralReadout.energy]
  · exact ⟨MeasurableEmbedding.id, Measure.map_id⟩

theorem a_pointwise_quantum_relation_does_not_make_the_continuum_noise_integrable :
    unfilteredQuantumContinuum.PhysicalAt ∧ unfilteredQuantumContinuum.QuantumRelationAt ∧
      unfilteredQuantumContinuum.AngularFrequencyRepresentationAt ∧
      ¬Integrable unfilteredQuantumContinuum.forceNoise unfilteredQuantumContinuum.frequencyMeasure := by
  refine ⟨the_unfiltered_continuum_has_the_actual_angular_measure_and_pointwise_quantum_relation.1,
    the_unfiltered_continuum_has_the_actual_angular_measure_and_pointwise_quantum_relation.2.1,
    the_unfiltered_continuum_has_the_actual_angular_measure_and_pointwise_quantum_relation.2.2, ?_⟩
  intro integrable
  have tail : IntegrableOn unfilteredQuantumContinuum.forceNoise (Ioi (2 : Real)) volume :=
    integrable.mono_measure (Measure.restrict_mono (by
      intro omega member
      change (0 : Real) < omega
      exact lt_trans (by norm_num : (0 : Real) < 2) member) le_rfl)
  have lower : ∀ᵐ omega ∂volume.restrict (Ioi (2 : Real)),
      ‖(2 / Real.pi : Real)‖ ≤ unfilteredQuantumContinuum.forceNoise omega := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with omega beyond
    change 2 < omega at beyond
    have positive : 0 < omega := lt_trans (by norm_num) beyond
    have occupation := (the_thermal_occupation_is_positive_and_bounded_by_equipartition
      1 omega (by norm_num) positive).1
    have energy : 1 < oscillatorEnergy 1 omega := by
      unfold oscillatorEnergy
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (show (0 : Real) < 2 / Real.pi by positivity)]
    dsimp [unfilteredQuantumContinuum]
    nlinarith [mul_lt_mul_of_pos_left energy (show (0 : Real) < 2 / Real.pi by positivity)]
  have impossible := (integrableOn_const_iff (by finiteness)).mp
    (tail.mono' aestronglyMeasurable_const lower)
  simp at impossible

end Countermodels

end QuantumResponse

/-- Sections II-IV distinguish Boltzmann-related upward/downward transitions,
their sum and difference, and the quantum versus classical force spectra. -/
structure OriginalSpectralBalanceReadout where
  reducedPlanckConstantValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  frequencyValue : Real
  upwardTransitionWeightValue : Real
  downwardTransitionWeightValue : Real
  detailedBalanceRatioValue : Real
  dissipativeSpectralDifferenceValue : Real
  fluctuationSpectralSumValue : Real
  spectralRatioValue : Real
  zeroPointEnergyValue : Real
  planckOccupationEnergyValue : Real
  oscillatorMeanEnergyValue : Real
  dissipativeResistanceValue : Real
  quantumForceNoiseSpectrumValue : Real
  classicalThermalEnergyValue : Real
  classicalForceNoiseSpectrumValue : Real

namespace OriginalSpectralBalanceReadout

def HasOriginalBoltzmannDetailedBalance
    (readout : OriginalSpectralBalanceReadout) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧
    0 < readout.boltzmannConstantValue ∧
      0 < readout.temperatureValue ∧
        0 < readout.frequencyValue ∧
          0 < readout.upwardTransitionWeightValue ∧
            0 < readout.downwardTransitionWeightValue ∧
              readout.detailedBalanceRatioValue =
                readout.upwardTransitionWeightValue /
                  readout.downwardTransitionWeightValue ∧
                readout.detailedBalanceRatioValue =
                  Real.exp
                    (-readout.reducedPlanckConstantValue *
                        readout.frequencyValue /
                      (readout.boltzmannConstantValue *
                        readout.temperatureValue))

def HasOriginalDistinctDissipationAndFluctuationSums
    (readout : OriginalSpectralBalanceReadout) : Prop :=
  readout.dissipativeSpectralDifferenceValue =
      readout.downwardTransitionWeightValue -
        readout.upwardTransitionWeightValue ∧
    readout.fluctuationSpectralSumValue =
        readout.downwardTransitionWeightValue +
          readout.upwardTransitionWeightValue ∧
      0 < readout.dissipativeSpectralDifferenceValue ∧
        readout.spectralRatioValue =
          readout.fluctuationSpectralSumValue /
            readout.dissipativeSpectralDifferenceValue ∧
          readout.spectralRatioValue =
            (1 + readout.detailedBalanceRatioValue) /
              (1 - readout.detailedBalanceRatioValue)

def HasOriginalSeparateZeroPointAndPlanckContributions
    (readout : OriginalSpectralBalanceReadout) : Prop :=
  readout.zeroPointEnergyValue =
      readout.reducedPlanckConstantValue * readout.frequencyValue / 2 ∧
    readout.planckOccupationEnergyValue =
        readout.reducedPlanckConstantValue * readout.frequencyValue /
          (Real.exp
              (readout.reducedPlanckConstantValue *
                  readout.frequencyValue /
                (readout.boltzmannConstantValue *
                  readout.temperatureValue)) - 1) ∧
      readout.oscillatorMeanEnergyValue =
          readout.zeroPointEnergyValue +
            readout.planckOccupationEnergyValue ∧
        0 < readout.zeroPointEnergyValue ∧
          0 < readout.planckOccupationEnergyValue

def HasOriginalQuantumSpectrumAndQualifiedClassicalLimit
    (readout : OriginalSpectralBalanceReadout) : Prop :=
  0 < readout.dissipativeResistanceValue ∧
    readout.quantumForceNoiseSpectrumValue =
        (2 / Real.pi) * readout.dissipativeResistanceValue *
          readout.oscillatorMeanEnergyValue ∧
      readout.classicalThermalEnergyValue =
          readout.boltzmannConstantValue * readout.temperatureValue ∧
        readout.classicalForceNoiseSpectrumValue =
            (2 / Real.pi) * readout.dissipativeResistanceValue *
              readout.classicalThermalEnergyValue ∧
          readout.reducedPlanckConstantValue * readout.frequencyValue <
              readout.classicalThermalEnergyValue ∧
            |readout.oscillatorMeanEnergyValue -
                readout.classicalThermalEnergyValue| ≤
              readout.classicalThermalEnergyValue / 2

def RetainsOriginalDetailedBalanceQuantumNoiseAndClassicalScope
    (readout : OriginalSpectralBalanceReadout) : Prop :=
  readout.HasOriginalBoltzmannDetailedBalance ∧
    readout.HasOriginalDistinctDissipationAndFluctuationSums ∧
      readout.HasOriginalSeparateZeroPointAndPlanckContributions ∧
        readout.HasOriginalQuantumSpectrumAndQualifiedClassicalLimit

/-- Sections II-IV, especially (2.8) and (4.3)-(4.5). The spectral weights
are obtained from one canonical ensemble and one Hermitian coordinate. The
legacy `upward` slot denotes the suppressed upper-state population term;
it is the emission weight, not the lower-population absorption weight.
Spectral resolution and convergence remain explicit physical inputs. -/
def HasCanonicalTransitionRepresentation (readout : OriginalSpectralBalanceReadout)
    (slice : ThermalTransitionSpectrum.TransitionSlice) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧
    0 < readout.boltzmannConstantValue ∧
    0 < readout.temperatureValue ∧
    0 < readout.frequencyValue ∧
    slice.NonvacuousSelfAt (readout.reducedPlanckConstantValue * readout.frequencyValue) ∧
    slice.ensemble.inverseTemperature =
      1 / (readout.boltzmannConstantValue * readout.temperatureValue) ∧
    readout.upwardTransitionWeightValue = slice.backwardSpectrum.re ∧
    readout.downwardTransitionWeightValue = slice.forwardSpectrum.re ∧
    readout.detailedBalanceRatioValue =
      readout.upwardTransitionWeightValue / readout.downwardTransitionWeightValue ∧
    readout.dissipativeSpectralDifferenceValue = slice.commutatorSpectrum.re ∧
    readout.fluctuationSpectralSumValue =
      (slice.forwardSpectrum + slice.backwardSpectrum).re ∧
    readout.spectralRatioValue =
      readout.fluctuationSpectralSumValue / readout.dissipativeSpectralDifferenceValue

theorem canonical_transitions_derive_original_detailed_balance_and_sums
    (readout : OriginalSpectralBalanceReadout)
    (slice : ThermalTransitionSpectrum.TransitionSlice)
    (representation : readout.HasCanonicalTransitionRepresentation slice) :
    readout.HasOriginalBoltzmannDetailedBalance ∧
      readout.HasOriginalDistinctDissipationAndFluctuationSums := by
  rcases representation with
    ⟨planck, boltzmann, temperature, frequency, active, beta,
      upper, lower, ratio, difference, sum, sumRatio⟩
  have sums := slice.self_spectrum_has_canonical_sum_and_difference
    (readout.reducedPlanckConstantValue * readout.frequencyValue)
      active.1.2.2.1 active.2.2.1
  have positive := slice.active_self_noise_has_positive_dissipation
    (readout.reducedPlanckConstantValue * readout.frequencyValue) active
  have computedRatio : readout.detailedBalanceRatioValue =
      Real.exp (-slice.ensemble.inverseTemperature *
        (readout.reducedPlanckConstantValue * readout.frequencyValue)) := by
    rw [ratio, upper, lower, sums.2.1, sums.1]
    exact mul_div_cancel_right₀ _ (ne_of_gt active.2.2.2)
  have exponent : -slice.ensemble.inverseTemperature *
      (readout.reducedPlanckConstantValue * readout.frequencyValue) =
      -readout.reducedPlanckConstantValue * readout.frequencyValue /
        (readout.boltzmannConstantValue * readout.temperatureValue) := by
    rw [beta]
    ring
  constructor
  · refine ⟨planck, boltzmann, temperature, frequency, ?_, ?_, ratio, ?_⟩
    · rw [upper]
      exact positive.1
    · rw [lower, sums.1]
      exact active.2.2.2
    · rw [computedRatio, exponent]
  · refine ⟨?_, ?_, ?_, sumRatio, ?_⟩
    · rw [difference, lower, upper,
        ThermalTransitionSpectrum.TransitionSlice.commutatorSpectrum, Complex.sub_re]
    · rw [sum, lower, upper, Complex.add_re]
    · rw [difference]
      exact positive.2
    · rw [sumRatio, difference, sum, computedRatio]
      exact slice.active_self_noise_has_thermal_sum_difference_ratio _ active

/-- The original (4.6)-(4.7) retain their distinct response and force-noise
prefactors. In (4.6) it is pi*omega, not pi*omega/hbar. The Q-dot conversion
accounts for the hbar*omega^2 factor in the positive-frequency force noise. -/
def HasOriginalMatrixElementReadouts (readout : OriginalSpectralBalanceReadout)
    (impedanceModulusSquared : Real) : Prop :=
  0 < impedanceModulusSquared ∧
    readout.dissipativeResistanceValue = Real.pi * readout.frequencyValue *
      impedanceModulusSquared * readout.dissipativeSpectralDifferenceValue ∧
    readout.quantumForceNoiseSpectrumValue = impedanceModulusSquared *
      readout.reducedPlanckConstantValue * readout.frequencyValue ^ 2 *
        readout.fluctuationSpectralSumValue

/-- The noise relation follows by comparing separately identified response
and fluctuation integrals, without assuming the relation being derived. -/
theorem original_matrix_element_readouts_derive_quantum_noise_relation
    (readout : OriginalSpectralBalanceReadout)
    (slice : ThermalTransitionSpectrum.TransitionSlice)
    (impedanceModulusSquared : Real)
    (representation : readout.HasCanonicalTransitionRepresentation slice)
    (readouts : readout.HasOriginalMatrixElementReadouts impedanceModulusSquared) :
    readout.quantumForceNoiseSpectrumValue =
      (2 / Real.pi) * readout.dissipativeResistanceValue *
        ThermalTransitionSpectrum.oscillatorEnergy slice.ensemble.inverseTemperature
          (readout.reducedPlanckConstantValue * readout.frequencyValue) := by
  rcases representation with
    ⟨planck, _boltzmann, _temperature, frequency, active, _beta,
      _upper, _lower, _ratio, difference, sum, _sumRatio⟩
  have sums := slice.self_spectrum_has_canonical_sum_and_difference
    (readout.reducedPlanckConstantValue * readout.frequencyValue)
      active.1.2.2.1 active.2.2.1
  have gapNonzero := ne_of_gt (mul_pos planck frequency)
  have denominator := ThermalTransitionSpectrum.thermal_denominator_nonzero
    active.1.2.1 gapNonzero
  rw [readouts.2.2, readouts.2.1, difference, sum, sums.2.2.1, sums.2.2.2,
    ThermalTransitionSpectrum.oscillatorEnergy, if_neg gapNonzero]
  generalize Real.exp (-slice.ensemble.inverseTemperature *
    (readout.reducedPlanckConstantValue * readout.frequencyValue)) = thermalRatio at *
  field_simp [ne_of_gt Real.pi_pos, denominator]

/-- The high-temperature comparison is separate from the exact quantum
relation. No quantum force-noise equality is assumed in this input. -/
def HasOriginalClassicalComparison (readout : OriginalSpectralBalanceReadout) : Prop :=
  readout.classicalThermalEnergyValue =
      readout.boltzmannConstantValue * readout.temperatureValue ∧
    readout.classicalForceNoiseSpectrumValue =
      (2 / Real.pi) * readout.dissipativeResistanceValue *
        readout.classicalThermalEnergyValue ∧
    readout.reducedPlanckConstantValue * readout.frequencyValue <
      readout.classicalThermalEnergyValue ∧
    |readout.oscillatorMeanEnergyValue - readout.classicalThermalEnergyValue| ≤
      readout.classicalThermalEnergyValue / 2

theorem canonical_matrix_elements_and_classical_comparison_retain_original_scope
    (readout : OriginalSpectralBalanceReadout)
    (slice : ThermalTransitionSpectrum.TransitionSlice) (impedanceModulusSquared : Real)
    (representation : readout.HasCanonicalTransitionRepresentation slice)
    (energy : readout.HasOriginalSeparateZeroPointAndPlanckContributions)
    (readouts : readout.HasOriginalMatrixElementReadouts impedanceModulusSquared)
    (classicalComparison : readout.HasOriginalClassicalComparison) :
    readout.RetainsOriginalDetailedBalanceQuantumNoiseAndClassicalScope := by
  have balance := readout.canonical_transitions_derive_original_detailed_balance_and_sums
    slice representation
  have noise := readout.original_matrix_element_readouts_derive_quantum_noise_relation
    slice impedanceModulusSquared representation readouts
  rcases representation with
    ⟨planck, _boltzmann, _temperature, frequency, active, beta, _rest⟩
  have factor : ThermalTransitionSpectrum.oscillatorEnergy slice.ensemble.inverseTemperature
      (readout.reducedPlanckConstantValue * readout.frequencyValue) =
      readout.oscillatorMeanEnergyValue := by
    rw [ThermalTransitionSpectrum.oscillator_energy_eq_zero_point_plus_planck
      active.1.2.1 (ne_of_gt (mul_pos planck frequency)), energy.2.2.1, energy.1, energy.2.1]
    rw [beta]
    rw [show (1 / (readout.boltzmannConstantValue * readout.temperatureValue)) *
        (readout.reducedPlanckConstantValue * readout.frequencyValue) =
        (readout.reducedPlanckConstantValue * readout.frequencyValue) /
          (readout.boltzmannConstantValue * readout.temperatureValue) by ring]
  have resistance : 0 < readout.dissipativeResistanceValue := by
    rw [readouts.2.1]
    exact mul_pos (mul_pos (mul_pos Real.pi_pos frequency) readouts.1) balance.2.2.2.1
  refine ⟨balance.1, balance.2, energy, resistance, ?_, classicalComparison⟩
  rw [noise, factor]

noncomputable def physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit :
    OriginalSpectralBalanceReadout where
  reducedPlanckConstantValue := 1
  boltzmannConstantValue := 1
  temperatureValue := 1
  frequencyValue := Real.log 2
  upwardTransitionWeightValue := 1
  downwardTransitionWeightValue := 2
  detailedBalanceRatioValue := 1 / 2
  dissipativeSpectralDifferenceValue := 1
  fluctuationSpectralSumValue := 3
  spectralRatioValue := 3
  zeroPointEnergyValue := Real.log 2 / 2
  planckOccupationEnergyValue := Real.log 2
  oscillatorMeanEnergyValue := 3 * Real.log 2 / 2
  dissipativeResistanceValue := Real.pi
  quantumForceNoiseSpectrumValue := 3 * Real.log 2
  classicalThermalEnergyValue := 1
  classicalForceNoiseSpectrumValue := 2

theorem original_boltzmann_difference_sum_zero_point_and_classical_scope_are_inhabited :
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit
      |>.RetainsOriginalDetailedBalanceQuantumNoiseAndClassicalScope := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have logLower : (1 / 2 : Real) ≤ Real.log 2 := by
    have bound :=
      Real.one_sub_inv_le_log_of_pos (x := (2 : Real)) (by norm_num)
    norm_num at bound ⊢
    exact bound
  have logUpper : Real.log (2 : Real) < 1 := by
    have bound :=
      Real.log_lt_sub_one_of_pos (x := (2 : Real))
        (by norm_num) (by norm_num)
    linarith
  have expLog : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  have expNegLog : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, expLog]
    simp [one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [HasOriginalBoltzmannDetailedBalance,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit,
      logPositive, expNegLog]
  · norm_num [HasOriginalDistinctDissipationAndFluctuationSums,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
    exact ⟨rfl, rfl⟩
  · dsimp [HasOriginalSeparateZeroPointAndPlanckContributions,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ring
    · simp only [one_mul, mul_one, div_one, expLog]
      ring
    · ring
    · positivity
    · exact logPositive
  · dsimp [HasOriginalQuantumSpectrumAndQualifiedClassicalLimit,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
    refine ⟨Real.pi_pos, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [ne_of_gt Real.pi_pos]
    · norm_num
    · field_simp [ne_of_gt Real.pi_pos]
    · simpa using logUpper
    · rw [abs_le]
      constructor <;> nlinarith

end OriginalSpectralBalanceReadout

/-- Sections V-VII retain distinct Brownian, electric-radiation, and
acoustic quantities rather than identifying three named applications. -/
structure OriginalBrownianRadiationAcousticReadout where
  frictionValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  lowFrequencyValue : Real
  highFrequencyValue : Real
  lowOscillatorEnergyValue : Real
  highOscillatorEnergyValue : Real
  lowBrownianNoiseValue : Real
  highBrownianNoiseValue : Real
  classicalWhiteNoiseValue : Real
  dipoleChargeValue : Real
  lightSpeedValue : Real
  dipoleFrequencyValue : Real
  dipoleRadiationResistanceValue : Real
  electricFieldComponentVarianceValue : Real
  isotropicVacuumEnergyDensityValue : Real
  vacuumZeroPointDensityValue : Real
  vacuumPlanckDensityValue : Real
  gasDensityValue : Real
  soundSpeedValue : Real
  acousticFrequencyValue : Real
  acousticOscillatorEnergyValue : Real
  volumePressureVarianceValue : Real
  wallPressureVarianceValue : Real
  wallNormalVelocityValue : Real
  bulkNormalVelocityValue : Real
  specificHeatPressureValue : Real
  specificHeatVolumeValue : Real
  isothermalCompressibilityValue : Real

namespace OriginalBrownianRadiationAcousticReadout

def HasOriginalNonwhiteBrownianNoise
    (readout : OriginalBrownianRadiationAcousticReadout) : Prop :=
  0 < readout.frictionValue ∧
    0 < readout.lowFrequencyValue ∧
      readout.lowFrequencyValue < readout.highFrequencyValue ∧
        readout.lowBrownianNoiseValue =
            (2 / Real.pi) * readout.frictionValue *
              readout.lowOscillatorEnergyValue ∧
          readout.highBrownianNoiseValue =
              (2 / Real.pi) * readout.frictionValue *
                readout.highOscillatorEnergyValue ∧
            readout.classicalWhiteNoiseValue =
                (2 / Real.pi) * readout.frictionValue *
                  readout.boltzmannConstantValue * readout.temperatureValue ∧
              readout.lowBrownianNoiseValue <
                readout.highBrownianNoiseValue

def HasOriginalDipoleResistanceAndSplitVacuumDensity
    (readout : OriginalBrownianRadiationAcousticReadout) : Prop :=
  0 < readout.lightSpeedValue ∧
    readout.dipoleChargeValue ≠ 0 ∧
      0 < readout.dipoleFrequencyValue ∧
        readout.dipoleRadiationResistanceValue =
            2 * readout.dipoleChargeValue ^ 2 *
              readout.dipoleFrequencyValue ^ 2 /
                (3 * readout.lightSpeedValue ^ 3) ∧
          readout.isotropicVacuumEnergyDensityValue =
              3 * readout.electricFieldComponentVarianceValue /
                (4 * Real.pi) ∧
            readout.isotropicVacuumEnergyDensityValue =
                readout.vacuumZeroPointDensityValue +
                  readout.vacuumPlanckDensityValue ∧
              0 < readout.vacuumZeroPointDensityValue ∧
                0 < readout.vacuumPlanckDensityValue

def HasOriginalVolumeWallNodeAndAdiabaticSound
    (readout : OriginalBrownianRadiationAcousticReadout) : Prop :=
  0 < readout.gasDensityValue ∧
    0 < readout.soundSpeedValue ∧
      readout.volumePressureVarianceValue =
          readout.gasDensityValue *
              readout.acousticOscillatorEnergyValue *
              readout.acousticFrequencyValue ^ 2 /
            (2 * Real.pi ^ 2 * readout.soundSpeedValue ^ 3) ∧
        readout.wallPressureVarianceValue =
            readout.gasDensityValue *
                readout.acousticOscillatorEnergyValue *
                readout.acousticFrequencyValue ^ 2 /
              (Real.pi ^ 2 * readout.soundSpeedValue ^ 3) ∧
          readout.wallPressureVarianceValue =
              2 * readout.volumePressureVarianceValue ∧
            0 < readout.volumePressureVarianceValue ∧
              readout.wallNormalVelocityValue = 0 ∧
                0 < readout.bulkNormalVelocityValue ∧
                  readout.soundSpeedValue ^ 2 =
                    readout.specificHeatPressureValue /
                      (readout.gasDensityValue *
                        readout.specificHeatVolumeValue *
                        readout.isothermalCompressibilityValue)

def RetainsOriginalBrownianVacuumAndAcousticApplications
    (readout : OriginalBrownianRadiationAcousticReadout) : Prop :=
  readout.HasOriginalNonwhiteBrownianNoise ∧
    readout.HasOriginalDipoleResistanceAndSplitVacuumDensity ∧
      readout.HasOriginalVolumeWallNodeAndAdiabaticSound

noncomputable def physicalOriginalBrownianVacuumAndWallNoise :
    OriginalBrownianRadiationAcousticReadout where
  frictionValue := 3
  boltzmannConstantValue := 1
  temperatureValue := 1
  lowFrequencyValue := Real.log 2
  highFrequencyValue := 2 * Real.log 2
  lowOscillatorEnergyValue := 3 * Real.log 2 / 2
  highOscillatorEnergyValue := 5 * Real.log 2 / 3
  lowBrownianNoiseValue := 9 * Real.log 2 / Real.pi
  highBrownianNoiseValue := 10 * Real.log 2 / Real.pi
  classicalWhiteNoiseValue := 6 / Real.pi
  dipoleChargeValue := 2
  lightSpeedValue := 2
  dipoleFrequencyValue := 2
  dipoleRadiationResistanceValue := 4 / 3
  electricFieldComponentVarianceValue := 4 * Real.pi
  isotropicVacuumEnergyDensityValue := 3
  vacuumZeroPointDensityValue := 1
  vacuumPlanckDensityValue := 2
  gasDensityValue := 2
  soundSpeedValue := 2
  acousticFrequencyValue := 2
  acousticOscillatorEnergyValue := 3
  volumePressureVarianceValue := 3 / (2 * Real.pi ^ 2)
  wallPressureVarianceValue := 3 / Real.pi ^ 2
  wallNormalVelocityValue := 0
  bulkNormalVelocityValue := 1
  specificHeatPressureValue := 4
  specificHeatVolumeValue := 1
  isothermalCompressibilityValue := 1 / 2

theorem original_brownian_nonwhite_dipole_planck_and_double_wall_noise_are_inhabited :
    physicalOriginalBrownianVacuumAndWallNoise
      |>.RetainsOriginalBrownianVacuumAndAcousticApplications := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have piPositive := Real.pi_pos
  have piNonzero := ne_of_gt piPositive
  refine ⟨?_, ?_, ?_⟩
  · dsimp [HasOriginalNonwhiteBrownianNoise,
      physicalOriginalBrownianVacuumAndWallNoise]
    refine ⟨by norm_num, logPositive, by linarith, ?_, ?_, ?_, ?_⟩
    · field_simp [piNonzero]
      norm_num
    · field_simp [piNonzero]
      norm_num
    · field_simp [piNonzero]
      norm_num
    · apply (div_lt_div_iff_of_pos_right piPositive).2
      linarith
  · dsimp [HasOriginalDipoleResistanceAndSplitVacuumDensity,
      physicalOriginalBrownianVacuumAndWallNoise]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_,
      by norm_num, by norm_num, by norm_num⟩
    · norm_num
    · field_simp [piNonzero]
  · dsimp [HasOriginalVolumeWallNodeAndAdiabaticSound,
      physicalOriginalBrownianVacuumAndWallNoise]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_,
      by norm_num, by norm_num, ?_⟩
    · field_simp [piNonzero]
    · field_simp [piNonzero]
    · field_simp [piNonzero]
    · positivity
    · norm_num

end OriginalBrownianRadiationAcousticReadout

/-- Section VIII describes a distinct source and dissipative partner, actual
coherence/energy changes, and a proposed rather than completed broad theory. -/
structure OriginalTwoSystemCoherenceReadout where
  sourceSystemIdentifierValue : Nat
  dissipativeSystemIdentifierValue : Nat
  initialCouplingValue : Real
  laterCouplingValue : Real
  initialSourceEnergyValue : Real
  finalThermalSourceEnergyValue : Real
  transferredEnergyValue : Real
  initialPeriodicAmplitudeValue : Real
  finalPeriodicAmplitudeValue : Real
  initialCoherenceValue : Real
  finalCoherenceValue : Real
  fluctuationBackreactionValue : Real
  completedGeneralIrreversibilityTheoryCountValue : Nat
  proposedFutureIrreversibilityTheoryCountValue : Nat

namespace OriginalTwoSystemCoherenceReadout

def HasOriginalDistinctInitiallyCoherentSource
    (readout : OriginalTwoSystemCoherenceReadout) : Prop :=
  readout.sourceSystemIdentifierValue ≠
      readout.dissipativeSystemIdentifierValue ∧
    readout.initialCouplingValue = 0 ∧
      0 < readout.initialSourceEnergyValue ∧
        0 < readout.initialPeriodicAmplitudeValue ∧
          0 < readout.initialCoherenceValue

def HasOriginalFluctuationBackreactionAndEnergyTransfer
    (readout : OriginalTwoSystemCoherenceReadout) : Prop :=
  0 < readout.laterCouplingValue ∧
    0 < readout.fluctuationBackreactionValue ∧
      readout.finalPeriodicAmplitudeValue = 0 ∧
        readout.finalCoherenceValue = 0 ∧
          0 < readout.finalThermalSourceEnergyValue ∧
            0 < readout.transferredEnergyValue ∧
              readout.initialSourceEnergyValue =
                readout.finalThermalSourceEnergyValue +
                  readout.transferredEnergyValue

def HasOriginalFutureRatherThanCompletedIrreversibilityProgram
    (readout : OriginalTwoSystemCoherenceReadout) : Prop :=
  readout.completedGeneralIrreversibilityTheoryCountValue = 0 ∧
    0 < readout.proposedFutureIrreversibilityTheoryCountValue

def RetainsOriginalTwoSystemBackreactionAndOpenProgram
    (readout : OriginalTwoSystemCoherenceReadout) : Prop :=
  readout.HasOriginalDistinctInitiallyCoherentSource ∧
    readout.HasOriginalFluctuationBackreactionAndEnergyTransfer ∧
      readout.HasOriginalFutureRatherThanCompletedIrreversibilityProgram

def physicalOriginalDistinctSourceWithOpenIrreversibilityProgram :
    OriginalTwoSystemCoherenceReadout where
  sourceSystemIdentifierValue := 1
  dissipativeSystemIdentifierValue := 2
  initialCouplingValue := 0
  laterCouplingValue := 1
  initialSourceEnergyValue := 10
  finalThermalSourceEnergyValue := 2
  transferredEnergyValue := 8
  initialPeriodicAmplitudeValue := 3
  finalPeriodicAmplitudeValue := 0
  initialCoherenceValue := 1
  finalCoherenceValue := 0
  fluctuationBackreactionValue := 1
  completedGeneralIrreversibilityTheoryCountValue := 0
  proposedFutureIrreversibilityTheoryCountValue := 1

theorem original_distinct_source_loses_coherence_without_completing_irreversibility_theory :
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram
      |>.RetainsOriginalTwoSystemBackreactionAndOpenProgram := by
  norm_num [RetainsOriginalTwoSystemBackreactionAndOpenProgram,
    HasOriginalDistinctInitiallyCoherentSource,
    HasOriginalFluctuationBackreactionAndEnergyTransfer,
    HasOriginalFutureRatherThanCompletedIrreversibilityProgram,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

end OriginalTwoSystemCoherenceReadout

structure GeneralizedNoiseFramework (T : CallenWeltonTypes) where
  equilibriumRegime : T.Regime
  generalSystem : T.System
  sourceSystem : T.System
  brownianSystem : T.System
  dipoleRadiationSystem : T.System
  acousticRadiationSystem : T.System
  selectedExtensiveVariable : T.ExtensiveVariable
  selectedForce : T.Force
  selectedResponse : T.Response
  brownianForce : T.Force
  vacuumElectricForce : T.Force
  acousticPressureForce : T.Force
  selectedFrequency : T.Frequency
  selectedTemperature : T.Temperature
  unperturbedHamiltonian : T.Hamiltonian
  periodicPerturbation : T.Perturbation
  frictionValue : T.FrictionValue
  vacuumFieldValue : T.FieldValue
  volumePressureValue : T.PressureValue
  wallPressureValue : T.PressureValue
  vacuumEnergyDensityValue : T.EnergyDensityValue
  acousticThermodynamicValue : T.ThermodynamicValue

  reducedPlanckConstantValue : Real
  boltzmannConstantValue : Real
  frequencyRealValueAt : T.Frequency -> Real
  temperatureRealValueAt : T.Temperature -> Real
  meanSquareForceRealValueAt : T.System -> T.Force -> Real
  classicalMeanSquareForceRealValueAt : T.System -> T.Force -> Real
  generalizedNyquistFormulaReadout :
    GeneralizedNyquistFormulaReadout T.Frequency
  originalSpectralBalanceReadout : OriginalSpectralBalanceReadout
  originalThermalSpectralFamily : ThermalTransitionSpectrum.SpectralFamily T.Frequency
  originalBandResolution : ThermalTransitionSpectrum.BandResolution originalThermalSpectralFamily
  originalEnergyWindow : Set Real
  hamiltonianEnergyValue : T.Hamiltonian → originalThermalSpectralFamily.ensemble.State → Real
  coordinateMatrixElement : T.ExtensiveVariable → originalThermalSpectralFamily.ensemble.State →
    originalThermalSpectralFamily.ensemble.State → Complex
  drivingPeakAmplitudeAt : T.Perturbation -> T.System -> T.Frequency -> Real
  originalApplicationReadout : OriginalBrownianRadiationAcousticReadout
  originalTwoSystemCoherenceReadout : OriginalTwoSystemCoherenceReadout

  validity : ValidityContext T.System T.Regime
  selectedFrequencySector : T.Frequency → Prop
  highFrequencyAt : T.Frequency → Prop
  dissipationValueAt :
    T.System → T.Frequency → T.DissipationValue
  noiseValueAt :
    T.System → T.Force → T.Frequency → T.NoiseValue
  impedanceAt : T.System → T.Frequency → T.Impedance
  powerValueAt : T.System → T.Frequency → T.PowerValue

  equilibriumAt : T.System → T.Temperature → T.Regime → Prop
  extensiveThermodynamicParameterAt :
    T.ExtensiveVariable → T.System → T.Regime → Prop
  generalizedForceConjugateToExtensiveVariableAt :
    T.Force → T.ExtensiveVariable → T.System → Prop
  smallPeriodicPerturbationAt :
    T.Perturbation → T.System → T.Frequency → Prop
  perturbationCouplesForceAndResponse :
    T.Perturbation → T.Force → T.Response → T.System → Prop
  denselyDistributedEnergyLevelsAt :
    T.Hamiltonian → T.System → T.Regime → Prop
  transitionMatrixElementSumComputedAt :
    T.System → T.Perturbation → T.Frequency → Prop
  boltzmannWeightingAppliedAt :
    T.System → T.Temperature → Prop
  upwardDownwardTransitionWeightsRelatedAt :
    T.System → T.Temperature → T.Frequency → Prop
  powerDissipationQuadraticAt :
    T.PowerValue → T.Perturbation → T.System → T.Frequency → Prop
  impedanceDefinedFromForceResponseAt :
    T.Impedance → T.Force → T.Response → T.System → T.Frequency → Prop
  linearDissipativeAt : T.System → T.Regime → Prop

  noAppliedForceAt : T.System → T.Force → T.Regime → Prop
  generalizedForceFor : T.Force → T.System → Prop
  spontaneousEquilibriumFluctuationAt :
    T.System → T.Force → T.Regime → Prop
  equilibriumFluctuationMatrixSumComputedAt :
    T.System → T.Response → T.Frequency → Prop
  responseFluctuationConvertedToForceNoiseAt :
    T.System → T.Response → T.Force → T.Frequency → Prop

  electricalSpecializationRecoversNyquistAt :
    T.System → T.Frequency → Prop

  viscousDragPresentAt :
    T.System → T.FrictionValue → T.Regime → Prop
  frictionRepresentsDissipationAt :
    T.FrictionValue → T.System → T.Frequency → Prop
  brownianForceNoiseCalculatedAt :
    T.System → T.Force → T.Frequency → Prop
  classicalBrownianRelationRecoveredAt :
    T.System → T.Frequency → Prop
  classicalBrownianWhiteSpectrumValidAt :
    T.System → T.Frequency → Prop

  electricDipoleRadiatesAt : T.System → T.Regime → Prop
  dipoleRadiationResistanceCalculatedAt :
    T.System → T.Frequency → Prop
  vacuumElectricFieldFluctuationCalculatedAt :
    T.System → T.FieldValue → T.Frequency → Prop
  fieldNoiseRepresentsForceNoiseAt :
    T.FieldValue → T.System → T.Force → T.Frequency → Prop
  isotropicFieldEnergyDensityCalculatedAt :
    T.FieldValue → T.EnergyDensityValue → T.Frequency → Prop
  vacuumEnergyDensityContainsZeroPointAt :
    T.EnergyDensityValue → Prop
  vacuumEnergyDensityContainsPlanckTermAt :
    T.EnergyDensityValue → Prop

  acousticSphereRadiatesAt : T.System → T.Regime → Prop
  acousticRadiationImpedanceCalculatedAt :
    T.System → T.Frequency → Prop
  volumePressureFluctuationCalculatedAt :
    T.System → T.PressureValue → T.Frequency → Prop
  directAcousticModeCalculationAgreesAt :
    T.System → T.PressureValue → T.Frequency → Prop
  wallRadiationResistanceCalculatedAt :
    T.System → T.Frequency → Prop
  wallPressureFluctuationCalculatedAt :
    T.System → T.PressureValue → T.Frequency → Prop
  wallPressureIsTwiceVolumePressureAt :
    T.PressureValue → T.PressureValue → T.Frequency → Prop
  acousticPressureExpressedThermodynamicallyAt :
    T.PressureValue → T.ThermodynamicValue → T.Frequency → Prop

  sourceInitiallyIsolatedFromDissipativeSystem :
    T.System → T.System → Prop
  sourceHasInternalEnergy : T.System → Prop
  sourceIsSimpleDynamicalSystem : T.System → Prop
  sourceHasPeriodicInternalMotion : T.System → Prop
  sourceSystemInitiallyCoherentAt : T.System → Prop
  sourceProvidesPeriodicForceTo :
    T.System → T.System → T.Force → Prop
  sourceLaterCoupledToDissipativeSystem :
    T.System → T.System → Prop
  dissipativeEquilibriumFluctuationsActOnSource :
    T.System → T.System → Prop
  sourceCoherenceDestroyedByCoupling :
    T.System → T.System → Prop
  sourcePeriodicMotionDestroyedByCoupling :
    T.System → T.System → Prop
  sourceEnergyTransferredToDissipativeSystem :
    T.System → T.System → Prop
  sourceEnergyRandomizedToEquilibrium :
    T.System → T.Temperature → Prop
  dissipationInterpretedAsFluctuationInducedLossOfCoherence :
    T.System → T.System → Prop
  broadIrreversibleTheoryCompletedInPaper : Unit → Prop
  broadIrreversibleTheoryProposedForFutureWork : Unit → Prop

namespace GeneralizedNoiseFramework

variable {T : CallenWeltonTypes}

def dissipationRealValueAt (_framework : GeneralizedNoiseFramework T) (value : T.DissipationValue) : Real := value
def noiseRealValueAt (_framework : GeneralizedNoiseFramework T) (value : T.NoiseValue) : Real := value

def positiveFrequencyIntegral (framework : GeneralizedNoiseFramework T) (integrand : T.Frequency -> Real) : Real :=
  framework.generalizedNyquistFormulaReadout.positiveFrequencyIntegral integrand

def quantumNoiseFromDissipationAt (framework : GeneralizedNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) (resistance : T.DissipationValue) : T.NoiseValue :=
  (2 / Real.pi) * resistance * QuantumResponse.oscillatorEnergy
    (framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature)
    (framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency)

def classicalNoiseFromDissipationAt (framework : GeneralizedNoiseFramework T)
    (temperature : T.Temperature) (_frequency : T.Frequency) (resistance : T.DissipationValue) : T.NoiseValue :=
  (2 / Real.pi) * resistance * framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature

def highTemperatureOrLowFrequencyAt (framework : GeneralizedNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) : Prop :=
  0 ≤ framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance ∧
    framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency ≤
      2 * framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance *
        framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature

def originalImpedanceModulusSquared (framework : GeneralizedNoiseFramework T) : Real :=
  Complex.normSq (framework.impedanceAt framework.generalSystem framework.selectedFrequency)

def canonicalExperimentAt (framework : GeneralizedNoiseFramework T) (frequency : T.Frequency) :
    QuantumResponse.CanonicalExperiment where
  slice := framework.originalThermalSpectralFamily.sliceAt frequency
  reducedPlanck := framework.reducedPlanckConstantValue
  thermalScale := framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature
  drive := {
    impedance := framework.impedanceAt framework.generalSystem frequency
    peakAmplitude := framework.drivingPeakAmplitudeAt framework.periodicPerturbation framework.generalSystem frequency
    frequency := framework.frequencyRealValueAt frequency }

def originalThermalTransitionSlice (framework : GeneralizedNoiseFramework T) :
    ThermalTransitionSpectrum.TransitionSlice :=
  framework.originalThermalSpectralFamily.sliceAt framework.selectedFrequency

/-- Equations (2.1)-(2.3), (3.1), and (4.1)-(4.7) use the same H_0 and Q.
This ties the common spectral energy and both kernels to those physical data,
without assuming the later relation between resistance and force noise. -/
def OriginalFixedHamiltonianRepresentationAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.originalThermalSpectralFamily.ensemble.energy =
      framework.hamiltonianEnergyValue framework.unperturbedHamiltonian ∧
    framework.originalThermalSpectralFamily.firstOperator =
      framework.coordinateMatrixElement framework.selectedExtensiveVariable ∧
    framework.originalThermalSpectralFamily.secondOperator =
      framework.coordinateMatrixElement framework.selectedExtensiveVariable

/-- Equations (4.4)-(4.7) use a density per energy gap. Its reference
measure must reconstruct the same two state-pair sums and must not be
silently replaced by d-omega: the source's separate force-noise readout
retains the hbar Jacobian and the Q-dot squared-frequency factor. -/
def OriginalCanonicalBandRepresentationAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.originalBandResolution.ReconstructsCanonicalOn framework.originalEnergyWindow ∧
    framework.originalBandResolution.UsesEnergyGapReferenceOn framework.originalEnergyWindow ∧
    framework.originalBandResolution.energyGap =
      (fun frequency => framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency) ∧
    framework.originalEnergyWindow ⊆ Set.Ioi 0 ∧
    (∀ frequency, framework.selectedFrequencySector frequency ↔
      framework.originalBandResolution.energyGap frequency ∈ framework.originalEnergyWindow) ∧
    framework.originalThermalSpectralFamily.ThermalOn
      (fun frequency => framework.originalBandResolution.energyGap frequency ∈
        framework.originalEnergyWindow) framework.originalBandResolution.energyGap

/-- The response premise identifies a measured resistance with the real
impedance of the same driven canonical system. Its power correspondence is
the physical golden-rule/linear-response input, not the noise conclusion. -/
def dissipationValueRepresentsAt (framework : GeneralizedNoiseFramework T)
    (value : T.DissipationValue) (system : T.System) (frequency : T.Frequency) : Prop :=
  system = framework.generalSystem ∧
    value = (framework.impedanceAt system frequency).re ∧
    (framework.canonicalExperimentAt frequency).PhysicalAt ∧
    (framework.canonicalExperimentAt frequency).drive.peakAmplitude ≠ 0 ∧
    (framework.canonicalExperimentAt frequency).PowerCorrespondenceAt

def dissipationValueIsRealImpedancePartAt (_framework : GeneralizedNoiseFramework T)
    (value : T.DissipationValue) (impedance : T.Impedance)
    (_system : T.System) (_frequency : T.Frequency) : Prop := value = impedance.re

/-- Section III supplies the independent coordinate-fluctuation calculation:
the force readout uses the same impedance, the velocity square, and the
energy-to-angular-frequency Jacobian. It does not assume a noise/R ratio. -/
def noiseValueRepresentsAt (framework : GeneralizedNoiseFramework T)
    (value : T.NoiseValue) (system : T.System) (force : T.Force) (frequency : T.Frequency) : Prop :=
  system = framework.generalSystem ∧ force = framework.selectedForce ∧
    value = Complex.normSq (framework.impedanceAt system frequency) *
      framework.reducedPlanckConstantValue *
        ((framework.canonicalExperimentAt frequency).velocitySlice.forwardSpectrum +
          (framework.canonicalExperimentAt frequency).velocitySlice.backwardSpectrum).re

def positiveFrequencyMeanSquareForceSpectrumAt (framework : GeneralizedNoiseFramework T)
    (value : T.NoiseValue) (system : T.System) (force : T.Force) (frequency : T.Frequency) : Prop :=
  system = framework.generalSystem ∧ force = framework.selectedForce ∧
    0 < framework.frequencyRealValueAt frequency ∧ 0 ≤ value

def commonSpectralConstructIdentifiedAt (framework : GeneralizedNoiseFramework T)
    (system : T.System) (frequency : T.Frequency) : Prop :=
  system = framework.generalSystem ∧ framework.OriginalFixedHamiltonianRepresentationAt ∧
    framework.dissipationValueAt system frequency =
      Real.pi * framework.frequencyRealValueAt frequency *
        Complex.normSq (framework.impedanceAt system frequency) *
          (framework.originalThermalSpectralFamily.sliceAt frequency).commutatorSpectrum.re ∧
    framework.noiseValueAt system framework.selectedForce frequency =
      (framework.canonicalExperimentAt frequency).forceNoiseDensity

def oscillatorMeanEnergyFactorUsedAt (framework : GeneralizedNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) : Prop :=
  framework.generalizedNyquistFormulaReadout.oscillatorMeanEnergyValueAt frequency =
    QuantumResponse.oscillatorEnergy
      (framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature)
      (framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency)

def zeroPointContributionIncludedAt (framework : GeneralizedNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) : Prop :=
  0 < framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency / 2 ∧
    framework.generalizedNyquistFormulaReadout.oscillatorMeanEnergyValueAt frequency =
      framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency / 2 +
        framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency /
          (Real.exp ((framework.reducedPlanckConstantValue * framework.frequencyRealValueAt frequency) /
            (framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature)) - 1)

/--
The printed generalized-Nyquist readout is attached to the selected
temperature, frequency, dissipation, generalized-force noise, and
positive-frequency integral used by the paper's relation route.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  let readout := framework.generalizedNyquistFormulaReadout
  readout.selectedFrequency = framework.selectedFrequency /\
    readout.reducedPlanckConstantValue =
        framework.reducedPlanckConstantValue /\
      readout.boltzmannConstantValue =
          framework.boltzmannConstantValue /\
        readout.selectedTemperatureValue =
            framework.temperatureRealValueAt framework.selectedTemperature /\
          readout.frequencyValueAt = framework.frequencyRealValueAt /\
            readout.dissipationValueAt =
                (fun frequency =>
                  framework.dissipationRealValueAt
                    (framework.dissipationValueAt
                      framework.generalSystem frequency)) /\
              readout.positiveFrequencyNoiseSpectrumValueAt =
                  (fun frequency =>
                    framework.noiseRealValueAt
                      (framework.noiseValueAt framework.generalSystem
                        framework.selectedForce frequency)) /\
                readout.selectedMeanSquareForceValue =
                    framework.meanSquareForceRealValueAt
                      framework.generalSystem framework.selectedForce /\
                readout.selectedClassicalMeanSquareForceValue =
                      framework.classicalMeanSquareForceRealValueAt
                        framework.generalSystem framework.selectedForce /\
                    readout.highTemperatureOrLowFrequencyAt =
                        (fun frequency =>
                          framework.highTemperatureOrLowFrequencyAt
                            framework.selectedTemperature frequency) /\
                      readout.positiveFrequencyIntegral =
                        framework.positiveFrequencyIntegral

/-- The selected spectral data have the same physical readouts as the
integrated formula. This identification contains no response/noise equality. -/
def SelectedOriginalSpectralDataIdentificationAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
    framework.originalSpectralBalanceReadout.frequencyValue =
        framework.generalizedNyquistFormulaReadout.frequencyValueAt
          framework.generalizedNyquistFormulaReadout.selectedFrequency ∧
      framework.originalSpectralBalanceReadout.temperatureValue =
          framework.generalizedNyquistFormulaReadout.selectedTemperatureValue ∧
        framework.originalSpectralBalanceReadout.dissipativeResistanceValue =
            framework.generalizedNyquistFormulaReadout.dissipationValueAt
              framework.generalizedNyquistFormulaReadout.selectedFrequency ∧
          framework.originalSpectralBalanceReadout.oscillatorMeanEnergyValue =
              framework.generalizedNyquistFormulaReadout.oscillatorMeanEnergyValueAt
                framework.generalizedNyquistFormulaReadout.selectedFrequency ∧
            framework.originalSpectralBalanceReadout.quantumForceNoiseSpectrumValue =
              framework.generalizedNyquistFormulaReadout.positiveFrequencyNoiseSpectrumValueAt
                framework.generalizedNyquistFormulaReadout.selectedFrequency ∧
            framework.originalSpectralBalanceReadout.reducedPlanckConstantValue =
              framework.generalizedNyquistFormulaReadout.reducedPlanckConstantValue ∧
            framework.originalSpectralBalanceReadout.boltzmannConstantValue =
              framework.generalizedNyquistFormulaReadout.boltzmannConstantValue ∧
            framework.OriginalFixedHamiltonianRepresentationAt ∧
            framework.OriginalCanonicalBandRepresentationAt

/-- Canonical matrix data and oscillator/reference readouts precede the
comparison of absorbed power with spontaneous force fluctuations. -/
def SelectedOriginalSpectralReadoutInputsAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  (framework.originalSpectralBalanceReadout.HasCanonicalTransitionRepresentation
      framework.originalThermalTransitionSlice ∧
    framework.originalSpectralBalanceReadout.HasOriginalSeparateZeroPointAndPlanckContributions ∧
    framework.originalSpectralBalanceReadout.classicalThermalEnergyValue =
      framework.originalSpectralBalanceReadout.boltzmannConstantValue *
        framework.originalSpectralBalanceReadout.temperatureValue ∧
    framework.originalSpectralBalanceReadout.classicalForceNoiseSpectrumValue =
      (2 / Real.pi) * framework.originalSpectralBalanceReadout.dissipativeResistanceValue *
        framework.originalSpectralBalanceReadout.classicalThermalEnergyValue) ∧
    framework.SelectedOriginalSpectralDataIdentificationAt

/-- The exact quantum relation has no classical-regime restriction. The
selected classical comparison is retained only under its own small-gap
condition, independently of the full-band integral error estimate. -/
def SelectedOriginalSpectralBalanceAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  (framework.originalSpectralBalanceReadout.HasCanonicalTransitionRepresentation
        framework.originalThermalTransitionSlice ∧
    framework.originalSpectralBalanceReadout.HasOriginalSeparateZeroPointAndPlanckContributions ∧
    framework.originalSpectralBalanceReadout.HasOriginalMatrixElementReadouts
      framework.originalImpedanceModulusSquared ∧
    (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
      framework.originalSpectralBalanceReadout.frequencyValue <
        framework.originalSpectralBalanceReadout.classicalThermalEnergyValue ->
      framework.originalSpectralBalanceReadout.HasOriginalClassicalComparison)) ∧
    framework.SelectedOriginalSpectralDataIdentificationAt

/-- Selected value-level equations (4.8)-(4.11) and their distinct
Boltzmann/difference/sum source calculation. -/
def SelectedGeneralizedNyquistFormulaPackageAt
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    (framework.generalizedNyquistFormulaReadout.SourceFormulaAt /\
      framework.generalizedNyquistFormulaReadout.toSpectralReadout.AngularFrequencyRepresentationAt /\
      framework.generalizedNyquistFormulaReadout.toSpectralReadout.PhysicalAt /\
      (∀ frequency, 0 < framework.frequencyRealValueAt frequency ->
        framework.selectedFrequencySector frequency)) /\
      framework.SelectedOriginalSpectralBalanceAt

/--
Callen and Welton begin with an extensive thermodynamic coordinate and its
conjugate intensive generalized force. This is paper-local structure: the
shared noise-dissipation route needs only the resulting generalized force.
-/
def ThermodynamicForceCoordinateSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.extensiveThermodynamicParameterAt
      framework.selectedExtensiveVariable framework.generalSystem
        framework.equilibriumRegime ∧
    framework.generalizedForceConjugateToExtensiveVariableAt
      framework.selectedForce framework.selectedExtensiveVariable
        framework.generalSystem

def DissipationSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.validity.validAt
      framework.generalSystem framework.equilibriumRegime ∧
    framework.ThermodynamicForceCoordinateSetup ∧
      framework.smallPeriodicPerturbationAt
          framework.periodicPerturbation framework.generalSystem
            framework.selectedFrequency ∧
        framework.perturbationCouplesForceAndResponse
            framework.periodicPerturbation framework.selectedForce
              framework.selectedResponse framework.generalSystem ∧
          framework.denselyDistributedEnergyLevelsAt
              framework.unperturbedHamiltonian framework.generalSystem
                framework.equilibriumRegime ∧
            framework.selectedFrequencySector framework.selectedFrequency

theorem dissipation_setup_retains_extensive_coordinate_and_conjugate_force
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.DissipationSetup) :
    framework.ThermodynamicForceCoordinateSetup :=
  setup.2.1

def PerturbativeDissipationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.DissipationSetup →
    framework.transitionMatrixElementSumComputedAt
        framework.generalSystem framework.periodicPerturbation
          framework.selectedFrequency ∧
      framework.boltzmannWeightingAppliedAt
          framework.generalSystem framework.selectedTemperature ∧
        framework.upwardDownwardTransitionWeightsRelatedAt
            framework.generalSystem framework.selectedTemperature
              framework.selectedFrequency ∧
          framework.powerDissipationQuadraticAt
              (framework.powerValueAt
                framework.generalSystem framework.selectedFrequency)
              framework.periodicPerturbation framework.generalSystem
                framework.selectedFrequency ∧
            framework.impedanceDefinedFromForceResponseAt
                (framework.impedanceAt
                  framework.generalSystem framework.selectedFrequency)
                framework.selectedForce framework.selectedResponse
                  framework.generalSystem framework.selectedFrequency ∧
              framework.dissipationValueIsRealImpedancePartAt
                (framework.dissipationValueAt
                  framework.generalSystem framework.selectedFrequency)
                (framework.impedanceAt
                  framework.generalSystem framework.selectedFrequency)
                framework.generalSystem framework.selectedFrequency ∧
                framework.linearDissipativeAt
                  framework.generalSystem framework.equilibriumRegime ∧
                  ∀ frequency,
                    framework.selectedFrequencySector frequency →
                      framework.dissipationValueRepresentsAt
                        (framework.dissipationValueAt
                          framework.generalSystem frequency)
                        framework.generalSystem frequency

def EstablishedPerturbativeDissipation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.DissipationSetup ∧
    framework.transitionMatrixElementSumComputedAt
        framework.generalSystem framework.periodicPerturbation
          framework.selectedFrequency ∧
      framework.boltzmannWeightingAppliedAt
          framework.generalSystem framework.selectedTemperature ∧
        framework.upwardDownwardTransitionWeightsRelatedAt
            framework.generalSystem framework.selectedTemperature
              framework.selectedFrequency ∧
          framework.powerDissipationQuadraticAt
              (framework.powerValueAt
                framework.generalSystem framework.selectedFrequency)
              framework.periodicPerturbation framework.generalSystem
                framework.selectedFrequency ∧
            framework.impedanceDefinedFromForceResponseAt
                (framework.impedanceAt
                  framework.generalSystem framework.selectedFrequency)
                framework.selectedForce framework.selectedResponse
                  framework.generalSystem framework.selectedFrequency ∧
              framework.dissipationValueIsRealImpedancePartAt
                (framework.dissipationValueAt
                  framework.generalSystem framework.selectedFrequency)
                (framework.impedanceAt
                  framework.generalSystem framework.selectedFrequency)
                framework.generalSystem framework.selectedFrequency ∧
                framework.linearDissipativeAt
                  framework.generalSystem framework.equilibriumRegime ∧
                  ∀ frequency,
                    framework.selectedFrequencySector frequency →
                      framework.dissipationValueRepresentsAt
                        (framework.dissipationValueAt
                          framework.generalSystem frequency)
                        framework.generalSystem frequency

theorem quantum_transition_calculation_establishes_linear_dissipation
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.DissipationSetup)
    (calculation : framework.PerturbativeDissipationCalculation) :
    framework.EstablishedPerturbativeDissipation :=
  ⟨setup, calculation setup⟩

theorem established_dissipation_retains_extensive_coordinate_and_conjugate_force
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation) :
    framework.ThermodynamicForceCoordinateSetup :=
  dissipation.1.2.1

def EquilibriumFluctuationSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedPerturbativeDissipation ∧
    framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime ∧
      framework.noAppliedForceAt
          framework.generalSystem framework.selectedForce
            framework.equilibriumRegime ∧
        framework.generalizedForceFor
          framework.selectedForce framework.generalSystem

def EquilibriumFluctuationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EquilibriumFluctuationSetup →
    framework.spontaneousEquilibriumFluctuationAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime ∧
      framework.equilibriumFluctuationMatrixSumComputedAt
          framework.generalSystem framework.selectedResponse
            framework.selectedFrequency ∧
        framework.responseFluctuationConvertedToForceNoiseAt
            framework.generalSystem framework.selectedResponse
              framework.selectedForce framework.selectedFrequency ∧
          ∀ frequency,
            framework.selectedFrequencySector frequency →
              framework.noiseValueRepresentsAt
                (framework.noiseValueAt
                  framework.generalSystem framework.selectedForce frequency)
                framework.generalSystem framework.selectedForce frequency ∧
              framework.positiveFrequencyMeanSquareForceSpectrumAt
                (framework.noiseValueAt
                  framework.generalSystem framework.selectedForce frequency)
                framework.generalSystem framework.selectedForce frequency

def EstablishedEquilibriumFluctuation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EquilibriumFluctuationSetup ∧
    framework.spontaneousEquilibriumFluctuationAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime ∧
      framework.equilibriumFluctuationMatrixSumComputedAt
          framework.generalSystem framework.selectedResponse
            framework.selectedFrequency ∧
        framework.responseFluctuationConvertedToForceNoiseAt
            framework.generalSystem framework.selectedResponse
              framework.selectedForce framework.selectedFrequency ∧
          ∀ frequency,
            framework.selectedFrequencySector frequency →
              framework.noiseValueRepresentsAt
                (framework.noiseValueAt
                  framework.generalSystem framework.selectedForce frequency)
                framework.generalSystem framework.selectedForce frequency ∧
              framework.positiveFrequencyMeanSquareForceSpectrumAt
                (framework.noiseValueAt
                  framework.generalSystem framework.selectedForce frequency)
                framework.generalSystem framework.selectedForce frequency

theorem zero_force_matrix_sum_establishes_spontaneous_force_noise
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.EquilibriumFluctuationSetup)
    (calculation : framework.EquilibriumFluctuationCalculation) :
    framework.EstablishedEquilibriumFluctuation :=
  ⟨setup, calculation setup⟩

/-- Sections II-III are consumed as separate predecessors. The remaining
inputs identify actual measured spectra, their angular-frequency measure and
finite readout, and the oscillator energy expression. No finished FDT or
classical equality is supplied here. -/
def GeneralizedRelationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedPerturbativeDissipation ->
    framework.EstablishedEquilibriumFluctuation ->
      framework.FormulaReadoutRepresentsSelectedPhysicsAt ∧
      framework.generalizedNyquistFormulaReadout.ReadoutInputsAt ∧
      framework.generalizedNyquistFormulaReadout.toSpectralReadout.AngularFrequencyRepresentationAt ∧
      (∀ frequency, 0 < framework.frequencyRealValueAt frequency ->
        framework.selectedFrequencySector frequency) ∧
      framework.SelectedOriginalSpectralReadoutInputsAt ∧
      (∀ frequency, framework.selectedFrequencySector frequency ->
        framework.highTemperatureOrLowFrequencyAt framework.selectedTemperature frequency ->
          framework.electricalSpecializationRecoversNyquistAt framework.generalSystem frequency)

def EstablishedGeneralizedNoiseDissipation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedPerturbativeDissipation ∧
    framework.EstablishedEquilibriumFluctuation ∧
      (∀ frequency,
        framework.selectedFrequencySector frequency →
          framework.commonSpectralConstructIdentifiedAt
              framework.generalSystem frequency ∧
            framework.oscillatorMeanEnergyFactorUsedAt
                framework.selectedTemperature frequency ∧
              framework.zeroPointContributionIncludedAt
                  framework.selectedTemperature frequency ∧
                framework.noiseValueAt
                    framework.generalSystem framework.selectedForce frequency =
                  framework.quantumNoiseFromDissipationAt
                    framework.selectedTemperature frequency
                      (framework.dissipationValueAt
                        framework.generalSystem frequency)) ∧
        (∀ frequency,
          framework.selectedFrequencySector frequency →
            framework.highTemperatureOrLowFrequencyAt
                framework.selectedTemperature frequency →
              |framework.noiseValueAt
                  framework.generalSystem framework.selectedForce frequency -
                framework.classicalNoiseFromDissipationAt
                  framework.selectedTemperature frequency
                    (framework.dissipationValueAt
                      framework.generalSystem frequency)| ≤
                framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance *
                  framework.classicalNoiseFromDissipationAt
                    framework.selectedTemperature frequency
                      (framework.dissipationValueAt framework.generalSystem frequency) ∧
                framework.electricalSpecializationRecoversNyquistAt
                  framework.generalSystem frequency) ∧
          framework.SelectedGeneralizedNyquistFormulaPackageAt

theorem established_dissipation_supplies_canonical_response_inputs
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency) :
    framework.dissipationValueRepresentsAt
      (framework.dissipationValueAt framework.generalSystem frequency) framework.generalSystem frequency := by
  rcases dissipation with ⟨_setup, _matrix, _weights, _balance, _power, _impedance, _realPart, _linear, readouts⟩
  exact readouts frequency selected

theorem established_fluctuation_supplies_the_coordinate_noise_readout
    (framework : GeneralizedNoiseFramework T)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency) :
    framework.noiseValueAt framework.generalSystem framework.selectedForce frequency =
      (framework.canonicalExperimentAt frequency).forceNoiseDensity := by
  rcases fluctuation with ⟨setup, _spontaneous, _matrix, _conversion, readouts⟩
  have physical := (framework.established_dissipation_supplies_canonical_response_inputs
    setup.1 frequency selected).2.2.1
  rw [QuantumResponse.CanonicalExperiment.forceNoiseDensity,
    (framework.canonicalExperimentAt frequency).velocity_squares_and_the_energy_gap_jacobian_give_the_original_noise_prefactor
      physical]
  simpa only [canonicalExperimentAt, mul_assoc] using (readouts frequency selected).1.2.2

theorem separate_power_and_noise_readouts_derive_the_quantum_relation
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency) :
    framework.noiseValueAt framework.generalSystem framework.selectedForce frequency =
      framework.quantumNoiseFromDissipationAt framework.selectedTemperature frequency
        (framework.dissipationValueAt framework.generalSystem frequency) := by
  rcases framework.established_dissipation_supplies_canonical_response_inputs dissipation frequency selected with
    ⟨_system, resistance, physical, nonzero, correspondence⟩
  rw [framework.established_fluctuation_supplies_the_coordinate_noise_readout fluctuation frequency selected,
    quantumNoiseFromDissipationAt, resistance]
  exact (framework.canonicalExperimentAt frequency).the_original_matrix_prefactors_derive_quantum_force_noise
    physical nonzero correspondence

theorem canonical_dissipation_makes_the_measured_resistance_nonnegative
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency) :
    0 ≤ framework.dissipationValueAt framework.generalSystem frequency := by
  rcases framework.established_dissipation_supplies_canonical_response_inputs dissipation frequency selected with
    ⟨_system, resistance, physical, nonzero, correspondence⟩
  rw [resistance]
  exact (framework.canonicalExperimentAt frequency).canonical_absorption_is_passive_even_when_a_selected_matrix_element_vanishes
    physical nonzero correspondence

theorem the_oscillator_readout_retains_the_selected_energy_and_zero_point
    (framework : GeneralizedNoiseFramework T)
    (identification : framework.FormulaReadoutRepresentsSelectedPhysicsAt)
    (energy : framework.generalizedNyquistFormulaReadout.EquationFourNineOscillatorMeanEnergyAt)
    (frequency : T.Frequency)
    (physical : (framework.canonicalExperimentAt frequency).PhysicalAt) :
    framework.oscillatorMeanEnergyFactorUsedAt framework.selectedTemperature frequency ∧
      framework.zeroPointContributionIncludedAt framework.selectedTemperature frequency := by
  rcases identification with ⟨_selected, planck, boltzmann, temperature, frequencies, _rest⟩
  have positive : 0 < framework.generalizedNyquistFormulaReadout.frequencyValueAt frequency := by
    rw [frequencies]
    exact physical.2.2.1.1
  have expression := energy frequency positive
  rw [planck, boltzmann, temperature, frequencies] at expression
  refine ⟨expression, ?_, expression⟩
  exact div_pos (mul_pos physical.1 physical.2.2.1.1) (by norm_num)

theorem raw_source_readouts_and_canonical_power_derive_the_selected_spectral_balance
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (identification : framework.FormulaReadoutRepresentsSelectedPhysicsAt)
    (source : framework.SelectedOriginalSpectralReadoutInputsAt) :
    framework.SelectedOriginalSpectralBalanceAt := by
  have selected := dissipation.1.2.2.2.2.2
  rcases framework.established_dissipation_supplies_canonical_response_inputs
    dissipation framework.selectedFrequency selected with ⟨_system, resistance, physical, nonzero, correspondence⟩
  have noise := framework.established_fluctuation_supplies_the_coordinate_noise_readout
    fluctuation framework.selectedFrequency selected
  have response := (framework.canonicalExperimentAt framework.selectedFrequency).a_nonzero_drive_compares_quantum_absorption_with_actual_cycle_power
    physical nonzero correspondence
  have dataIdentification := source.2
  rcases source.1 with ⟨canonical, energy, classicalEnergy, classicalNoise⟩
  rcases source.2 with
    ⟨frequencySource, _temperatureSource, resistanceSource, _energySource, noiseSource,
      planckSource, _boltzmannSource, _fixed, _bands⟩
  rcases identification with
    ⟨selectedReadout, planck, _boltzmann, _temperature, frequencies, resistances, noises, _rest⟩
  rw [selectedReadout, frequencies] at frequencySource
  rw [selectedReadout, resistances] at resistanceSource
  rw [selectedReadout, noises] at noiseSource
  dsimp only [dissipationRealValueAt] at resistanceSource
  dsimp only [noiseRealValueAt] at noiseSource
  rw [planck] at planckSource
  refine ⟨⟨canonical, energy, ?_, ?_⟩, dataIdentification⟩
  · rcases canonical with
      ⟨_hbar, _k, _temperature, _frequency, _active, _beta, _upper, _lower, _ratio, difference, sum, _sumRatio⟩
    refine ⟨Complex.normSq_pos.mpr physical.2.2.1.2, ?_, ?_⟩
    · rw [resistanceSource, resistance, frequencySource, difference]
      exact response
    · rw [noiseSource, noise, planckSource, frequencySource, sum]
      dsimp [originalImpedanceModulusSquared, originalThermalTransitionSlice, canonicalExperimentAt,
        QuantumResponse.CanonicalExperiment.forceNoiseDensity, QuantumResponse.CanonicalExperiment.velocityNoiseDensity]
      ring
  · intro small
    have energyExpression :
        framework.originalSpectralBalanceReadout.oscillatorMeanEnergyValue =
          QuantumResponse.oscillatorEnergy
            (framework.originalSpectralBalanceReadout.boltzmannConstantValue *
              framework.originalSpectralBalanceReadout.temperatureValue)
            (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
              framework.originalSpectralBalanceReadout.frequencyValue) := by
      rw [energy.2.2.1, energy.1, energy.2.1]
      rfl
    have bound := QuantumResponse.the_exact_quantum_energy_has_a_controlled_classical_error
      _ _ (mul_pos canonical.2.1 canonical.2.2.1) (mul_pos canonical.1 canonical.2.2.2.1)
    rw [← energyExpression, ← classicalEnergy] at bound
    exact ⟨classicalEnergy, classicalNoise, small, by linarith⟩

theorem canonical_source_calculations_derive_the_actual_spectral_formula
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (identification : framework.FormulaReadoutRepresentsSelectedPhysicsAt)
    (inputs : framework.generalizedNyquistFormulaReadout.ReadoutInputsAt)
    (scope : ∀ frequency, 0 < framework.frequencyRealValueAt frequency ->
      framework.selectedFrequencySector frequency) :
    framework.generalizedNyquistFormulaReadout.SourceFormulaAt := by
  apply framework.generalizedNyquistFormulaReadout.the_calculated_spectrum_and_actual_readout_derive_equations_four_eight_through_four_eleven
    inputs
  intro frequency positive
  rcases identification with
    ⟨_selected, planck, boltzmann, temperature, frequencies, resistances, noises, _rest⟩
  rw [frequencies] at positive
  have relation := framework.separate_power_and_noise_readouts_derive_the_quantum_relation
    dissipation fluctuation frequency (scope frequency positive)
  simpa only [GeneralizedNyquistFormulaReadout.toSpectralReadout,
    QuantumResponse.SpectralReadout.quantumPrediction, QuantumResponse.SpectralReadout.energy,
    noises, resistances, noiseRealValueAt, dissipationRealValueAt, planck, boltzmann, temperature,
    frequencies, quantumNoiseFromDissipationAt] using relation

theorem a_selected_small_quantum_gap_controls_the_classical_spectral_error
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency)
    (regime : framework.highTemperatureOrLowFrequencyAt framework.selectedTemperature frequency) :
    |framework.noiseValueAt framework.generalSystem framework.selectedForce frequency -
      framework.classicalNoiseFromDissipationAt framework.selectedTemperature frequency
        (framework.dissipationValueAt framework.generalSystem frequency)| ≤
      framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance *
        framework.classicalNoiseFromDissipationAt framework.selectedTemperature frequency
          (framework.dissipationValueAt framework.generalSystem frequency) := by
  have physical := (framework.established_dissipation_supplies_canonical_response_inputs
    dissipation frequency selected).2.2.1
  have resistance := framework.canonical_dissipation_makes_the_measured_resistance_nonnegative
    dissipation frequency selected
  have energyBound := QuantumResponse.a_small_quantum_to_thermal_ratio_gives_a_relative_error_bound
    (framework.canonicalExperimentAt frequency).thermalScale (framework.canonicalExperimentAt frequency).gap
    framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance physical.2.1
    (mul_pos physical.1 physical.2.2.1.1)
    (by simpa only [QuantumResponse.CanonicalExperiment.gap, canonicalExperimentAt, mul_assoc] using regime.2)
  have factor : 0 ≤ (2 / Real.pi) * framework.dissipationValueAt framework.generalSystem frequency :=
    mul_nonneg (by positivity) resistance
  have scaled := mul_le_mul_of_nonneg_left energyBound factor
  rw [framework.separate_power_and_noise_readouts_derive_the_quantum_relation
    dissipation fluctuation frequency selected, quantumNoiseFromDissipationAt, classicalNoiseFromDissipationAt]
  have expression : (2 / Real.pi) * framework.dissipationValueAt framework.generalSystem frequency *
      framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature =
        (2 / Real.pi) * framework.dissipationValueAt framework.generalSystem frequency *
          (framework.canonicalExperimentAt frequency).thermalScale := by
    dsimp [canonicalExperimentAt]
    ring
  rw [expression, ← mul_sub, abs_mul, abs_of_nonneg factor]
  dsimp [canonicalExperimentAt, QuantumResponse.CanonicalExperiment.gap] at scaled ⊢
  nlinarith

theorem common_spectral_sums_establish_generalized_quantum_noise_relation
    (framework : GeneralizedNoiseFramework T)
    (dissipation : framework.EstablishedPerturbativeDissipation)
    (fluctuation : framework.EstablishedEquilibriumFluctuation)
    (calculation : framework.GeneralizedRelationCalculation) :
    framework.EstablishedGeneralizedNoiseDissipation := by
  rcases calculation dissipation fluctuation with
    ⟨identification, inputs, angularMeasure, scope, source, electrical⟩
  have fixed := source.2.2.2.2.2.2.2.2.1
  refine ⟨dissipation, fluctuation, ?_, ?_, ?_⟩
  · intro frequency selected
    rcases framework.established_dissipation_supplies_canonical_response_inputs dissipation frequency selected with
      ⟨_system, resistance, physical, nonzero, correspondence⟩
    have energy := framework.the_oscillator_readout_retains_the_selected_energy_and_zero_point
      identification inputs.2.2.2.2.1 frequency physical
    refine ⟨⟨rfl, fixed, ?_, framework.established_fluctuation_supplies_the_coordinate_noise_readout
      fluctuation frequency selected⟩, energy.1, energy.2,
      framework.separate_power_and_noise_readouts_derive_the_quantum_relation dissipation fluctuation frequency selected⟩
    rw [resistance]
    exact (framework.canonicalExperimentAt frequency).a_nonzero_drive_compares_quantum_absorption_with_actual_cycle_power
      physical nonzero correspondence
  · intro frequency selected regime
    exact ⟨framework.a_selected_small_quantum_gap_controls_the_classical_spectral_error
      dissipation fluctuation frequency selected regime, electrical frequency selected regime⟩
  · exact ⟨identification,
      ⟨framework.canonical_source_calculations_derive_the_actual_spectral_formula
        dissipation fluctuation identification inputs scope, angularMeasure, inputs.2.1, scope⟩,
      framework.raw_source_readouts_and_canonical_power_derive_the_selected_spectral_balance
        dissipation fluctuation identification source⟩

theorem generalized_relation_retains_selected_nyquist_formula_package
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.SelectedGeneralizedNyquistFormulaPackageAt :=
  generalized.2.2.2.2

theorem generalized_relation_retains_printed_equations_four_eight_through_four_eleven
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.generalizedNyquistFormulaReadout.SourceFormulaAt :=
  (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.1.1

theorem generalized_relation_exposes_the_actual_angular_frequency_integral
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (integrand : Real -> Real) :
    framework.positiveFrequencyIntegral (fun frequency =>
      integrand (framework.frequencyRealValueAt frequency)) =
        ∫ omega in Ioi 0, integrand omega := by
  have package := framework.generalized_relation_retains_selected_nyquist_formula_package generalized
  have angular := framework.generalizedNyquistFormulaReadout.toSpectralReadout.the_angular_reference_integrates_actual_positive_frequencies
    package.2.1.2.1 integrand
  have frequencies := package.1.2.2.2.2.1
  simpa only [positiveFrequencyIntegral, GeneralizedNyquistFormulaReadout.positiveFrequencyIntegral,
    GeneralizedNyquistFormulaReadout.toSpectralReadout, frequencies] using angular

theorem generalized_relation_retains_the_finite_energy_to_frequency_jacobian
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (spectrum : Real -> Real) (finite : IntegrableOn spectrum (Ioi 0) volume) :
    IntegrableOn (fun omega => spectrum (framework.reducedPlanckConstantValue * omega)) (Ioi 0) volume ∧
      (∫ gap in Ioi 0, spectrum gap) = framework.reducedPlanckConstantValue *
        ∫ omega in Ioi 0, spectrum (framework.reducedPlanckConstantValue * omega) := by
  have selected := generalized.1.1.2.2.2.2.2
  have physical := (framework.established_dissipation_supplies_canonical_response_inputs
    generalized.1 framework.selectedFrequency selected).2.2.1
  exact QuantumResponse.a_positive_energy_gap_change_has_the_actual_planck_jacobian
    framework.reducedPlanckConstantValue physical.1 spectrum finite

theorem generalized_relation_retains_the_controlled_integrated_classical_error
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (regime : framework.generalizedNyquistFormulaReadout.toSpectralReadout.ClassicalRegimeAt
      framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance) :
    |framework.meanSquareForceRealValueAt framework.generalSystem framework.selectedForce -
      framework.classicalMeanSquareForceRealValueAt framework.generalSystem framework.selectedForce| ≤
      framework.generalizedNyquistFormulaReadout.classicalRelativeTolerance *
        framework.classicalMeanSquareForceRealValueAt framework.generalSystem framework.selectedForce := by
  have package := framework.generalized_relation_retains_selected_nyquist_formula_package generalized
  have bound := package.2.1.1.2.2.2.1.2.2 regime
  rcases package.1 with ⟨_selected, _planck, _boltzmann, _temperature, _frequencies,
    _resistances, _noises, observedMean, referenceMean, _rest⟩
  simpa only [observedMean, referenceMean] using bound

/-- The actual relation route retains the original Boltzmann transition
ratio, distinct spectral sum and difference, zero point, and classical scope. -/
theorem generalized_relation_retains_original_detailed_balance_and_quantum_noise
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (classicalRegime : framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
      framework.originalSpectralBalanceReadout.frequencyValue <
        framework.originalSpectralBalanceReadout.classicalThermalEnergyValue) :
    framework.originalSpectralBalanceReadout
      |>.RetainsOriginalDetailedBalanceQuantumNoiseAndClassicalScope := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2.1
  exact framework.originalSpectralBalanceReadout
    |>.canonical_matrix_elements_and_classical_comparison_retain_original_scope
      framework.originalThermalTransitionSlice framework.originalImpedanceModulusSquared
      source.1 source.2.1 source.2.2.1 (source.2.2.2 classicalRegime)

theorem generalized_relation_retains_actual_canonical_transition_noise
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.originalThermalTransitionSlice.NonvacuousSelfAt
        (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
          framework.originalSpectralBalanceReadout.frequencyValue) ∧
      framework.originalSpectralBalanceReadout.quantumForceNoiseSpectrumValue =
        (2 / Real.pi) * framework.originalSpectralBalanceReadout.dissipativeResistanceValue *
          ThermalTransitionSpectrum.oscillatorEnergy
            framework.originalThermalTransitionSlice.ensemble.inverseTemperature
            (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
              framework.originalSpectralBalanceReadout.frequencyValue) := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2.1
  exact ⟨source.1.2.2.2.2.1,
    framework.originalSpectralBalanceReadout
      |>.original_matrix_element_readouts_derive_quantum_noise_relation
        framework.originalThermalTransitionSlice framework.originalImpedanceModulusSquared
        source.1 source.2.2.1⟩

theorem generalized_relation_retains_normalized_canonical_law
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    MeasureTheory.IsProbabilityMeasure framework.originalThermalTransitionSlice.ensemble.law := by
  have active :=
    (framework.generalized_relation_retains_actual_canonical_transition_noise generalized).1
  exact framework.originalThermalSpectralFamily.common_system_has_one_canonical_law
    framework.selectedFrequency
    (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
      framework.originalSpectralBalanceReadout.frequencyValue)
    (framework.originalThermalTransitionSlice.positive_self_noise_is_nonvacuous _ active)

/-- A corollary using the shared canonical kernel. The 1951 source still
uses its positive-frequency transition calculation, not a static or
imaginary-time derivation of the force-noise readout. -/
theorem positive_frequency_noise_retains_nonvacuous_canonical_response
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.originalThermalTransitionSlice.NonvacuousCanonicalResponseAt
        (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
          framework.originalSpectralBalanceReadout.frequencyValue) ∧
      framework.originalThermalTransitionSlice.canonicalResponseSpectrum =
        framework.originalThermalTransitionSlice.relaxationSpectrum
          (framework.originalSpectralBalanceReadout.reducedPlanckConstantValue *
            framework.originalSpectralBalanceReadout.frequencyValue) := by
  have selfNoise :=
    (framework.generalized_relation_retains_actual_canonical_transition_noise generalized).1
  have active := framework.originalThermalTransitionSlice.positive_self_noise_is_nonvacuous _ selfNoise
  exact ⟨framework.originalThermalTransitionSlice.actual_ordered_weight_gives_nonvacuous_canonical_response
      _ active.1 active.2.2,
    framework.originalThermalTransitionSlice.canonical_response_equals_relaxation_at_nonzero_gap
      _ active.1.2.2.1 active.2.1⟩

theorem generalized_relation_retains_one_hamiltonian_and_coordinate
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.OriginalFixedHamiltonianRepresentationAt := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2
  exact source.2.2.2.2.2.2.2.2.1

theorem generalized_relation_reconstructs_both_coordinate_spectral_measures
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.originalBandResolution.forwardSpectralMeasure framework.originalEnergyWindow =
        framework.originalThermalSpectralFamily.canonicalForwardSpectralMeasure
          framework.originalEnergyWindow ∧
      framework.originalBandResolution.backwardSpectralMeasure framework.originalEnergyWindow =
        framework.originalThermalSpectralFamily.canonicalBackwardSpectralMeasure
          framework.originalEnergyWindow := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2
  exact framework.originalBandResolution.reconstruction_identifies_full_spectral_measures
    framework.originalEnergyWindow source.2.2.2.2.2.2.2.2.2.1

/-- This is the full coordinate-transition sum in a positive energy band,
not the force-noise variance: the impedance and Q-dot conversion remain
separate calculations. The thermal factor stays inside the band integral. -/
theorem generalized_coordinate_band_has_the_full_transition_sum
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.originalEnergyWindow) :
    framework.originalThermalSpectralFamily.canonicalForwardBand band +
        framework.originalThermalSpectralFamily.canonicalBackwardBand band =
      2 * framework.originalBandResolution.weightedRelaxationBand band ∧
      framework.originalBandResolution.WeightedRelaxationIntegrableOn band := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2
  have bands := source.2.2.2.2.2.2.2.2.2
  have thermal : framework.originalThermalSpectralFamily.ThermalOn
      (fun frequency => framework.originalBandResolution.energyGap frequency ∈ band)
      framework.originalBandResolution.energyGap :=
    fun frequency selected => bands.2.2.2.2.2 frequency (included selected)
  have nonzero : ∀ gap ∈ band, gap ≠ 0 :=
    fun _ selected => ne_of_gt (bands.2.2.2.1 (included selected))
  have relation := framework.originalBandResolution.canonical_band_noise_is_weighted_resolved_relaxation
    framework.originalEnergyWindow band bands.1 measurableBand included thermal nonzero
  refine ⟨?_, framework.originalBandResolution.thermal_band_has_integrable_weighted_relaxation
    band (bands.1.2.2.2 band measurableBand included).1 thermal nonzero⟩
  linear_combination 2 * relation

theorem active_coordinate_band_has_nonzero_canonical_weight
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.originalEnergyWindow)
    (active : framework.originalBandResolution.forwardBand band ≠ 0) :
    framework.originalBandResolution.NonvacuousBandAt framework.originalEnergyWindow band ∧
      framework.originalThermalSpectralFamily.canonicalForwardBand band ≠ 0 := by
  have source := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2
  have thermal :=
    (framework.generalized_relation_retains_actual_canonical_transition_noise generalized).1.1
  have physical : framework.originalBandResolution.NonvacuousBandAt
      framework.originalEnergyWindow band :=
    ⟨source.2.2.2.2.2.2.2.2.2.1, thermal.1, thermal.2.1, measurableBand, included, active⟩
  exact ⟨physical, framework.originalBandResolution.nonvacuous_band_has_nonzero_canonical_weight
    framework.originalEnergyWindow band physical⟩

theorem generalized_noise_line_has_the_original_hamiltonian_time_phase
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) (time : Real) :
    let slice := framework.originalThermalTransitionSlice
    (fun transition => Complex.exp (-Complex.I *
        ((framework.originalSpectralBalanceReadout.frequencyValue * time : Real) : Complex)) *
      slice.orderedTwoTimeIntegrand
        framework.originalSpectralBalanceReadout.reducedPlanckConstantValue 0 time transition)
      =ᵐ[slice.transitionMeasure] slice.forwardIntegrand := by
  have representation := (framework.generalized_relation_retains_selected_nyquist_formula_package
    generalized).2.2.1.1
  exact framework.originalThermalTransitionSlice.negative_fourier_kernel_selects_the_energy_gap
    framework.originalSpectralBalanceReadout.reducedPlanckConstantValue
    framework.originalSpectralBalanceReadout.frequencyValue time
    (ne_of_gt representation.1) representation.2.2.2.2.1.1.2.2.1

def BrownianApplicationSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedGeneralizedNoiseDissipation ∧
    framework.validity.validAt
        framework.brownianSystem framework.equilibriumRegime ∧
      framework.equilibriumAt
          framework.brownianSystem framework.selectedTemperature
            framework.equilibriumRegime ∧
        framework.viscousDragPresentAt
          framework.brownianSystem framework.frictionValue
            framework.equilibriumRegime

def BrownianApplicationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.BrownianApplicationSetup →
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.frictionRepresentsDissipationAt
            framework.frictionValue framework.brownianSystem frequency ∧
          framework.brownianForceNoiseCalculatedAt
              framework.brownianSystem framework.brownianForce frequency ∧
            (framework.highTemperatureOrLowFrequencyAt
                framework.selectedTemperature frequency →
              framework.classicalBrownianRelationRecoveredAt
                framework.brownianSystem frequency) ∧
              (framework.highFrequencyAt frequency →
                ¬framework.classicalBrownianWhiteSpectrumValidAt
                  framework.brownianSystem frequency) ∧
                (framework.originalApplicationReadout
                  |>.HasOriginalNonwhiteBrownianNoise)

theorem viscous_drag_implies_qualified_brownian_force_noise
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.BrownianApplicationSetup)
    (calculation : framework.BrownianApplicationCalculation) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.brownianForceNoiseCalculatedAt
            framework.brownianSystem framework.brownianForce frequency ∧
          (framework.highTemperatureOrLowFrequencyAt
              framework.selectedTemperature frequency →
            framework.classicalBrownianRelationRecoveredAt
              framework.brownianSystem frequency) ∧
            (framework.highFrequencyAt frequency →
              ¬framework.classicalBrownianWhiteSpectrumValidAt
                framework.brownianSystem frequency) := by
  intro frequency inSector
  have result := calculation setup frequency inSector
  exact ⟨result.2.1, result.2.2.1, result.2.2.2.1⟩

theorem brownian_route_retains_original_friction_and_nonwhite_quantum_spectrum
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.BrownianApplicationSetup)
    (calculation : framework.BrownianApplicationCalculation)
    (frequency : T.Frequency)
    (inSector : framework.selectedFrequencySector frequency) :
    framework.originalApplicationReadout.HasOriginalNonwhiteBrownianNoise :=
  (calculation setup frequency inSector).2.2.2.2

def VacuumRadiationSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedGeneralizedNoiseDissipation ∧
    framework.validity.validAt
        framework.dipoleRadiationSystem framework.equilibriumRegime ∧
      framework.electricDipoleRadiatesAt
        framework.dipoleRadiationSystem framework.equilibriumRegime

def VacuumRadiationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.VacuumRadiationSetup →
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.dipoleRadiationResistanceCalculatedAt
            framework.dipoleRadiationSystem frequency ∧
          framework.vacuumElectricFieldFluctuationCalculatedAt
              framework.dipoleRadiationSystem
                framework.vacuumFieldValue frequency ∧
            framework.fieldNoiseRepresentsForceNoiseAt
                framework.vacuumFieldValue
                  framework.dipoleRadiationSystem
                    framework.vacuumElectricForce frequency ∧
              framework.isotropicFieldEnergyDensityCalculatedAt
                  framework.vacuumFieldValue
                    framework.vacuumEnergyDensityValue frequency ∧
                framework.vacuumEnergyDensityContainsZeroPointAt
                    framework.vacuumEnergyDensityValue ∧
                  framework.vacuumEnergyDensityContainsPlanckTermAt
                    framework.vacuumEnergyDensityValue ∧
                    (framework.originalApplicationReadout
                      |>.HasOriginalDipoleResistanceAndSplitVacuumDensity)

theorem radiation_resistance_yields_vacuum_field_and_planck_spectrum
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.VacuumRadiationSetup)
    (calculation : framework.VacuumRadiationCalculation) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.vacuumElectricFieldFluctuationCalculatedAt
            framework.dipoleRadiationSystem
              framework.vacuumFieldValue frequency ∧
          framework.isotropicFieldEnergyDensityCalculatedAt
              framework.vacuumFieldValue
                framework.vacuumEnergyDensityValue frequency ∧
            framework.vacuumEnergyDensityContainsZeroPointAt
                framework.vacuumEnergyDensityValue ∧
              framework.vacuumEnergyDensityContainsPlanckTermAt
                framework.vacuumEnergyDensityValue := by
  intro frequency inSector
  have result := calculation setup frequency inSector
  exact ⟨result.2.1, result.2.2.2.1,
    result.2.2.2.2.1, result.2.2.2.2.2.1⟩

theorem vacuum_route_retains_original_dipole_resistance_and_split_energy_density
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.VacuumRadiationSetup)
    (calculation : framework.VacuumRadiationCalculation)
    (frequency : T.Frequency)
    (inSector : framework.selectedFrequencySector frequency) :
    framework.originalApplicationReadout
      |>.HasOriginalDipoleResistanceAndSplitVacuumDensity :=
  (calculation setup frequency inSector).2.2.2.2.2.2

def AcousticApplicationSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedGeneralizedNoiseDissipation ∧
    framework.validity.validAt
        framework.acousticRadiationSystem framework.equilibriumRegime ∧
      framework.acousticSphereRadiatesAt
        framework.acousticRadiationSystem framework.equilibriumRegime

def AcousticApplicationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.AcousticApplicationSetup →
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.acousticRadiationImpedanceCalculatedAt
            framework.acousticRadiationSystem frequency ∧
          framework.volumePressureFluctuationCalculatedAt
              framework.acousticRadiationSystem
                framework.volumePressureValue frequency ∧
            framework.directAcousticModeCalculationAgreesAt
                framework.acousticRadiationSystem
                  framework.volumePressureValue frequency ∧
              framework.wallRadiationResistanceCalculatedAt
                  framework.acousticRadiationSystem frequency ∧
                framework.wallPressureFluctuationCalculatedAt
                    framework.acousticRadiationSystem
                      framework.wallPressureValue frequency ∧
                  framework.wallPressureIsTwiceVolumePressureAt
                      framework.wallPressureValue
                        framework.volumePressureValue frequency ∧
                    (framework.highFrequencyAt frequency →
                      framework.acousticPressureExpressedThermodynamicallyAt
                        framework.volumePressureValue
                          framework.acousticThermodynamicValue frequency) ∧
                      (framework.originalApplicationReadout
                        |>.HasOriginalVolumeWallNodeAndAdiabaticSound)

theorem acoustic_impedance_yields_volume_wall_and_thermodynamic_pressure_noise
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.AcousticApplicationSetup)
    (calculation : framework.AcousticApplicationCalculation) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.volumePressureFluctuationCalculatedAt
            framework.acousticRadiationSystem
              framework.volumePressureValue frequency ∧
          framework.directAcousticModeCalculationAgreesAt
              framework.acousticRadiationSystem
                framework.volumePressureValue frequency ∧
            framework.wallPressureFluctuationCalculatedAt
                framework.acousticRadiationSystem
                  framework.wallPressureValue frequency ∧
              framework.wallPressureIsTwiceVolumePressureAt
                  framework.wallPressureValue
                    framework.volumePressureValue frequency ∧
                (framework.highFrequencyAt frequency →
                  framework.acousticPressureExpressedThermodynamicallyAt
                    framework.volumePressureValue
                      framework.acousticThermodynamicValue frequency) := by
  intro frequency inSector
  have result := calculation setup frequency inSector
  exact ⟨result.2.1, result.2.2.1, result.2.2.2.2.1,
    result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩

theorem acoustic_route_retains_original_double_wall_noise_and_adiabatic_sound
    (framework : GeneralizedNoiseFramework T)
    (setup : framework.AcousticApplicationSetup)
    (calculation : framework.AcousticApplicationCalculation)
    (frequency : T.Frequency)
    (inSector : framework.selectedFrequencySector frequency) :
    framework.originalApplicationReadout
      |>.HasOriginalVolumeWallNodeAndAdiabaticSound :=
  (calculation setup frequency inSector).2.2.2.2.2.2.2

def CoherentPeriodicSourceSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.sourceInitiallyIsolatedFromDissipativeSystem
      framework.sourceSystem framework.generalSystem ∧
    framework.sourceHasInternalEnergy framework.sourceSystem ∧
      framework.sourceIsSimpleDynamicalSystem framework.sourceSystem ∧
        framework.sourceHasPeriodicInternalMotion framework.sourceSystem ∧
          framework.sourceSystemInitiallyCoherentAt framework.sourceSystem

def SourceDissipativeCouplingSetup
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.denselyDistributedEnergyLevelsAt
      framework.unperturbedHamiltonian framework.generalSystem
        framework.equilibriumRegime ∧
    framework.sourceProvidesPeriodicForceTo
        framework.sourceSystem framework.generalSystem framework.selectedForce ∧
      framework.sourceLaterCoupledToDissipativeSystem
        framework.sourceSystem framework.generalSystem

def CoherenceInterpretationCalculation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedGeneralizedNoiseDissipation →
    framework.CoherentPeriodicSourceSetup →
      framework.SourceDissipativeCouplingSetup →
        framework.dissipativeEquilibriumFluctuationsActOnSource
            framework.generalSystem framework.sourceSystem ∧
          framework.sourceCoherenceDestroyedByCoupling
              framework.sourceSystem framework.generalSystem ∧
            framework.sourcePeriodicMotionDestroyedByCoupling
                framework.sourceSystem framework.generalSystem ∧
              framework.sourceEnergyTransferredToDissipativeSystem
                  framework.sourceSystem framework.generalSystem ∧
                framework.sourceEnergyRandomizedToEquilibrium
                    framework.sourceSystem framework.selectedTemperature ∧
                  framework.dissipationInterpretedAsFluctuationInducedLossOfCoherence
                      framework.sourceSystem framework.generalSystem ∧
                    (framework.originalTwoSystemCoherenceReadout
                        |>.HasOriginalDistinctInitiallyCoherentSource) ∧
                      (framework.originalTwoSystemCoherenceReadout
                        |>.HasOriginalFluctuationBackreactionAndEnergyTransfer)

def EstablishedCoherenceInterpretation
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedGeneralizedNoiseDissipation ∧
    framework.CoherentPeriodicSourceSetup ∧
      framework.SourceDissipativeCouplingSetup ∧
        framework.dissipativeEquilibriumFluctuationsActOnSource
            framework.generalSystem framework.sourceSystem ∧
          framework.sourceCoherenceDestroyedByCoupling
              framework.sourceSystem framework.generalSystem ∧
            framework.sourcePeriodicMotionDestroyedByCoupling
                framework.sourceSystem framework.generalSystem ∧
              framework.sourceEnergyTransferredToDissipativeSystem
                  framework.sourceSystem framework.generalSystem ∧
                framework.sourceEnergyRandomizedToEquilibrium
                    framework.sourceSystem framework.selectedTemperature ∧
                  framework.dissipationInterpretedAsFluctuationInducedLossOfCoherence
                      framework.sourceSystem framework.generalSystem ∧
                    (framework.originalTwoSystemCoherenceReadout
                        |>.HasOriginalDistinctInitiallyCoherentSource) ∧
                      (framework.originalTwoSystemCoherenceReadout
                        |>.HasOriginalFluctuationBackreactionAndEnergyTransfer)

theorem coherent_periodic_source_coupling_establishes_fluctuation_backreaction_interpretation
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (coherent : framework.CoherentPeriodicSourceSetup)
    (coupled : framework.SourceDissipativeCouplingSetup)
    (calculation : framework.CoherenceInterpretationCalculation) :
    framework.EstablishedCoherenceInterpretation :=
  ⟨generalized, coherent, coupled, calculation generalized coherent coupled⟩

def FutureTheoryAssessment
    (framework : GeneralizedNoiseFramework T) : Prop :=
  ¬framework.broadIrreversibleTheoryCompletedInPaper () ∧
    framework.broadIrreversibleTheoryProposedForFutureWork () ∧
      (framework.originalTwoSystemCoherenceReadout
        |>.HasOriginalFutureRatherThanCompletedIrreversibilityProgram)

def CompleteInterpretationAndScope
    (framework : GeneralizedNoiseFramework T) : Prop :=
  framework.EstablishedCoherenceInterpretation ∧
    framework.FutureTheoryAssessment

theorem coherence_interpretation_does_not_complete_future_irreversibility_theory
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation)
    (coherent : framework.CoherentPeriodicSourceSetup)
    (coupled : framework.SourceDissipativeCouplingSetup)
    (calculation : framework.CoherenceInterpretationCalculation)
    (scope : framework.FutureTheoryAssessment) :
    framework.CompleteInterpretationAndScope :=
  ⟨framework.coherent_periodic_source_coupling_establishes_fluctuation_backreaction_interpretation
      generalized coherent coupled calculation, scope⟩

theorem complete_interpretation_retains_two_system_backreaction_and_open_scope
    (framework : GeneralizedNoiseFramework T)
    (result : framework.CompleteInterpretationAndScope) :
    framework.sourceInitiallyIsolatedFromDissipativeSystem
        framework.sourceSystem framework.generalSystem ∧
      framework.sourceHasInternalEnergy framework.sourceSystem ∧
        framework.sourceIsSimpleDynamicalSystem framework.sourceSystem ∧
          framework.sourceHasPeriodicInternalMotion framework.sourceSystem ∧
            framework.sourceSystemInitiallyCoherentAt framework.sourceSystem ∧
              framework.sourceProvidesPeriodicForceTo
                  framework.sourceSystem framework.generalSystem
                    framework.selectedForce ∧
                framework.sourceLaterCoupledToDissipativeSystem
                    framework.sourceSystem framework.generalSystem ∧
                  framework.denselyDistributedEnergyLevelsAt
                      framework.unperturbedHamiltonian framework.generalSystem
                        framework.equilibriumRegime ∧
                    framework.dissipativeEquilibriumFluctuationsActOnSource
                        framework.generalSystem framework.sourceSystem ∧
                      framework.sourceCoherenceDestroyedByCoupling
                          framework.sourceSystem framework.generalSystem ∧
                        framework.sourcePeriodicMotionDestroyedByCoupling
                            framework.sourceSystem framework.generalSystem ∧
                          framework.sourceEnergyTransferredToDissipativeSystem
                              framework.sourceSystem framework.generalSystem ∧
                            framework.sourceEnergyRandomizedToEquilibrium
                                framework.sourceSystem
                                  framework.selectedTemperature ∧
                              framework.dissipationInterpretedAsFluctuationInducedLossOfCoherence
                                  framework.sourceSystem framework.generalSystem ∧
                                ¬framework.broadIrreversibleTheoryCompletedInPaper () ∧
                                  framework.broadIrreversibleTheoryProposedForFutureWork () := by
  rcases result with ⟨established, scope⟩
  rcases established with
    ⟨_, coherent, coupled, fluctuations, coherenceLost,
      periodicMotionLost, energyTransferred, randomized, interpretation,
      _physicalSource, _physicalBackreaction⟩
  exact
    ⟨coherent.1, coherent.2.1, coherent.2.2.1,
      coherent.2.2.2.1, coherent.2.2.2.2, coupled.2.1, coupled.2.2,
      coupled.1, fluctuations, coherenceLost,
      periodicMotionLost, energyTransferred, randomized, interpretation,
      scope.1, scope.2.1⟩

theorem coherence_route_retains_original_two_system_transfer_and_open_program
    (framework : GeneralizedNoiseFramework T)
    (result : framework.CompleteInterpretationAndScope) :
    framework.originalTwoSystemCoherenceReadout
      |>.RetainsOriginalTwoSystemBackreactionAndOpenProgram := by
  rcases result.1 with
    ⟨_generalized, _coherent, _coupled, _fluctuations, _coherenceLost,
      _motionLost, _energyTransferred, _randomized, _interpretation,
      physicalSource, physicalBackreaction⟩
  exact ⟨physicalSource, physicalBackreaction, result.2.2.2⟩

def toEquilibriumNoiseDissipationContext
    (framework : GeneralizedNoiseFramework T) :
    EquilibriumNoiseDissipationContext
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.DissipationValue T.NoiseValue where
  validity := framework.validity
  selectedSystem := framework.generalSystem
  selectedRegime := framework.equilibriumRegime
  selectedTemperature := framework.selectedTemperature
  selectedForce := framework.selectedForce
  selectedFrequencySector := framework.selectedFrequencySector
  dissipationValueAt := framework.dissipationValueAt
  noiseValueAt := framework.noiseValueAt
  noisePredictedFromDissipationAt :=
    framework.quantumNoiseFromDissipationAt
  equilibriumAt := framework.equilibriumAt
  linearDissipativeAt := framework.linearDissipativeAt
  generalizedForceFor := framework.generalizedForceFor
  spontaneousEquilibriumFluctuationAt :=
    framework.spontaneousEquilibriumFluctuationAt
  dissipationValueRepresentsAt :=
    framework.dissipationValueRepresentsAt
  noiseValueRepresentsAt := framework.noiseValueRepresentsAt
  noiseValueConventionAt :=
    framework.positiveFrequencyMeanSquareForceSpectrumAt
  dissipationCalculation := fun _ =>
    framework.EstablishedPerturbativeDissipation
  equilibriumNoiseCalculation := fun _ =>
    framework.EstablishedEquilibriumFluctuation
  noiseDissipationRelationCalculation := fun _ =>
    framework.EstablishedGeneralizedNoiseDissipation

def equilibriumNoiseDissipationModel
    (framework : GeneralizedNoiseFramework T) :
    EquilibriumNoiseDissipationCalculationModel
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.DissipationValue T.NoiseValue :=
  framework.toEquilibriumNoiseDissipationContext.calculationModel

theorem equilibrium_noise_dissipation_model_retains_exact_paper_semantics
    (framework : GeneralizedNoiseFramework T) :
    framework.toEquilibriumNoiseDissipationContext
      |>.SelectedEquilibriumNoiseDissipationSemanticsAt
        framework.equilibriumNoiseDissipationModel :=
  rfl

/--
Callen and Welton's interpretation distinguishes the generalized quantum
spectral calculation from the perturbative theory using it and from the
zero-force equilibrium system whose spontaneous generalized-force noise is
represented.

Primary-source anchors: sections II-III for perturbative dissipation and
equilibrium fluctuations; section IV for their generalized relation.
-/
def toEquilibriumNoiseDissipationInterpretation
    (framework : GeneralizedNoiseFramework T) :
    EquilibriumNoiseDissipationInterpretation
      CallenWeltonNoiseTheory CallenWeltonNoiseWorld
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.DissipationValue T.NoiseValue where
  theoryUsesNoiseDissipationModel := fun theory calculation =>
    theory = .generalizedQuantumNoiseTheory ∧
      calculation = framework.equilibriumNoiseDissipationModel ∧
        framework.DissipationSetup ∧
          framework.equilibriumAt
              framework.generalSystem framework.selectedTemperature
                framework.equilibriumRegime ∧
            framework.noAppliedForceAt
                framework.generalSystem framework.selectedForce
                  framework.equilibriumRegime ∧
              framework.generalizedForceFor
                framework.selectedForce framework.generalSystem
  noiseDissipationModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedEquilibriumGeneralizedSystem ∧
        calculation = framework.equilibriumNoiseDissipationModel ∧
          framework.equilibriumAt
              framework.generalSystem framework.selectedTemperature
                framework.equilibriumRegime ∧
            framework.noAppliedForceAt
                framework.generalSystem framework.selectedForce
                  framework.equilibriumRegime ∧
              framework.generalizedForceFor
                  framework.selectedForce framework.generalSystem ∧
                framework.ThermodynamicForceCoordinateSetup ∧
                  framework.spontaneousEquilibriumFluctuationAt
                    framework.generalSystem framework.selectedForce
                      framework.equilibriumRegime
  theoryClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim

/--
Raw source premises for the Callen-Welton derivation. The two independently
calculated spectral sums and their comparison are retained as route contracts.
-/
def CallenWeltonNoiseDissipationDerivationObtains
    (framework : GeneralizedNoiseFramework T) :
    CallenWeltonNoiseDissipationDerivation → Prop
  | .transitionAndEquilibriumSpectralSums =>
      framework.DissipationSetup ∧
        framework.PerturbativeDissipationCalculation ∧
          framework.equilibriumAt
              framework.generalSystem framework.selectedTemperature
                framework.equilibriumRegime ∧
            framework.noAppliedForceAt
                framework.generalSystem framework.selectedForce
                  framework.equilibriumRegime ∧
              framework.generalizedForceFor
                  framework.selectedForce framework.generalSystem ∧
                framework.EquilibriumFluctuationCalculation ∧
                  framework.GeneralizedRelationCalculation

theorem callen_welton_inputs_make_shared_noise_dissipation_route_applicable
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt
        framework.equilibriumNoiseDissipationModel := by
  let context := framework.toEquilibriumNoiseDissipationContext
  rcases generalized with
    ⟨dissipation, fluctuation, quantumRelation, classicalLimit,
      formulaPackage⟩
  rcases dissipation with
    ⟨dissipationSetup, transitionSum, boltzmann, transitionWeights,
      quadraticPower, impedance, realPart, linear, dissipationReadout⟩
  rcases fluctuation with
    ⟨fluctuationSetup, spontaneous, fluctuationSum,
      responseToForce, noiseReadout⟩
  have equilibrium :
      framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime :=
    fluctuationSetup.2.1
  have force :
      framework.generalizedForceFor
        framework.selectedForce framework.generalSystem :=
    fluctuationSetup.2.2.2
  exact
    context.setup_calculations_and_bridges_make_route_applicable
    framework.equilibrium_noise_dissipation_model_retains_exact_paper_semantics
    ⟨dissipationSetup.1, equilibrium, linear, force, spontaneous,
      ⟨framework.selectedFrequency, dissipationSetup.2.2.2.2.2⟩⟩
    ⟨dissipationSetup, transitionSum, boltzmann, transitionWeights,
      quadraticPower, impedance, realPart, linear, dissipationReadout⟩
    ⟨fluctuationSetup, spontaneous, fluctuationSum,
      responseToForce, noiseReadout⟩
    ⟨⟨dissipationSetup, transitionSum, boltzmann, transitionWeights,
        quadraticPower, impedance, realPart, linear,
        dissipationReadout⟩,
      ⟨fluctuationSetup, spontaneous, fluctuationSum,
        responseToForce, noiseReadout⟩,
      quantumRelation, classicalLimit, formulaPackage⟩
    (fun supplied => supplied.2.2.2.2.2.2.2.2)
    (fun supplied frequency inSector =>
      (supplied.2.2.2.2 frequency inSector).1)
    (fun supplied frequency inSector =>
      (supplied.2.2.2.2 frequency inSector).2)
    (fun supplied frequency inSector =>
      (supplied.2.2.1 frequency inSector).2.2.2)

/-
Source: Physical Review 83 (1951), pp. 35-37, equations (2.15), (3.6),
and (4.8). The dissipation and zero-force fluctuation sums are calculated
separately before their common spectral construct is identified.
-/
theorem
    callen_welton_raw_source_inputs_make_shared_noise_dissipation_route_applicable
    (framework : GeneralizedNoiseFramework T)
    (dissipationSetup : framework.DissipationSetup)
    (dissipationCalculation : framework.PerturbativeDissipationCalculation)
    (equilibrium :
      framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime)
    (noAppliedForce :
      framework.noAppliedForceAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime)
    (force :
      framework.generalizedForceFor
        framework.selectedForce framework.generalSystem)
    (fluctuationCalculation : framework.EquilibriumFluctuationCalculation)
    (relationCalculation : framework.GeneralizedRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt framework.equilibriumNoiseDissipationModel := by
  have dissipation :=
    framework.quantum_transition_calculation_establishes_linear_dissipation
      dissipationSetup dissipationCalculation
  have fluctuationSetup : framework.EquilibriumFluctuationSetup :=
    ⟨dissipation, equilibrium, noAppliedForce, force⟩
  have fluctuation :=
    framework.zero_force_matrix_sum_establishes_spontaneous_force_noise
      fluctuationSetup fluctuationCalculation
  have generalized :=
    framework.common_spectral_sums_establish_generalized_quantum_noise_relation
      dissipation fluctuation relationCalculation
  exact
    framework.callen_welton_inputs_make_shared_noise_dissipation_route_applicable
      generalized

/--
Callen-Welton 1951, pp. 35-37: the perturbative dissipation calculation,
zero-force equilibrium fluctuation calculation, and common-spectral-sum
relation directly realize the shared structural explanation. The packaged
generalized relation is reconstructed from these source stages rather than
accepted as a theorem premise.
-/
theorem
    callen_welton_source_inputs_realize_structural_noise_dissipation_explanation
    (framework : GeneralizedNoiseFramework T)
    (dissipationSetup : framework.DissipationSetup)
    (dissipationCalculation : framework.PerturbativeDissipationCalculation)
    (equilibrium :
      framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime)
    (noAppliedForce :
      framework.noAppliedForceAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime)
    (force :
      framework.generalizedForceFor
        framework.selectedForce framework.generalSystem)
    (fluctuationCalculation : framework.EquilibriumFluctuationCalculation)
    (relationCalculation : framework.GeneralizedRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel := by
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.applicable_route_realizes_structural_noise_dissipation_explanation
        (framework
          |>.callen_welton_raw_source_inputs_make_shared_noise_dissipation_route_applicable
            dissipationSetup dissipationCalculation equilibrium noAppliedForce
              force fluctuationCalculation relationCalculation)

/--
Callen and Welton's raw spectral-sum route realizes a source-sensitive
structural explanation without consuming the packaged generalized relation.
-/
theorem
    callen_welton_source_inputs_realize_source_structural_noise_dissipation_explanation
    (framework : GeneralizedNoiseFramework T)
    (dissipationSetup : framework.DissipationSetup)
    (dissipationCalculation : framework.PerturbativeDissipationCalculation)
    (equilibrium :
      framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime)
    (noAppliedForce :
      framework.noAppliedForceAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime)
    (force :
      framework.generalizedForceFor
        framework.selectedForce framework.generalSystem)
    (fluctuationCalculation : framework.EquilibriumFluctuationCalculation)
    (relationCalculation : framework.GeneralizedRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectSourceStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel
          .transitionAndEquilibriumSpectralSums
            framework.CallenWeltonNoiseDissipationDerivationObtains := by
  have applicable :=
    framework
      |>.callen_welton_raw_source_inputs_make_shared_noise_dissipation_route_applicable
        dissipationSetup dissipationCalculation equilibrium noAppliedForce
          force fluctuationCalculation relationCalculation
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.source_derivation_and_applicable_route_realize_structural_noise_dissipation_explanation
        .transitionAndEquilibriumSpectralSums
          framework.CallenWeltonNoiseDissipationDerivationObtains
            ⟨dissipationSetup, dissipationCalculation, equilibrium,
              noAppliedForce, force, fluctuationCalculation,
              relationCalculation⟩ applicable

theorem callen_welton_relation_realizes_shared_noise_dissipation
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.EstablishedEquilibriumNoiseDissipationAt
        framework.equilibriumNoiseDissipationModel := by
  rcases generalized with
    ⟨dissipation, fluctuation, quantumRelation, classicalLimit,
      formulaPackage⟩
  rcases dissipation with
    ⟨dissipationSetup, transitionSum, boltzmann, transitionWeights,
      quadraticPower, impedance, realPart, linear, dissipationReadout⟩
  rcases fluctuation with
    ⟨fluctuationSetup, spontaneous, fluctuationSum,
      responseToForce, noiseReadout⟩
  have sharedSetup :
      framework.equilibriumNoiseDissipationModel.Setup :=
    ⟨dissipationSetup.1, fluctuationSetup.2.1, linear,
      fluctuationSetup.2.2.2, spontaneous,
      ⟨framework.selectedFrequency, dissipationSetup.2.2.2.2.2⟩⟩
  have dissipationResult : framework.EstablishedPerturbativeDissipation :=
    ⟨dissipationSetup, transitionSum, boltzmann, transitionWeights,
      quadraticPower, impedance, realPart, linear, dissipationReadout⟩
  have fluctuationResult : framework.EstablishedEquilibriumFluctuation :=
    ⟨fluctuationSetup, spontaneous, fluctuationSum,
      responseToForce, noiseReadout⟩
  have generalizedResult :
      framework.EstablishedGeneralizedNoiseDissipation :=
    ⟨dissipationResult, fluctuationResult, quantumRelation, classicalLimit,
      formulaPackage⟩
  exact
    ⟨framework
        |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
      sharedSetup,
      dissipationResult,
      fluctuationResult,
      generalizedResult,
      dissipationReadout,
      (fun frequency inSector =>
        (noiseReadout frequency inSector).1),
      (fun frequency inSector =>
        (noiseReadout frequency inSector).2),
      (fun frequency inSector =>
        (quantumRelation frequency inSector).2.2.2)⟩

/--
Callen and Welton's complete perturbative-dissipation, equilibrium-
fluctuation, convention, and quantum relation route structurally explains its
represented generalized-force noise relation. The projection preserves the
positive-frequency mean-square convention and is neither a causal nor an
experimental-observation claim.
-/
theorem
    callen_welton_relation_realizes_structural_noise_dissipation_explanation
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_realizes_structural_noise_dissipation_explanation
      (framework.callen_welton_relation_realizes_shared_noise_dissipation
        generalized)

/--
Callen-Welton 1951, p. 37, Eqs. (4.8)-(4.11): the represented spontaneous
generalized-force fluctuation is related to the dissipative resistance over
an inhabited positive-frequency sector. The selected mean-square convention
and quantum oscillator factor remain explicit paper-local semantics.
-/
theorem callen_welton_route_exhibits_nonvacuous_shared_noise_dissipation
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.equilibriumNoiseDissipationModel
      |>.NonvacuousEquilibriumNoiseDissipationAt :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exhibits_nonvacuous_frequency_resolved_route
      (framework.callen_welton_relation_realizes_shared_noise_dissipation
        generalized)

/--
The shared result retains Callen and Welton's positive-frequency mean-square
generalized-force spectrum. This convention is distinct from the zero-point
factor, which their paper separately includes in the quantum prediction.

Primary-source anchor: Physical Review p. 37, equations (4.8)-(4.9).
-/
theorem shared_relation_retains_positive_frequency_mean_square_force_spectrum
    (framework : GeneralizedNoiseFramework T)
    (established :
      framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          framework.equilibriumNoiseDissipationModel) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.positiveFrequencyMeanSquareForceSpectrumAt
          (framework.noiseValueAt
            framework.generalSystem framework.selectedForce frequency)
          framework.generalSystem framework.selectedForce frequency :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exposes_selected_noise_value_convention established

theorem callen_welton_inputs_establish_theory_model_grounding
    (framework : GeneralizedNoiseFramework T)
    (dissipationSetup : framework.DissipationSetup)
    (equilibrium :
      framework.equilibriumAt
        framework.generalSystem framework.selectedTemperature
          framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.generalSystem framework.equilibriumRegime)
    (noAppliedForce :
      framework.noAppliedForceAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime)
    (generalizedForce :
      framework.generalizedForceFor
        framework.selectedForce framework.generalSystem)
    (spontaneousFluctuation :
      framework.spontaneousEquilibriumFluctuationAt
        framework.generalSystem framework.selectedForce
          framework.equilibriumRegime) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundingAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .generalizedQuantumNoiseTheory
        .selectedEquilibriumGeneralizedSystem
        framework.equilibriumNoiseDissipationModel := by
  have theoryUse :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.theoryUsesNoiseDissipationModel
          .generalizedQuantumNoiseTheory
          framework.equilibriumNoiseDissipationModel :=
    ⟨rfl, rfl, dissipationSetup, equilibrium,
      noAppliedForce, generalizedForce⟩
  have represents :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.noiseDissipationModelRepresentsWorld
          framework.equilibriumNoiseDissipationModel
          .selectedEquilibriumGeneralizedSystem :=
    ⟨rfl, rfl, equilibrium, noAppliedForce,
      generalizedForce, dissipationSetup.2.1, spontaneousFluctuation⟩
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.theory_model_inputs_establish_grounding
        framework.toEquilibriumNoiseDissipationInterpretation
        .generalizedQuantumNoiseTheory
        .selectedEquilibriumGeneralizedSystem
        framework.equilibriumNoiseDissipationModel
        ⟨framework
            |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
          ⟨dissipationSetup.1, equilibrium, linear,
            generalizedForce, spontaneousFluctuation,
            ⟨framework.selectedFrequency, dissipationSetup.2.2.2.2.2⟩⟩⟩
        theoryUse represents
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem callen_welton_route_establishes_theory_model_grounded_noise_dissipation
    (framework : GeneralizedNoiseFramework T)
    (generalized : framework.EstablishedGeneralizedNoiseDissipation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .generalizedQuantumNoiseTheory
        .selectedEquilibriumGeneralizedSystem
        framework.equilibriumNoiseDissipationModel := by
  have established :=
    framework.callen_welton_relation_realizes_shared_noise_dissipation
      generalized
  have fluctuation := generalized.2.1
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.established_relation_and_grounding_establish_theory_model_grounded_relation
        framework.toEquilibriumNoiseDissipationInterpretation
        established
        (framework
          |>.callen_welton_inputs_establish_theory_model_grounding
            generalized.1.1
            fluctuation.1.2.1
            generalized.1.2.2.2.2.2.2.2.1
            fluctuation.1.2.2.1
            fluctuation.1.2.2.2
            fluctuation.2.1)

theorem grounded_callen_welton_relation_transfers_every_shared_claim
    (framework : GeneralizedNoiseFramework T)
    (grounded :
      framework.toEquilibriumNoiseDissipationContext
        |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
          framework.toEquilibriumNoiseDissipationInterpretation
          .generalizedQuantumNoiseTheory
          .selectedEquilibriumGeneralizedSystem
          framework.equilibriumNoiseDissipationModel) :
    ∀ claim : EquilibriumNoiseDissipationClaim,
      (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.theoryEntails
            (equilibriumNoiseDissipationTheoryAt
              CallenWeltonNoiseTheory.generalizedQuantumNoiseTheory
              framework.equilibriumNoiseDissipationModel)
            claim ()) ∧
        (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.trueIn
            (equilibriumNoiseDissipationWorldAt
              CallenWeltonNoiseWorld.selectedEquilibriumGeneralizedSystem
              framework.equilibriumNoiseDissipationModel)
            claim ()) :=
  framework.toEquilibriumNoiseDissipationContext
    |>.grounded_relation_transfers_all_claims_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedThermodynamicForceModel where
  selectedForceCount : Nat
  selectedExtensiveCoordinateCount : Nat
  generalizedForceValue : Real
  extensiveVariation : Real
  workIncrement : Real

def hasGeneralizedForceLabel
    (model : ReducedThermodynamicForceModel) : Prop :=
  0 < model.selectedForceCount

def hasExtensiveCoordinateConjugacy
    (model : ReducedThermodynamicForceModel) : Prop :=
  0 < model.selectedExtensiveCoordinateCount ∧
    model.workIncrement =
      model.generalizedForceValue * model.extensiveVariation

def forceWithoutExtensiveConjugacy :
    ReducedThermodynamicForceModel :=
  { selectedForceCount := 1
    selectedExtensiveCoordinateCount := 0
    generalizedForceValue := 1
    extensiveVariation := 1
    workIncrement := 0 }

/--
Calling an observable a generalized force does not recover the extensive
thermodynamic coordinate to which Callen and Welton make it conjugate.
-/
theorem generalized_force_label_does_not_supply_extensive_conjugacy :
    hasGeneralizedForceLabel forceWithoutExtensiveConjugacy ∧
      ¬hasExtensiveCoordinateConjugacy
        forceWithoutExtensiveConjugacy := by
  norm_num [hasGeneralizedForceLabel,
    hasExtensiveCoordinateConjugacy, forceWithoutExtensiveConjugacy]

open OriginalSpectralBalanceReadout
open OriginalBrownianRadiationAcousticReadout
open OriginalTwoSystemCoherenceReadout

noncomputable def positiveTemperatureWithoutDetailedBalance :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    detailedBalanceRatioValue := 3 / 4 }

theorem positive_temperature_does_not_fix_the_boltzmann_transition_ratio :
    0 < positiveTemperatureWithoutDetailedBalance.temperatureValue ∧
      ¬(positiveTemperatureWithoutDetailedBalance.detailedBalanceRatioValue =
        positiveTemperatureWithoutDetailedBalance.upwardTransitionWeightValue /
          positiveTemperatureWithoutDetailedBalance.downwardTransitionWeightValue) := by
  norm_num [positiveTemperatureWithoutDetailedBalance,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]

noncomputable def detailedBalanceWithoutDissipativeDifference :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    dissipativeSpectralDifferenceValue := 2 }

theorem detailed_balance_does_not_supply_the_dissipative_transition_difference :
    detailedBalanceWithoutDissipativeDifference.detailedBalanceRatioValue =
        detailedBalanceWithoutDissipativeDifference.upwardTransitionWeightValue /
          detailedBalanceWithoutDissipativeDifference.downwardTransitionWeightValue ∧
      ¬(detailedBalanceWithoutDissipativeDifference.dissipativeSpectralDifferenceValue =
        detailedBalanceWithoutDissipativeDifference.downwardTransitionWeightValue -
          detailedBalanceWithoutDissipativeDifference.upwardTransitionWeightValue) := by
  norm_num [detailedBalanceWithoutDissipativeDifference,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
  change ¬((2 : Real) = 1)
  norm_num

noncomputable def dissipativeDifferenceWithoutFluctuationSum :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    fluctuationSpectralSumValue := 4 }

theorem dissipative_transition_difference_does_not_supply_fluctuation_sum :
    dissipativeDifferenceWithoutFluctuationSum.dissipativeSpectralDifferenceValue =
        dissipativeDifferenceWithoutFluctuationSum.downwardTransitionWeightValue -
          dissipativeDifferenceWithoutFluctuationSum.upwardTransitionWeightValue ∧
      ¬(dissipativeDifferenceWithoutFluctuationSum.fluctuationSpectralSumValue =
        dissipativeDifferenceWithoutFluctuationSum.downwardTransitionWeightValue +
          dissipativeDifferenceWithoutFluctuationSum.upwardTransitionWeightValue) := by
  norm_num [dissipativeDifferenceWithoutFluctuationSum,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
  rfl

noncomputable def fluctuationSumWithoutDetailedBalance :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    detailedBalanceRatioValue := 1 / 3 }

theorem fluctuation_transition_sum_does_not_supply_boltzmann_detailed_balance :
    fluctuationSumWithoutDetailedBalance.fluctuationSpectralSumValue =
        fluctuationSumWithoutDetailedBalance.downwardTransitionWeightValue +
          fluctuationSumWithoutDetailedBalance.upwardTransitionWeightValue ∧
      ¬(fluctuationSumWithoutDetailedBalance.detailedBalanceRatioValue =
        fluctuationSumWithoutDetailedBalance.upwardTransitionWeightValue /
          fluctuationSumWithoutDetailedBalance.downwardTransitionWeightValue) := by
  norm_num [fluctuationSumWithoutDetailedBalance,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]

noncomputable def spectralSumsWithoutZeroPoint :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    zeroPointEnergyValue := 0 }

theorem correct_spectral_sums_do_not_supply_the_zero_point_energy :
    spectralSumsWithoutZeroPoint.fluctuationSpectralSumValue =
        spectralSumsWithoutZeroPoint.downwardTransitionWeightValue +
          spectralSumsWithoutZeroPoint.upwardTransitionWeightValue ∧
      ¬(0 < spectralSumsWithoutZeroPoint.zeroPointEnergyValue) := by
  norm_num [spectralSumsWithoutZeroPoint,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]

noncomputable def zeroPointWithoutPlanckOccupation :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    planckOccupationEnergyValue := 0 }

theorem positive_zero_point_energy_does_not_supply_the_planck_occupation_term :
    0 < zeroPointWithoutPlanckOccupation.zeroPointEnergyValue ∧
      ¬(0 < zeroPointWithoutPlanckOccupation.planckOccupationEnergyValue) := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [zeroPointWithoutPlanckOccupation,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit, logPositive]
  positivity

theorem positive_planck_occupation_does_not_supply_the_zero_point_term :
    0 < spectralSumsWithoutZeroPoint.planckOccupationEnergyValue ∧
      ¬(0 < spectralSumsWithoutZeroPoint.zeroPointEnergyValue) := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [spectralSumsWithoutZeroPoint,
    physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit, logPositive]

noncomputable def positiveResistanceWithoutQuantumNoise :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    quantumForceNoiseSpectrumValue := 0 }

theorem positive_resistance_does_not_supply_the_quantum_noise_spectrum :
    0 < positiveResistanceWithoutQuantumNoise.dissipativeResistanceValue ∧
      ¬(positiveResistanceWithoutQuantumNoise.quantumForceNoiseSpectrumValue =
        (2 / Real.pi) *
          positiveResistanceWithoutQuantumNoise.dissipativeResistanceValue *
            positiveResistanceWithoutQuantumNoise.oscillatorMeanEnergyValue) := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  constructor
  · exact Real.pi_pos
  · intro equation
    change
      (0 : Real) = (2 / Real.pi) * Real.pi *
        (3 * Real.log 2 / 2) at equation
    have predictedPositive :
        0 < (2 / Real.pi) * Real.pi * (3 * Real.log 2 / 2) := by
      positivity
    linarith

noncomputable def exactQuantumNoiseWithoutClassicalEquality :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    oscillatorMeanEnergyValue := 1 / 2
    quantumForceNoiseSpectrumValue := 1 }

theorem exact_quantum_noise_does_not_imply_the_classical_noise_value :
    exactQuantumNoiseWithoutClassicalEquality.quantumForceNoiseSpectrumValue =
        (2 / Real.pi) *
          exactQuantumNoiseWithoutClassicalEquality.dissipativeResistanceValue *
            exactQuantumNoiseWithoutClassicalEquality.oscillatorMeanEnergyValue ∧
      ¬(exactQuantumNoiseWithoutClassicalEquality.quantumForceNoiseSpectrumValue =
        exactQuantumNoiseWithoutClassicalEquality.classicalForceNoiseSpectrumValue) := by
  constructor
  · dsimp [exactQuantumNoiseWithoutClassicalEquality,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]
    field_simp [ne_of_gt Real.pi_pos]
  · norm_num [exactQuantumNoiseWithoutClassicalEquality,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]

noncomputable def classicalRegimeWithoutExactEquipartition :
    OriginalSpectralBalanceReadout :=
  { physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit with
    oscillatorMeanEnergyValue := 3 / 2 }

theorem low_frequency_regime_does_not_make_the_quantum_oscillator_exactly_classical :
    classicalRegimeWithoutExactEquipartition.reducedPlanckConstantValue *
          classicalRegimeWithoutExactEquipartition.frequencyValue <
        classicalRegimeWithoutExactEquipartition.classicalThermalEnergyValue ∧
      ¬(classicalRegimeWithoutExactEquipartition.oscillatorMeanEnergyValue =
        classicalRegimeWithoutExactEquipartition.classicalThermalEnergyValue) := by
  have logUpper : Real.log (2 : Real) < 1 := by
    have bound :=
      Real.log_lt_sub_one_of_pos (x := (2 : Real))
        (by norm_num) (by norm_num)
    linarith
  constructor
  · simpa [classicalRegimeWithoutExactEquipartition,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit] using logUpper
  · norm_num [classicalRegimeWithoutExactEquipartition,
      physicalOriginalBoltzmannQuantumNoiseAndClassicalLimit]

noncomputable def positiveFrictionWithoutBrownianNoise :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    lowBrownianNoiseValue := 0 }

theorem positive_friction_does_not_supply_the_brownian_force_spectrum :
    0 < positiveFrictionWithoutBrownianNoise.frictionValue ∧
      ¬(0 < positiveFrictionWithoutBrownianNoise.lowBrownianNoiseValue) := by
  norm_num [positiveFrictionWithoutBrownianNoise,
    physicalOriginalBrownianVacuumAndWallNoise]

theorem correct_low_frequency_brownian_noise_does_not_make_high_frequency_noise_white :
    physicalOriginalBrownianVacuumAndWallNoise.lowBrownianNoiseValue =
        (2 / Real.pi) * physicalOriginalBrownianVacuumAndWallNoise.frictionValue *
          physicalOriginalBrownianVacuumAndWallNoise.lowOscillatorEnergyValue ∧
      ¬(physicalOriginalBrownianVacuumAndWallNoise.highBrownianNoiseValue =
        physicalOriginalBrownianVacuumAndWallNoise.lowBrownianNoiseValue) := by
  have source :=
    original_brownian_nonwhite_dipole_planck_and_double_wall_noise_are_inhabited
  exact ⟨source.1.2.2.2.1, ne_of_gt source.1.2.2.2.2.2.2⟩

noncomputable def brownianNoiseWithoutDipoleResistance :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    dipoleRadiationResistanceValue := 0 }

theorem brownian_force_noise_does_not_supply_electric_dipole_radiation_resistance :
    0 < brownianNoiseWithoutDipoleResistance.lowBrownianNoiseValue ∧
      ¬(0 < brownianNoiseWithoutDipoleResistance.dipoleRadiationResistanceValue) := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  constructor
  · dsimp [brownianNoiseWithoutDipoleResistance,
      physicalOriginalBrownianVacuumAndWallNoise]
    positivity
  · norm_num [brownianNoiseWithoutDipoleResistance,
      physicalOriginalBrownianVacuumAndWallNoise]

noncomputable def dipoleResistanceWithoutElectricFieldVariance :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    electricFieldComponentVarianceValue := 0 }

theorem dipole_radiation_resistance_does_not_supply_electric_field_variance :
    0 < dipoleResistanceWithoutElectricFieldVariance.dipoleRadiationResistanceValue ∧
      ¬(0 < dipoleResistanceWithoutElectricFieldVariance.electricFieldComponentVarianceValue) := by
  norm_num [dipoleResistanceWithoutElectricFieldVariance,
    physicalOriginalBrownianVacuumAndWallNoise]

noncomputable def electricFieldVarianceWithoutIsotropicDensity :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    isotropicVacuumEnergyDensityValue := 2 }

theorem electric_field_variance_does_not_supply_the_isotropic_energy_density :
    0 < electricFieldVarianceWithoutIsotropicDensity.electricFieldComponentVarianceValue ∧
      ¬(electricFieldVarianceWithoutIsotropicDensity.isotropicVacuumEnergyDensityValue =
        3 * electricFieldVarianceWithoutIsotropicDensity.electricFieldComponentVarianceValue /
          (4 * Real.pi)) := by
  constructor
  · dsimp [electricFieldVarianceWithoutIsotropicDensity,
      physicalOriginalBrownianVacuumAndWallNoise]
    positivity
  · intro density
    dsimp [electricFieldVarianceWithoutIsotropicDensity,
      physicalOriginalBrownianVacuumAndWallNoise] at density
    field_simp [ne_of_gt Real.pi_pos] at density
    nlinarith [Real.pi_pos]

noncomputable def vacuumZeroPointWithoutPlanckDensity :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    vacuumPlanckDensityValue := 0 }

theorem vacuum_zero_point_density_does_not_supply_the_planck_density :
    0 < vacuumZeroPointWithoutPlanckDensity.vacuumZeroPointDensityValue ∧
      ¬(0 < vacuumZeroPointWithoutPlanckDensity.vacuumPlanckDensityValue) := by
  norm_num [vacuumZeroPointWithoutPlanckDensity,
    physicalOriginalBrownianVacuumAndWallNoise]

noncomputable def vacuumPlanckWithoutZeroPointDensity :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    vacuumZeroPointDensityValue := 0 }

theorem vacuum_planck_density_does_not_supply_the_zero_point_density :
    0 < vacuumPlanckWithoutZeroPointDensity.vacuumPlanckDensityValue ∧
      ¬(0 < vacuumPlanckWithoutZeroPointDensity.vacuumZeroPointDensityValue) := by
  norm_num [vacuumPlanckWithoutZeroPointDensity,
    physicalOriginalBrownianVacuumAndWallNoise]

noncomputable def volumePressureWithoutDoubleWallPressure :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    wallPressureVarianceValue := 3 / (2 * Real.pi ^ 2) }

theorem positive_volume_pressure_does_not_supply_the_doubled_wall_pressure :
    0 < volumePressureWithoutDoubleWallPressure.volumePressureVarianceValue ∧
      ¬(volumePressureWithoutDoubleWallPressure.wallPressureVarianceValue =
        2 * volumePressureWithoutDoubleWallPressure.volumePressureVarianceValue) := by
  have positive :
      0 < volumePressureWithoutDoubleWallPressure.volumePressureVarianceValue := by
    dsimp [volumePressureWithoutDoubleWallPressure,
      physicalOriginalBrownianVacuumAndWallNoise]
    positivity
  refine ⟨positive, ?_⟩
  intro doubled
  change
    3 / (2 * Real.pi ^ 2) = 2 * (3 / (2 * Real.pi ^ 2)) at doubled
  have : 3 / (2 * Real.pi ^ 2) = 0 := by linarith
  exact (ne_of_gt positive) this

noncomputable def doubledWallPressureWithoutVelocityNode :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    wallNormalVelocityValue := 1 }

theorem doubled_wall_pressure_does_not_supply_the_rigid_wall_velocity_node :
    doubledWallPressureWithoutVelocityNode.wallPressureVarianceValue =
        2 * doubledWallPressureWithoutVelocityNode.volumePressureVarianceValue ∧
      ¬(doubledWallPressureWithoutVelocityNode.wallNormalVelocityValue = 0) := by
  constructor
  · dsimp [doubledWallPressureWithoutVelocityNode,
      physicalOriginalBrownianVacuumAndWallNoise]
    field_simp [ne_of_gt Real.pi_pos]
  · norm_num [doubledWallPressureWithoutVelocityNode,
      physicalOriginalBrownianVacuumAndWallNoise]

noncomputable def rigidWallNodeWithoutAdiabaticSound :
    OriginalBrownianRadiationAcousticReadout :=
  { physicalOriginalBrownianVacuumAndWallNoise with
    soundSpeedValue := 3 }

theorem a_rigid_wall_velocity_node_does_not_supply_the_adiabatic_sound_formula :
    rigidWallNodeWithoutAdiabaticSound.wallNormalVelocityValue = 0 ∧
      ¬(rigidWallNodeWithoutAdiabaticSound.soundSpeedValue ^ 2 =
        rigidWallNodeWithoutAdiabaticSound.specificHeatPressureValue /
          (rigidWallNodeWithoutAdiabaticSound.gasDensityValue *
            rigidWallNodeWithoutAdiabaticSound.specificHeatVolumeValue *
              rigidWallNodeWithoutAdiabaticSound.isothermalCompressibilityValue)) := by
  constructor
  · rfl
  · intro contradiction
    change (3 : Real) ^ 2 = 4 / (2 * 1 * (1 / 2)) at contradiction
    norm_num at contradiction
    change (9 : Real) = 4 at contradiction
    norm_num at contradiction

def distinctSystemsWithoutInitialIsolation :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    initialCouplingValue := 1 }

theorem distinct_source_and_dissipative_systems_do_not_imply_initial_isolation :
    distinctSystemsWithoutInitialIsolation.sourceSystemIdentifierValue ≠
        distinctSystemsWithoutInitialIsolation.dissipativeSystemIdentifierValue ∧
      ¬(distinctSystemsWithoutInitialIsolation.initialCouplingValue = 0) := by
  norm_num [distinctSystemsWithoutInitialIsolation,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

def initialCoherenceWithoutLaterCoupling :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    laterCouplingValue := 0 }

theorem initial_source_coherence_does_not_supply_later_system_coupling :
    0 < initialCoherenceWithoutLaterCoupling.initialCoherenceValue ∧
      ¬(0 < initialCoherenceWithoutLaterCoupling.laterCouplingValue) := by
  norm_num [initialCoherenceWithoutLaterCoupling,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

def laterCouplingWithoutFluctuationBackreaction :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    fluctuationBackreactionValue := 0 }

theorem later_system_coupling_does_not_supply_equilibrium_fluctuation_backreaction :
    0 < laterCouplingWithoutFluctuationBackreaction.laterCouplingValue ∧
      ¬(0 < laterCouplingWithoutFluctuationBackreaction.fluctuationBackreactionValue) := by
  norm_num [laterCouplingWithoutFluctuationBackreaction,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

def fluctuationBackreactionWithoutCoherenceLoss :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    finalCoherenceValue := 1 }

theorem fluctuation_backreaction_does_not_by_itself_erase_source_coherence :
    0 < fluctuationBackreactionWithoutCoherenceLoss.fluctuationBackreactionValue ∧
      ¬(fluctuationBackreactionWithoutCoherenceLoss.finalCoherenceValue = 0) := by
  norm_num [fluctuationBackreactionWithoutCoherenceLoss,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

def coherenceLossWithoutConservedEnergyTransfer :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    transferredEnergyValue := 7 }

theorem loss_of_source_coherence_does_not_supply_the_energy_transfer_balance :
    coherenceLossWithoutConservedEnergyTransfer.finalCoherenceValue = 0 ∧
      ¬(coherenceLossWithoutConservedEnergyTransfer.initialSourceEnergyValue =
        coherenceLossWithoutConservedEnergyTransfer.finalThermalSourceEnergyValue +
          coherenceLossWithoutConservedEnergyTransfer.transferredEnergyValue) := by
  norm_num [coherenceLossWithoutConservedEnergyTransfer,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

def transferredEnergyWithoutThermalRemainder :
    OriginalTwoSystemCoherenceReadout :=
  { physicalOriginalDistinctSourceWithOpenIrreversibilityProgram with
    finalThermalSourceEnergyValue := 0 }

theorem transferred_source_energy_does_not_supply_a_positive_thermal_remainder :
    0 < transferredEnergyWithoutThermalRemainder.transferredEnergyValue ∧
      ¬(0 < transferredEnergyWithoutThermalRemainder.finalThermalSourceEnergyValue) := by
  norm_num [transferredEnergyWithoutThermalRemainder,
    physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

theorem a_proposed_future_irreversibility_program_is_not_a_completed_theory :
    0 <
        physicalOriginalDistinctSourceWithOpenIrreversibilityProgram.proposedFutureIrreversibilityTheoryCountValue ∧
      ¬(0 <
        physicalOriginalDistinctSourceWithOpenIrreversibilityProgram.completedGeneralIrreversibilityTheoryCountValue) := by
  norm_num [physicalOriginalDistinctSourceWithOpenIrreversibilityProgram]

end Countermodels

end GeneralizedNoiseFramework

end

end PhysicsLogic.Papers.CallenWelton1951
