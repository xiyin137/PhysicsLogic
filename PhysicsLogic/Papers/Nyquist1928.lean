import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import PhysicsLogic.Paradigm.OrderedLimits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Formal Logic of Nyquist 1928

This module parses *Thermal Agitation of Electric Charge in Conductors*. It
separates frequency-local thermal balance, the matched transmission-line mode
calculation, the classical voltage-noise law, extension to a general
impedance network, transfer to measured current noise, microscopic-carrier
scope, and the paper's qualified Planck-energy replacement.

The selective-filter deduction, finite standing-wave count, long-line limit,
Joule-power relation, and general-impedance extension are checked deductions.
Mode equipartition, equilibration/trapping correspondence, and physical
readout representations remain explicit inputs. The literal printed equation
(8) and the result of substituting equation (7) are distinct expressions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.Nyquist1928

noncomputable section

namespace ThermalCircuit

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

structure FrequencyBand where
  lower : Real
  width : Real

namespace FrequencyBand

def upper (band : FrequencyBand) : Real := band.lower + band.width
def carrier (band : FrequencyBand) : Set Real := Ioc band.lower band.upper
def PhysicalAt (band : FrequencyBand) : Prop := 0 ≤ band.lower ∧ 0 < band.width

theorem a_physical_band_contains_only_positive_frequencies
    (band : FrequencyBand) (physical : band.PhysicalAt) : band.carrier ⊆ Ioi 0 := by
  intro frequency member
  exact lt_of_le_of_lt physical.1 member.1

theorem a_positive_width_band_has_an_actual_frequency
    (band : FrequencyBand) (physical : band.PhysicalAt) : band.carrier.Nonempty := by
  refine ⟨band.upper, ?_, le_refl _⟩
  dsimp [FrequencyBand.upper]
  linarith [physical.2]

end FrequencyBand

/-- Power transmission and reflection, with no absorbed fraction. -/
structure LosslessFilter where
  transmission : Real -> Real
  reflection : Real -> Real

namespace LosslessFilter

def PhysicalAt (filter : LosslessFilter) : Prop :=
  ∀ frequency, 0 ≤ filter.transmission frequency ∧ 0 ≤ filter.reflection frequency ∧
    filter.transmission frequency + filter.reflection frequency = 1

/-- The selected interval is attenuated; reflected power is not absorbed. -/
def notch (band : Set Real) (strength : Real) : LosslessFilter := by
  classical
  exact {
    transmission := fun frequency => 1 - if frequency ∈ band then strength else 0
    reflection := fun frequency => if frequency ∈ band then strength else 0 }

theorem a_passive_notch_retains_transmitted_and_reflected_power
    (band : Set Real) (strength : Real) (nonnegative : 0 ≤ strength) (bounded : strength ≤ 1) :
    (notch band strength).PhysicalAt := by
  intro frequency
  by_cases member : frequency ∈ band
  · simp only [notch, if_pos member]
    exact ⟨sub_nonneg.mpr bounded, nonnegative, by ring⟩
  · simp [notch, member]

end LosslessFilter

/-- The two conductor noises use the same positive resistance. Integrability
is a separate condition; an unfiltered classical white spectrum is not finite total power. -/
structure EqualResistanceExchange where
  resistance : Real
  firstVoltageSpectrum : Real -> Real
  secondVoltageSpectrum : Real -> Real

namespace EqualResistanceExchange

def positiveFrequencyMeasure : Measure Real := volume.restrict (Ioi 0)

def firstPowerDensity (exchange : EqualResistanceExchange) (frequency : Real) : Real :=
  exchange.firstVoltageSpectrum frequency / (4 * exchange.resistance)

def secondPowerDensity (exchange : EqualResistanceExchange) (frequency : Real) : Real :=
  exchange.secondVoltageSpectrum frequency / (4 * exchange.resistance)

def netDensity (exchange : EqualResistanceExchange) (frequency : Real) : Real :=
  exchange.firstPowerDensity frequency - exchange.secondPowerDensity frequency

def PhysicalAt (exchange : EqualResistanceExchange) : Prop :=
  0 < exchange.resistance ∧
    (∀ frequency, 0 < frequency -> 0 ≤ exchange.firstVoltageSpectrum frequency ∧
      0 ≤ exchange.secondVoltageSpectrum frequency) ∧
    Integrable exchange.firstVoltageSpectrum positiveFrequencyMeasure ∧
    Integrable exchange.secondVoltageSpectrum positiveFrequencyMeasure

def firstTotalPower (exchange : EqualResistanceExchange) : Real :=
  ∫ frequency, exchange.firstPowerDensity frequency ∂positiveFrequencyMeasure

def secondTotalPower (exchange : EqualResistanceExchange) : Real :=
  ∫ frequency, exchange.secondPowerDensity frequency ∂positiveFrequencyMeasure

def netPower (exchange : EqualResistanceExchange) : Real :=
  ∫ frequency, exchange.netDensity frequency ∂positiveFrequencyMeasure

def bandNetPower (exchange : EqualResistanceExchange) (band : Set Real) : Real :=
  ∫ frequency in band, exchange.netDensity frequency ∂positiveFrequencyMeasure

def filteredNetPower (exchange : EqualResistanceExchange) (filter : LosslessFilter) : Real :=
  ∫ frequency, filter.transmission frequency * exchange.netDensity frequency ∂positiveFrequencyMeasure

def reflectedNetPower (exchange : EqualResistanceExchange) (filter : LosslessFilter) : Real :=
  ∫ frequency, filter.reflection frequency * exchange.netDensity frequency ∂positiveFrequencyMeasure

theorem physical_spectra_have_integrable_power_difference
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt) :
    Integrable exchange.netDensity positiveFrequencyMeasure :=
  (physical.2.2.1.div_const _).sub (physical.2.2.2.div_const _)

theorem the_actual_net_power_is_the_difference_of_transferred_powers
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt) :
    exchange.netPower = exchange.firstTotalPower - exchange.secondTotalPower :=
  integral_sub (physical.2.2.1.div_const _) (physical.2.2.2.div_const _)

theorem a_lossless_filter_retains_the_removed_power
    (exchange : EqualResistanceExchange) (filter : LosslessFilter)
    (lossless : filter.PhysicalAt)
    (transmitted : Integrable (fun frequency => filter.transmission frequency * exchange.netDensity frequency)
      positiveFrequencyMeasure)
    (reflected : Integrable (fun frequency => filter.reflection frequency * exchange.netDensity frequency)
      positiveFrequencyMeasure) :
    exchange.filteredNetPower filter + exchange.reflectedNetPower filter = exchange.netPower := by
  rw [filteredNetPower, reflectedNetPower, ← integral_add transmitted reflected]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro frequency
  change filter.transmission frequency * exchange.netDensity frequency +
    filter.reflection frequency * exchange.netDensity frequency = exchange.netDensity frequency
  rw [← add_mul, (lossless frequency).2.2, one_mul]

theorem notch_reflection_is_the_actual_attenuated_band_power
    (exchange : EqualResistanceExchange) (band : Set Real) (measurable : MeasurableSet band)
    (strength : Real) :
    exchange.reflectedNetPower (LosslessFilter.notch band strength) =
      strength * exchange.bandNetPower band := by
  unfold reflectedNetPower bandNetPower
  have integrand : (fun frequency =>
      (LosslessFilter.notch band strength).reflection frequency * exchange.netDensity frequency) =
      band.indicator (fun frequency => strength * exchange.netDensity frequency) := by
    funext frequency
    by_cases member : frequency ∈ band <;> simp [LosslessFilter.notch, member]
  rw [integrand, integral_indicator measurable]
  exact integral_const_mul strength _

theorem notch_transmitted_and_reflected_powers_are_integrable
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt)
    (band : Set Real) (measurable : MeasurableSet band) (strength : Real) :
    Integrable (fun frequency => (LosslessFilter.notch band strength).transmission frequency *
      exchange.netDensity frequency) positiveFrequencyMeasure ∧
    Integrable (fun frequency => (LosslessFilter.notch band strength).reflection frequency *
      exchange.netDensity frequency) positiveFrequencyMeasure := by
  have density := exchange.physical_spectra_have_integrable_power_difference physical
  have reflected : Integrable
      (band.indicator (fun frequency => strength * exchange.netDensity frequency))
      positiveFrequencyMeasure := (density.const_mul strength).indicator measurable
  have reflectedIdentity : (fun frequency =>
      (LosslessFilter.notch band strength).reflection frequency * exchange.netDensity frequency) =
      band.indicator (fun frequency => strength * exchange.netDensity frequency) := by
    funext frequency
    by_cases member : frequency ∈ band <;> simp [LosslessFilter.notch, member]
  rw [reflectedIdentity]
  refine ⟨?_, reflected⟩
  convert density.sub reflected using 1
  funext frequency
  by_cases member : frequency ∈ band <;> simp [LosslessFilter.notch, member, sub_mul]

/-- The two zero-net-power premises encode the thermodynamic restriction
before and after an admitted nondissipative filter; band balance is deduced. -/
theorem equilibrium_before_and_after_selective_attenuation_forces_band_balance
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt)
    (band : Set Real) (measurable : MeasurableSet band) (strength : Real)
    (positive : 0 < strength) (bounded : strength ≤ 1)
    (before : exchange.netPower = 0)
    (after : exchange.filteredNetPower (LosslessFilter.notch band strength) = 0) :
    exchange.bandNetPower band = 0 := by
  have domain := exchange.notch_transmitted_and_reflected_powers_are_integrable physical band measurable strength
  have balance := exchange.a_lossless_filter_retains_the_removed_power (LosslessFilter.notch band strength)
    (LosslessFilter.a_passive_notch_retains_transmitted_and_reflected_power band strength positive.le bounded)
    domain.1 domain.2
  rw [before, after, exchange.notch_reflection_is_the_actual_attenuated_band_power band measurable strength,
    zero_add] at balance
  exact (mul_eq_zero.mp balance).resolve_left positive.ne'

theorem no_net_power_for_all_admitted_notches_determines_the_spectrum_almost_everywhere
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt)
    (before : exchange.netPower = 0)
    (after : ∀ band, MeasurableSet band ->
      exchange.filteredNetPower (LosslessFilter.notch band (1 / 2)) = 0) :
    exchange.firstVoltageSpectrum =ᵐ[positiveFrequencyMeasure] exchange.secondVoltageSpectrum := by
  have density := exchange.physical_spectra_have_integrable_power_difference physical
  have zero := density.ae_eq_zero_of_forall_setIntegral_eq_zero (by
      intro band measurable _
      exact exchange.equilibrium_before_and_after_selective_attenuation_forces_band_balance
        physical band measurable (1 / 2) (by norm_num) (by norm_num) before (after band measurable))
  filter_upwards [zero] with frequency equal
  dsimp [netDensity, firstPowerDensity, secondPowerDensity] at equal
  have nonzero : 4 * exchange.resistance ≠ 0 := mul_ne_zero (by norm_num) physical.1.ne'
  apply (div_left_inj' nonzero).mp
  exact sub_eq_zero.mp equal

theorem balanced_band_power_identifies_the_two_actual_voltage_band_integrals
    (exchange : EqualResistanceExchange) (physical : exchange.PhysicalAt)
    (band : Set Real) (balance : exchange.bandNetPower band = 0) :
    (∫ frequency in band, exchange.firstVoltageSpectrum frequency ∂positiveFrequencyMeasure) =
      ∫ frequency in band, exchange.secondVoltageSpectrum frequency ∂positiveFrequencyMeasure := by
  have first := physical.2.2.1.restrict (s := band)
  have second := physical.2.2.2.restrict (s := band)
  change (∫ frequency in band,
    exchange.firstVoltageSpectrum frequency / (4 * exchange.resistance) -
      exchange.secondVoltageSpectrum frequency / (4 * exchange.resistance) ∂positiveFrequencyMeasure) = 0 at balance
  rw [integral_sub (first.div_const _) (second.div_const _), integral_div, integral_div] at balance
  exact (div_left_inj' (mul_ne_zero (by norm_num) physical.1.ne')).mp (sub_eq_zero.mp balance)

end EqualResistanceExchange

/-- Lossless distributed parameters determine propagation and impedance.
The family below varies length without changing those parameters. -/
structure TransmissionLine where
  length : Real
  inductancePerLength : Real
  capacitancePerLength : Real

namespace TransmissionLine

def PhysicalAt (line : TransmissionLine) : Prop :=
  0 < line.length ∧ 0 < line.inductancePerLength ∧ 0 < line.capacitancePerLength

def speed (line : TransmissionLine) : Real := 1 / Real.sqrt (line.inductancePerLength * line.capacitancePerLength)
def impedance (line : TransmissionLine) : Real := Real.sqrt (line.inductancePerLength / line.capacitancePerLength)
def transitTime (line : TransmissionLine) : Real := line.length / line.speed
def reflection (line : TransmissionLine) (termination : Real) : Real :=
  (termination - line.impedance) / (termination + line.impedance)

def modeFrequency (line : TransmissionLine) (index : Nat) : Real := index * line.speed / (2 * line.length)
def scaledFrequency (line : TransmissionLine) (frequency : Real) : Real := 2 * line.length * frequency / line.speed

def modes (line : TransmissionLine) (band : FrequencyBand) : Finset Nat :=
  Finset.Ioc (Nat.floor (line.scaledFrequency band.lower)) (Nat.floor (line.scaledFrequency band.upper))

def continuumCount (line : TransmissionLine) (band : FrequencyBand) : Real :=
  2 * line.length * band.width / line.speed

def countError (line : TransmissionLine) (band : FrequencyBand) : Real :=
  ((line.modes band).card : Real) - line.continuumCount band

def modeVoltageShape (line : TransmissionLine) (index : Nat) (position : Real) : Real :=
  Real.sin (index * Real.pi * position / line.length)

def extended (line : TransmissionLine) (scale : Nat) : TransmissionLine :=
  { line with length := ((scale : Real) + 1) * line.length }

theorem positive_line_parameters_give_positive_speed_impedance_and_transit_time
    (line : TransmissionLine) (physical : line.PhysicalAt) :
    0 < line.speed ∧ 0 < line.impedance ∧ 0 < line.transitTime := by
  have velocity : 0 < line.speed := one_div_pos.mpr (Real.sqrt_pos.2 (mul_pos physical.2.1 physical.2.2))
  exact ⟨velocity, Real.sqrt_pos.2 (div_pos physical.2.1 physical.2.2), div_pos physical.1 velocity⟩

theorem matching_and_shorting_have_different_reflection_conditions
    (line : TransmissionLine) (physical : line.PhysicalAt) :
    line.reflection line.impedance = 0 ∧ line.reflection 0 = -1 := by
  have nonzero := (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).2.1.ne'
  simp [reflection, nonzero]

theorem the_positive_modes_have_actual_end_nodes
    (line : TransmissionLine) (physical : line.PhysicalAt) (index : Nat) (positive : 0 < index) :
    0 < line.modeFrequency index ∧ line.modeVoltageShape index 0 = 0 ∧
      line.modeVoltageShape index line.length = 0 := by
  refine ⟨div_pos (mul_pos (by exact_mod_cast positive)
    (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).1)
    (mul_pos (by norm_num) physical.1), ?_⟩
  constructor
  · simp [modeVoltageShape]
  · unfold modeVoltageShape
    rw [mul_div_cancel_right₀ _ physical.1.ne']
    exact Real.sin_nat_mul_pi index

theorem the_mode_count_is_the_floor_difference
    (line : TransmissionLine) (band : FrequencyBand) :
    (line.modes band).card = Nat.floor (line.scaledFrequency band.upper) - Nat.floor (line.scaledFrequency band.lower) := by
  simp [modes]

theorem mode_membership_is_the_actual_frequency_window
    (line : TransmissionLine) (physical : line.PhysicalAt)
    (band : FrequencyBand) (window : band.PhysicalAt) (index : Nat) :
    index ∈ line.modes band ↔ line.modeFrequency index ∈ band.carrier := by
  have velocity := (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).1
  have lower : 0 ≤ line.scaledFrequency band.lower :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) physical.1.le) window.1) velocity.le
  have upper : 0 ≤ line.scaledFrequency band.upper :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) physical.1.le) (by dsimp [FrequencyBand.upper]; linarith [window.1, window.2])) velocity.le
  rw [modes, Finset.mem_Ioc, Nat.floor_lt lower, Nat.le_floor_iff upper]
  change (line.scaledFrequency band.lower < index ∧ (index : Real) ≤ line.scaledFrequency band.upper) ↔
    (band.lower < line.modeFrequency index ∧ line.modeFrequency index ≤ band.upper)
  unfold scaledFrequency modeFrequency
  rw [div_lt_iff₀ velocity, le_div_iff₀ velocity, lt_div_iff₀ (mul_pos (by norm_num) physical.1),
    div_le_iff₀ (mul_pos (by norm_num) physical.1)]
  constructor <;> rintro ⟨first, second⟩ <;> constructor <;> nlinarith

theorem the_actual_finite_mode_count_has_a_strict_endpoint_error
    (line : TransmissionLine) (physical : line.PhysicalAt)
    (band : FrequencyBand) (window : band.PhysicalAt) : |line.countError band| < 1 := by
  have velocity := (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).1
  have lower : 0 ≤ line.scaledFrequency band.lower :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) physical.1.le) window.1) velocity.le
  have ordered : line.scaledFrequency band.lower ≤ line.scaledFrequency band.upper := by
    apply div_le_div_of_nonneg_right _ velocity.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) physical.1.le)
    dsimp [FrequencyBand.upper]
    linarith [window.2]
  have upper := lower.trans ordered
  have countOrder := Nat.floor_mono ordered
  have firstLower := Nat.floor_le lower
  have firstUpper := Nat.lt_floor_add_one (line.scaledFrequency band.lower)
  have secondLower := Nat.floor_le upper
  have secondUpper := Nat.lt_floor_add_one (line.scaledFrequency band.upper)
  have width : line.scaledFrequency band.upper - line.scaledFrequency band.lower = line.continuumCount band := by
    unfold scaledFrequency continuumCount FrequencyBand.upper
    ring
  rw [countError, line.the_mode_count_is_the_floor_difference, Nat.cast_sub countOrder]
  rw [abs_lt]
  constructor <;> linarith

theorem length_extension_keeps_the_same_physical_propagation
    (line : TransmissionLine) (physical : line.PhysicalAt) (scale : Nat) :
    (line.extended scale).PhysicalAt ∧ (line.extended scale).speed = line.speed ∧
      (line.extended scale).impedance = line.impedance ∧
      (line.extended scale).transitTime = ((scale : Real) + 1) * line.transitTime := by
  refine ⟨⟨mul_pos (by positivity) physical.1, physical.2⟩, rfl, rfl, ?_⟩
  unfold extended transitTime
  dsimp [speed]
  ring

def finiteDirectionalPower (line : TransmissionLine) (band : FrequencyBand) (meanModeEnergy : Real) : Real :=
  (line.modes band).card * meanModeEnergy / (2 * line.transitTime)

theorem counting_both_directions_once_gives_the_bulk_power_and_endpoint_residual
    (line : TransmissionLine) (physical : line.PhysicalAt)
    (band : FrequencyBand) (meanModeEnergy : Real) :
    line.finiteDirectionalPower band meanModeEnergy =
      meanModeEnergy * band.width + line.countError band * meanModeEnergy / (2 * line.transitTime) := by
  have velocity := (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).1
  unfold finiteDirectionalPower countError continuumCount transitTime
  field_simp [velocity.ne', physical.1.ne']
  ring

theorem the_finite_length_power_error_has_the_actual_inverse_transit_bound
    (line : TransmissionLine) (physical : line.PhysicalAt)
    (band : FrequencyBand) (window : band.PhysicalAt) (meanModeEnergy : Real) (energy : 0 ≤ meanModeEnergy) :
    |line.finiteDirectionalPower band meanModeEnergy - meanModeEnergy * band.width| ≤
      meanModeEnergy / (2 * line.transitTime) := by
  rw [line.counting_both_directions_once_gives_the_bulk_power_and_endpoint_residual physical,
    add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg energy,
    abs_of_pos (mul_pos (by norm_num) (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).2.2)]
  apply div_le_div_of_nonneg_right _
    (mul_nonneg (by norm_num)
      (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).2.2.le)
  have countBound := (line.the_actual_finite_mode_count_has_a_strict_endpoint_error physical band window).le
  nlinarith

theorem inverse_transit_error_vanishes_in_the_actual_long_line_family
    (line : TransmissionLine) (physical : line.PhysicalAt) (energy : Real) :
    Tendsto (fun scale => energy / (2 * (line.extended scale).transitTime)) atTop (𝓝 0) := by
  have inverse : Tendsto (fun scale : Nat => 1 / ((scale : Real) + 1)) atTop (𝓝 (0 : Real)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  convert inverse.const_mul (energy / (2 * line.transitTime)) using 1
  · funext scale
    rw [(line.length_extension_keeps_the_same_physical_propagation physical scale).2.2.2]
    have transit := (line.positive_line_parameters_give_positive_speed_impedance_and_transit_time physical).2.2
    have scalePositive : (0 : Real) < (scale : Real) + 1 := by positivity
    field_simp [transit.ne', scalePositive.ne']
  · simp

theorem the_finite_mode_power_converges_to_the_continuum_band_power
    (line : TransmissionLine) (physical : line.PhysicalAt)
    (band : FrequencyBand) (window : band.PhysicalAt) (energy : Real) (nonnegative : 0 ≤ energy) :
    Tendsto (fun scale => (line.extended scale).finiteDirectionalPower band energy)
      atTop (𝓝 (energy * band.width)) := by
  have error : Tendsto (fun scale =>
      |(line.extended scale).finiteDirectionalPower band energy - energy * band.width|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) _
      (line.inverse_transit_error_vanishes_in_the_actual_long_line_family physical energy)
    intro scale
    exact (line.extended scale).the_finite_length_power_error_has_the_actual_inverse_transit_bound
      (line.length_extension_keeps_the_same_physical_propagation physical scale).1 band window energy nonnegative
  exact (tendsto_iff_norm_sub_tendsto_zero).2 (by simpa only [Real.norm_eq_abs] using error)

end TransmissionLine

/-- Magnetic and electric oscillator energies use the same probability law. -/
structure ModeStatistics where
  law : Measure (Real × Real)
  mass : Real
  frequency : Real

namespace ModeStatistics

def magneticEnergy (mode : ModeStatistics) (phase : Real × Real) : Real := phase.2 ^ 2 / (2 * mode.mass)
def electricEnergy (mode : ModeStatistics) (phase : Real × Real) : Real :=
  mode.mass * (2 * Real.pi * mode.frequency) ^ 2 * phase.1 ^ 2 / 2
def totalEnergy (mode : ModeStatistics) (phase : Real × Real) : Real :=
  mode.magneticEnergy phase + mode.electricEnergy phase
def meanEnergy (mode : ModeStatistics) : Real := ∫ phase, mode.totalEnergy phase ∂mode.law

def DomainAt (mode : ModeStatistics) : Prop :=
  0 < mode.mass ∧ 0 < mode.frequency ∧ IsProbabilityMeasure mode.law ∧
    Integrable mode.magneticEnergy mode.law ∧ Integrable mode.electricEnergy mode.law

def EquipartitionAt (mode : ModeStatistics) (boltzmann temperature : Real) : Prop :=
  mode.DomainAt ∧ 0 < boltzmann ∧ 0 < temperature ∧
    (∫ phase, mode.magneticEnergy phase ∂mode.law) = boltzmann * temperature / 2 ∧
    (∫ phase, mode.electricEnergy phase ∂mode.law) = boltzmann * temperature / 2

theorem electric_and_magnetic_equipartition_give_one_full_thermal_energy_per_mode
    (mode : ModeStatistics) (boltzmann temperature : Real)
    (equipartition : mode.EquipartitionAt boltzmann temperature) :
    mode.meanEnergy = boltzmann * temperature := by
  change (∫ phase, mode.magneticEnergy phase + mode.electricEnergy phase ∂mode.law) = _
  rw [integral_add equipartition.1.2.2.2.1 equipartition.1.2.2.2.2,
    equipartition.2.2.2.1, equipartition.2.2.2.2]
  ring

end ModeStatistics

/-- A band-limited zero-mean open-circuit voltage drives two equal resistors.
The law is an actual voltage distribution, not a supplied noise-law conclusion. -/
structure MatchedResistiveLoad where
  resistance : Real
  voltageLaw : Measure Real

namespace MatchedResistiveLoad

def PhysicalAt (load : MatchedResistiveLoad) : Prop :=
  0 < load.resistance ∧ IsProbabilityMeasure load.voltageLaw ∧
    Integrable (fun voltage : Real => voltage) load.voltageLaw ∧
    Integrable (fun voltage : Real => voltage ^ 2) load.voltageLaw ∧
    (∫ voltage, voltage ∂load.voltageLaw) = 0

def current (load : MatchedResistiveLoad) (voltage : Real) : Real := voltage / (2 * load.resistance)
def joulePower (load : MatchedResistiveLoad) (voltage : Real) : Real :=
  load.resistance * load.current voltage ^ 2
def voltageMeanSquare (load : MatchedResistiveLoad) : Real := ∫ voltage, voltage ^ 2 ∂load.voltageLaw
def transferredPower (load : MatchedResistiveLoad) : Real := ∫ voltage, load.joulePower voltage ∂load.voltageLaw

theorem the_two_series_resistances_give_the_actual_load_power
    (load : MatchedResistiveLoad) (physical : load.PhysicalAt) :
    load.transferredPower = load.voltageMeanSquare / (4 * load.resistance) := by
  have integrand : load.joulePower = fun voltage => voltage ^ 2 / (4 * load.resistance) := by
    funext voltage
    unfold joulePower current
    field_simp [physical.1.ne']
    ring
  rw [transferredPower, integrand, integral_div]
  rfl

theorem band_voltage_mean_square_is_nonnegative (load : MatchedResistiveLoad) :
    0 ≤ load.voltageMeanSquare := integral_nonneg (fun _ => sq_nonneg _)

end MatchedResistiveLoad

/-- The same line and resistance are used throughout the length extension.
Mode statistics may vary with mode number and line length. -/
structure ClassicalLineExperiment where
  line : TransmissionLine
  band : FrequencyBand
  load : MatchedResistiveLoad
  boltzmann : Real
  temperature : Real
  mode : Nat -> Nat -> ModeStatistics

namespace ClassicalLineExperiment

def PhysicalAt (experiment : ClassicalLineExperiment) : Prop :=
  experiment.line.PhysicalAt ∧ experiment.band.PhysicalAt ∧ experiment.load.PhysicalAt ∧
    experiment.load.resistance = experiment.line.impedance ∧
      0 < experiment.boltzmann ∧ 0 < experiment.temperature

def ModeThermalizationAt (experiment : ClassicalLineExperiment) : Prop :=
  ∀ scale index, index ∈ (experiment.line.extended scale).modes experiment.band ->
    (experiment.mode scale index).frequency = (experiment.line.extended scale).modeFrequency index ∧
      (experiment.mode scale index).EquipartitionAt experiment.boltzmann experiment.temperature

def trappedEnergy (experiment : ClassicalLineExperiment) (scale : Nat) : Real :=
  ∑ index ∈ (experiment.line.extended scale).modes experiment.band, (experiment.mode scale index).meanEnergy

def directionalPower (experiment : ClassicalLineExperiment) (scale : Nat) : Real :=
  experiment.trappedEnergy scale / (2 * (experiment.line.extended scale).transitTime)

/-- Equilibrating and then trapping the line identifies the source power up
to a vanishing long-line correction. This is a separate physical input;
no finite length is declared to have an exact continuum mode count. -/
def SourceCorrespondenceAt (experiment : ClassicalLineExperiment) : Prop :=
  Tendsto (fun scale => experiment.load.transferredPower - experiment.directionalPower scale)
    atTop (𝓝 0)

theorem equipartition_sums_the_actual_modes_without_counting_each_quadrature_twice
    (experiment : ClassicalLineExperiment) (thermal : experiment.ModeThermalizationAt) (scale : Nat) :
    experiment.trappedEnergy scale =
      ((experiment.line.extended scale).modes experiment.band).card *
        (experiment.boltzmann * experiment.temperature) := by
  unfold trappedEnergy
  calc
    _ = ∑ _index ∈ (experiment.line.extended scale).modes experiment.band,
        experiment.boltzmann * experiment.temperature := by
      apply Finset.sum_congr rfl
      intro index member
      exact (experiment.mode scale index).electric_and_magnetic_equipartition_give_one_full_thermal_energy_per_mode
        _ _ (thermal scale index member).2
    _ = _ := by simp

theorem thermalized_directional_power_is_the_actual_finite_mode_power
    (experiment : ClassicalLineExperiment) (thermal : experiment.ModeThermalizationAt) (scale : Nat) :
    experiment.directionalPower scale = (experiment.line.extended scale).finiteDirectionalPower
      experiment.band (experiment.boltzmann * experiment.temperature) := by
  rw [directionalPower, experiment.equipartition_sums_the_actual_modes_without_counting_each_quadrature_twice thermal]
  rfl

theorem thermalized_line_power_has_the_classical_long_line_limit
    (experiment : ClassicalLineExperiment) (physical : experiment.PhysicalAt)
    (thermal : experiment.ModeThermalizationAt) :
    Tendsto experiment.directionalPower atTop (𝓝 (experiment.boltzmann * experiment.temperature * experiment.band.width)) := by
  have finite := experiment.line.the_finite_mode_power_converges_to_the_continuum_band_power
    physical.1 experiment.band physical.2.1 (experiment.boltzmann * experiment.temperature)
    (mul_pos physical.2.2.2.2.1 physical.2.2.2.2.2).le
  simpa only [← experiment.thermalized_directional_power_is_the_actual_finite_mode_power thermal] using finite

theorem the_trapping_correspondence_identifies_the_measured_source_power
    (experiment : ClassicalLineExperiment) (physical : experiment.PhysicalAt)
    (thermal : experiment.ModeThermalizationAt) (correspondence : experiment.SourceCorrespondenceAt) :
    experiment.load.transferredPower = experiment.boltzmann * experiment.temperature * experiment.band.width := by
  have predicted := (tendsto_const_nhds (x := experiment.load.transferredPower)).sub
    (experiment.thermalized_line_power_has_the_classical_long_line_limit physical thermal)
  exact sub_eq_zero.mp (tendsto_nhds_unique predicted correspondence)

theorem equipartition_trapping_and_joule_heating_derive_equation_one
    (experiment : ClassicalLineExperiment) (physical : experiment.PhysicalAt)
    (thermal : experiment.ModeThermalizationAt) (correspondence : experiment.SourceCorrespondenceAt) :
    experiment.load.voltageMeanSquare =
      4 * experiment.load.resistance * experiment.boltzmann * experiment.temperature * experiment.band.width := by
  have power := experiment.the_trapping_correspondence_identifies_the_measured_source_power physical thermal correspondence
  rw [experiment.load.the_two_series_resistances_give_the_actual_load_power physical.2.2.1] at power
  have equality := (div_eq_iff (mul_ne_zero (by norm_num) physical.2.2.1.1.ne')).mp power
  rw [equality]
  ring

end ClassicalLineExperiment

/-- The real part dissipates power; the imaginary part remains in the common
circuit denominator. The two source spectra are separate measured data. -/
structure NetworkCoupling where
  referenceResistance : Real
  networkImpedance : Complex
  referenceVoltageDensity : Real
  networkVoltageDensity : Real

namespace NetworkCoupling

def denominator (coupling : NetworkCoupling) : Real :=
  (coupling.referenceResistance + coupling.networkImpedance.re) ^ 2 + coupling.networkImpedance.im ^ 2
def forwardPower (coupling : NetworkCoupling) : Real :=
  coupling.referenceVoltageDensity * coupling.networkImpedance.re / coupling.denominator
def backwardPower (coupling : NetworkCoupling) : Real :=
  coupling.networkVoltageDensity * coupling.referenceResistance / coupling.denominator
def PhysicalAt (coupling : NetworkCoupling) : Prop :=
  0 < coupling.referenceResistance ∧ 0 ≤ coupling.networkImpedance.re ∧
    0 ≤ coupling.referenceVoltageDensity ∧ 0 ≤ coupling.networkVoltageDensity
def BalancedAt (coupling : NetworkCoupling) : Prop := coupling.forwardPower = coupling.backwardPower

theorem passive_network_and_positive_reference_give_a_regular_circuit_denominator
    (coupling : NetworkCoupling) (physical : coupling.PhysicalAt) : 0 < coupling.denominator := by
  have positive : 0 < coupling.referenceResistance + coupling.networkImpedance.re := by
    linarith [physical.1, physical.2.1]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos positive) (sq_nonneg _)

theorem bidirectional_joule_power_balance_derives_the_real_impedance_noise_law
    (coupling : NetworkCoupling) (physical : coupling.PhysicalAt)
    (boltzmann temperature : Real) (balance : coupling.BalancedAt)
    (reference : coupling.referenceVoltageDensity = 4 * coupling.referenceResistance * boltzmann * temperature) :
    coupling.networkVoltageDensity = 4 * coupling.networkImpedance.re * boltzmann * temperature := by
  have regular := (coupling.passive_network_and_positive_reference_give_a_regular_circuit_denominator physical).ne'
  have powers := (div_left_inj' regular).mp balance
  rw [reference] at powers
  apply (mul_left_cancel₀ physical.1.ne')
  calc
    coupling.referenceResistance * coupling.networkVoltageDensity =
        coupling.networkVoltageDensity * coupling.referenceResistance := mul_comm _ _
    _ = 4 * coupling.referenceResistance * boltzmann * temperature * coupling.networkImpedance.re := powers.symm
    _ = _ := by ring

end NetworkCoupling

/-- Densities are one-sided, with ordinary input frequency and angular
transfer frequency. Integrability is required before interpreting a total. -/
structure CurrentNoiseSpectrum where
  boltzmann : Real
  temperature : Real
  resistance : Real -> Real
  admittance : Real -> Complex
  voltageDensity : Real -> Real
  ordinaryCurrentDensity : Real -> Real

namespace CurrentNoiseSpectrum

def angularCurrentDensity (spectrum : CurrentNoiseSpectrum) (omega : Real) : Real :=
  spectrum.ordinaryCurrentDensity (omega / (2 * Real.pi)) / (2 * Real.pi)
def responseWeight (spectrum : CurrentNoiseSpectrum) (omega : Real) : Real :=
  spectrum.resistance omega * Complex.normSq (spectrum.admittance omega)
def ClassicalSourceAt (spectrum : CurrentNoiseSpectrum) : Prop :=
  0 < spectrum.boltzmann ∧ 0 < spectrum.temperature ∧
    ∀ frequency, 0 < frequency ->
      0 ≤ spectrum.resistance (2 * Real.pi * frequency) ∧
        (Complex.normSq (spectrum.admittance (2 * Real.pi * frequency)) ≠ 0 -> spectrum.voltageDensity frequency =
          4 * spectrum.resistance (2 * Real.pi * frequency) * spectrum.boltzmann * spectrum.temperature
        )
def TransferAt (spectrum : CurrentNoiseSpectrum) : Prop :=
  ∀ frequency, 0 < frequency -> spectrum.ordinaryCurrentDensity frequency =
    spectrum.voltageDensity frequency * Complex.normSq (spectrum.admittance (2 * Real.pi * frequency))
def FiniteResponseAt (spectrum : CurrentNoiseSpectrum) : Prop :=
  Integrable spectrum.ordinaryCurrentDensity (volume.restrict (Ioi 0)) ∧
    Integrable spectrum.responseWeight (volume.restrict (Ioi 0))
def totalCurrentMeanSquare (spectrum : CurrentNoiseSpectrum) : Real :=
  ∫ frequency in Ioi 0, spectrum.ordinaryCurrentDensity frequency

theorem modulus_squared_transfer_and_frequency_jacobian_derive_equation_five
    (spectrum : CurrentNoiseSpectrum) (source : spectrum.ClassicalSourceAt)
    (transfer : spectrum.TransferAt) (omega : Real) (positive : 0 < omega) :
    spectrum.angularCurrentDensity omega =
      (2 / Real.pi) * spectrum.boltzmann * spectrum.temperature * spectrum.responseWeight omega := by
  have ordinary : 0 < omega / (2 * Real.pi) := div_pos positive (by positivity)
  have convertFrequency : 2 * Real.pi * (omega / (2 * Real.pi)) = omega := by
    field_simp
  rw [angularCurrentDensity, transfer _ ordinary, convertFrequency]
  by_cases zero : Complex.normSq (spectrum.admittance omega) = 0
  · simp [zero, responseWeight]
  · have passband : Complex.normSq (spectrum.admittance (2 * Real.pi * (omega / (2 * Real.pi)))) ≠ 0 := by
      simpa only [convertFrequency] using zero
    rw [(source.2.2 _ ordinary).2 passband, convertFrequency]
    unfold responseWeight
    field_simp
    ring

theorem the_angular_jacobian_preserves_the_actual_positive_frequency_integral
    (spectrum : CurrentNoiseSpectrum) :
    (∫ omega in Ioi 0, spectrum.angularCurrentDensity omega) = spectrum.totalCurrentMeanSquare := by
  unfold angularCurrentDensity totalCurrentMeanSquare
  rw [integral_div]
  have substitution := integral_comp_mul_right_Ioi spectrum.ordinaryCurrentDensity 0
    (show (0 : Real) < (2 * Real.pi)⁻¹ by positivity)
  simp only [zero_mul, inv_inv, smul_eq_mul] at substitution
  simp_rw [div_eq_mul_inv] at *
  rw [substitution]
  field_simp

theorem finite_linear_response_gives_equation_six_with_its_integrability_domain
    (spectrum : CurrentNoiseSpectrum) (source : spectrum.ClassicalSourceAt)
    (transfer : spectrum.TransferAt) (finite : spectrum.FiniteResponseAt) :
    spectrum.FiniteResponseAt ∧ spectrum.totalCurrentMeanSquare =
      (2 / Real.pi) * spectrum.boltzmann * spectrum.temperature *
        ∫ omega in Ioi 0, spectrum.responseWeight omega := by
  refine ⟨finite, ?_⟩
  rw [← spectrum.the_angular_jacobian_preserves_the_actual_positive_frequency_integral]
  have equality : (∫ omega in Ioi 0, spectrum.angularCurrentDensity omega) =
      ∫ omega in Ioi 0, (2 / Real.pi) * spectrum.boltzmann * spectrum.temperature * spectrum.responseWeight omega := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro omega positive
    exact spectrum.modulus_squared_transfer_and_frequency_jacobian_derive_equation_five source transfer omega positive
  rw [equality, integral_const_mul]

end CurrentNoiseSpectrum

namespace Countermodels

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

def twoPointLaw {State : Type} [MeasurableSpace State] (first second : State) : Measure State :=
  ENNReal.ofReal (1 / 2) • Measure.dirac first + ENNReal.ofReal (1 / 2) • Measure.dirac second

theorem the_two_point_law_is_normalized {State : Type} [MeasurableSpace State] (first second : State) :
    IsProbabilityMeasure (twoPointLaw first second) := by
  constructor
  simp only [twoPointLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem every_real_statistic_is_integrable_for_the_two_point_law
    {State : Type} [MeasurableSpace State] [MeasurableSingletonClass State]
    (first second : State) (statistic : State -> Real) : Integrable statistic (twoPointLaw first second) := by
  exact ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem the_two_point_expectation_is_computed_from_its_actual_masses
    {State : Type} [MeasurableSpace State] [MeasurableSingletonClass State]
    (first second : State) (statistic : State -> Real) :
    (∫ state, statistic state ∂twoPointLaw first second) = (statistic first + statistic second) / 2 := by
  unfold twoPointLaw
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac]
  norm_num
  ring

def unitLine : TransmissionLine := ⟨1, 1, 1⟩
def lowBand (width : Real) : FrequencyBand := ⟨0, width⟩

def unitBandSpectrum (lower height : Real) : Real -> Real :=
  (Ioc lower (lower + 1)).indicator (fun _ => height)

theorem a_nonnegative_unit_band_uses_the_actual_positive_frequency_measure
    (lower : Real) (nonnegative : 0 ≤ lower) :
    EqualResistanceExchange.positiveFrequencyMeasure.restrict (Ioc lower (lower + 1)) =
      volume.restrict (Ioc lower (lower + 1)) := by
  apply Measure.restrict_restrict_of_subset
  intro frequency member
  exact lt_of_le_of_lt nonnegative member.1

theorem a_finite_voltage_band_has_an_integrable_spectrum
    (lower height : Real) (nonnegative : 0 ≤ lower) :
    Integrable (unitBandSpectrum lower height) EqualResistanceExchange.positiveFrequencyMeasure := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  change Integrable (fun _ : Real => height)
    (EqualResistanceExchange.positiveFrequencyMeasure.restrict (Ioc lower (lower + 1)))
  rw [a_nonnegative_unit_band_uses_the_actual_positive_frequency_measure lower nonnegative]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem integrating_a_unit_voltage_band_recovers_its_actual_spectral_weight
    (lower height : Real) (nonnegative : 0 ≤ lower) :
    (∫ frequency, unitBandSpectrum lower height frequency ∂EqualResistanceExchange.positiveFrequencyMeasure) = height := by
  unfold unitBandSpectrum
  rw [integral_indicator measurableSet_Ioc,
    a_nonnegative_unit_band_uses_the_actual_positive_frequency_measure lower nonnegative]
  simp [integral_const, measureReal_def, Real.volume_Ioc]

/-- A finite-power control, not an equal-temperature equilibrium realization. -/
def equalTotalUnequalBands : EqualResistanceExchange where
  resistance := 1
  firstVoltageSpectrum := unitBandSpectrum 0 4
  secondVoltageSpectrum := unitBandSpectrum 1 4

theorem the_two_distinct_voltage_bands_have_positive_resistance_and_finite_power :
    equalTotalUnequalBands.PhysicalAt := by
  refine ⟨by norm_num [equalTotalUnequalBands], ?_,
    a_finite_voltage_band_has_an_integrable_spectrum 0 4 (by norm_num),
    a_finite_voltage_band_has_an_integrable_spectrum 1 4 (by norm_num)⟩
  intro frequency _
  constructor <;> apply indicator_nonneg <;> intro member <;> norm_num

theorem equal_total_transferred_power_does_not_establish_frequency_local_balance :
    equalTotalUnequalBands.PhysicalAt ∧ equalTotalUnequalBands.netPower = 0 ∧
      equalTotalUnequalBands.bandNetPower (Ioc 0 1) ≠ 0 := by
  have physical := the_two_distinct_voltage_bands_have_positive_resistance_and_finite_power
  have firstTotal : equalTotalUnequalBands.firstTotalPower = 1 := by
    change (∫ frequency, unitBandSpectrum 0 4 frequency / (4 * 1) ∂EqualResistanceExchange.positiveFrequencyMeasure) = 1
    rw [integral_div, integrating_a_unit_voltage_band_recovers_its_actual_spectral_weight 0 4 (by norm_num)]
    norm_num
  have secondTotal : equalTotalUnequalBands.secondTotalPower = 1 := by
    change (∫ frequency, unitBandSpectrum 1 4 frequency / (4 * 1) ∂EqualResistanceExchange.positiveFrequencyMeasure) = 1
    rw [integral_div, integrating_a_unit_voltage_band_recovers_its_actual_spectral_weight 1 4 (by norm_num)]
    norm_num
  refine ⟨physical, ?_, ?_⟩
  · rw [equalTotalUnequalBands.the_actual_net_power_is_the_difference_of_transferred_powers physical, firstTotal, secondTotal]
    norm_num
  · intro balanced
    have equality := equalTotalUnequalBands.balanced_band_power_identifies_the_two_actual_voltage_band_integrals
      physical (Ioc 0 1) balanced
    have firstIntegral : (∫ frequency in Ioc 0 1, unitBandSpectrum 0 4 frequency
        ∂EqualResistanceExchange.positiveFrequencyMeasure) = 4 := by
      rw [unitBandSpectrum, setIntegral_indicator measurableSet_Ioc]
      simp only [zero_add, Set.inter_self]
      have restriction : EqualResistanceExchange.positiveFrequencyMeasure.restrict (Ioc 0 1) =
          volume.restrict (Ioc 0 1) := by
        simpa only [zero_add] using a_nonnegative_unit_band_uses_the_actual_positive_frequency_measure 0 (by norm_num)
      rw [restriction]
      norm_num [integral_const, measureReal_def, Real.volume_Ioc]
    have secondIntegral : (∫ frequency in Ioc 0 1, unitBandSpectrum 1 4 frequency
        ∂EqualResistanceExchange.positiveFrequencyMeasure) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro frequency member
      have outside : frequency ∉ Ioc 1 (1 + 1 : Real) := by
        intro secondMember
        linarith [member.2, secondMember.1]
      simp [unitBandSpectrum, outside]
    change (∫ frequency in Ioc 0 1, unitBandSpectrum 0 4 frequency
      ∂EqualResistanceExchange.positiveFrequencyMeasure) =
      (∫ frequency in Ioc 0 1, unitBandSpectrum 1 4 frequency
        ∂EqualResistanceExchange.positiveFrequencyMeasure) at equality
    rw [firstIntegral, secondIntegral] at equality
    norm_num at equality

theorem selective_attenuation_detects_the_equal_total_but_unequal_band_exchange :
    (LosslessFilter.notch (Ioc 0 1) (1 / 2)).PhysicalAt ∧
      equalTotalUnequalBands.filteredNetPower (LosslessFilter.notch (Ioc 0 1) (1 / 2)) ≠ 0 := by
  refine ⟨LosslessFilter.a_passive_notch_retains_transmitted_and_reflected_power _ _ (by norm_num) (by norm_num), ?_⟩
  intro after
  exact equal_total_transferred_power_does_not_establish_frequency_local_balance.2.2
    (equalTotalUnequalBands.equilibrium_before_and_after_selective_attenuation_forces_band_balance
      equal_total_transferred_power_does_not_establish_frequency_local_balance.1 _ measurableSet_Ioc (1 / 2)
      (by norm_num) (by norm_num) equal_total_transferred_power_does_not_establish_frequency_local_balance.2.1 after)

/-- A pointwise change on a null set is not a spectral atom. It changes the
representative but no voltage-band integral. -/
def pointChangedSpectrum : EqualResistanceExchange where
  resistance := 1
  firstVoltageSpectrum := fun _ => 0
  secondVoltageSpectrum := fun frequency => if frequency = 1 then 1 else 0

theorem the_point_changed_density_is_zero_almost_everywhere :
    pointChangedSpectrum.secondVoltageSpectrum =ᵐ[EqualResistanceExchange.positiveFrequencyMeasure] fun _ => 0 := by
  letI : NoAtoms EqualResistanceExchange.positiveFrequencyMeasure := by
    unfold EqualResistanceExchange.positiveFrequencyMeasure
    infer_instance
  filter_upwards [EqualResistanceExchange.positiveFrequencyMeasure.ae_ne 1] with frequency different
  simp [pointChangedSpectrum, different]

theorem every_band_power_can_agree_without_pointwise_density_agreement :
    pointChangedSpectrum.PhysicalAt ∧
      (∀ band, pointChangedSpectrum.bandNetPower band = 0) ∧
      ¬(∀ frequency, 0 < frequency -> pointChangedSpectrum.firstVoltageSpectrum frequency =
        pointChangedSpectrum.secondVoltageSpectrum frequency) := by
  refine ⟨⟨by norm_num [pointChangedSpectrum], ?_, integrable_zero _ _ _,
    (integrable_zero _ _ _).congr the_point_changed_density_is_zero_almost_everywhere.symm⟩, ?_, ?_⟩
  · intro frequency _
    dsimp [pointChangedSpectrum]
    split_ifs <;> norm_num
  · intro band
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae the_point_changed_density_is_zero_almost_everywhere] with frequency zero
    change 0 / (4 * 1) - pointChangedSpectrum.secondVoltageSpectrum frequency / (4 * 1) = 0
    rw [zero]
    norm_num
  · intro pointwise
    have atOne := pointwise 1 (by norm_num)
    norm_num [pointChangedSpectrum] at atOne

theorem the_constructed_line_has_positive_physical_parameters : unitLine.PhysicalAt := by
  norm_num [TransmissionLine.PhysicalAt, unitLine]

theorem matching_the_loaded_line_does_not_make_the_shorted_line_reflection_free :
    unitLine.PhysicalAt ∧ unitLine.reflection unitLine.impedance = 0 ∧ unitLine.reflection 0 ≠ 0 := by
  have reflection := unitLine.matching_and_shorting_have_different_reflection_conditions
    the_constructed_line_has_positive_physical_parameters
  exact ⟨the_constructed_line_has_positive_physical_parameters, reflection.1,
    by rw [reflection.2]; norm_num⟩

/-- A finite moment witness for equipartition, not a claimed canonical phase-space law. -/
def momentMode (frequency : Real) : ModeStatistics where
  law := twoPointLaw (1 / (2 * Real.pi * frequency), 1) (-1 / (2 * Real.pi * frequency), -1)
  mass := 1
  frequency := frequency

theorem the_constructed_mode_realizes_both_quadrature_thermal_means
    (frequency : Real) (positive : 0 < frequency) : (momentMode frequency).EquipartitionAt 1 1 := by
  refine ⟨⟨by norm_num [momentMode], positive, the_two_point_law_is_normalized _ _,
    every_real_statistic_is_integrable_for_the_two_point_law _ _ _,
    every_real_statistic_is_integrable_for_the_two_point_law _ _ _⟩,
    by norm_num, by norm_num, ?_, ?_⟩
  · dsimp only [momentMode]
    rw [the_two_point_expectation_is_computed_from_its_actual_masses]
    norm_num [ModeStatistics.magneticEnergy, momentMode]
  · dsimp only [momentMode]
    rw [the_two_point_expectation_is_computed_from_its_actual_masses]
    dsimp [ModeStatistics.electricEnergy, momentMode]
    field_simp [positive.ne']
    ring

theorem two_quadratures_share_one_thermal_mode_energy_instead_of_two :
    (momentMode 1).EquipartitionAt 1 1 ∧ (momentMode 1).meanEnergy = 1 ∧ (momentMode 1).meanEnergy ≠ 2 := by
  have thermal := the_constructed_mode_realizes_both_quadrature_thermal_means 1 (by norm_num)
  have energy := (momentMode 1).electric_and_magnetic_equipartition_give_one_full_thermal_energy_per_mode 1 1 thermal
  norm_num at energy
  exact ⟨thermal, energy, by rw [energy]; norm_num⟩

def measuredLoad (width : Real) : MatchedResistiveLoad where
  resistance := 1
  voltageLaw := twoPointLaw (2 * Real.sqrt width) (-2 * Real.sqrt width)

theorem the_measured_band_voltage_law_is_centered_and_has_finite_moments (width : Real) :
    (measuredLoad width).PhysicalAt := by
  refine ⟨by norm_num [measuredLoad], the_two_point_law_is_normalized _ _,
    every_real_statistic_is_integrable_for_the_two_point_law _ _ _,
    every_real_statistic_is_integrable_for_the_two_point_law _ _ _, ?_⟩
  dsimp only [measuredLoad]
  rw [the_two_point_expectation_is_computed_from_its_actual_masses]
  ring

theorem the_actual_voltage_distribution_has_the_computed_band_mean_square
    (width : Real) (nonnegative : 0 ≤ width) : (measuredLoad width).voltageMeanSquare = 4 * width := by
  unfold MatchedResistiveLoad.voltageMeanSquare measuredLoad
  rw [the_two_point_expectation_is_computed_from_its_actual_masses]
  nlinarith [Real.sq_sqrt nonnegative]

def momentExperiment (width : Real) : ClassicalLineExperiment where
  line := unitLine
  band := lowBand width
  load := measuredLoad width
  boltzmann := 1
  temperature := 1
  mode := fun scale index => momentMode ((unitLine.extended scale).modeFrequency index)

theorem the_band_experiment_has_actual_physical_and_thermal_inputs
    (width : Real) (positive : 0 < width) :
    (momentExperiment width).PhysicalAt ∧ (momentExperiment width).ModeThermalizationAt := by
  have physical : (momentExperiment width).PhysicalAt := by
    refine ⟨the_constructed_line_has_positive_physical_parameters, ⟨by norm_num [momentExperiment, lowBand], positive⟩,
      the_measured_band_voltage_law_is_centered_and_has_finite_moments width, ?_, by norm_num [momentExperiment],
      by norm_num [momentExperiment]⟩
    norm_num [momentExperiment, measuredLoad, unitLine, TransmissionLine.impedance]
  refine ⟨physical, ?_⟩
  intro scale index member
  have linePhysical := (unitLine.length_extension_keeps_the_same_physical_propagation physical.1 scale).1
  have frequencyMember := ((unitLine.extended scale).mode_membership_is_the_actual_frequency_window
    linePhysical (lowBand width) physical.2.1 index).mp member
  have frequencyPositive := (lowBand width).a_physical_band_contains_only_positive_frequencies physical.2.1 frequencyMember
  exact ⟨rfl, the_constructed_mode_realizes_both_quadrature_thermal_means _ frequencyPositive⟩

theorem the_constructed_experiment_realizes_the_long_line_source_correspondence
    (width : Real) (positive : 0 < width) : (momentExperiment width).SourceCorrespondenceAt := by
  have inputs := the_band_experiment_has_actual_physical_and_thermal_inputs width positive
  have lineLimit := (momentExperiment width).thermalized_line_power_has_the_classical_long_line_limit inputs.1 inputs.2
  have sourcePower : (momentExperiment width).load.transferredPower = width := by
    rw [(momentExperiment width).load.the_two_series_resistances_give_the_actual_load_power inputs.1.2.2.1]
    change (measuredLoad width).voltageMeanSquare / (4 * 1) = width
    rw [the_actual_voltage_distribution_has_the_computed_band_mean_square width positive.le]
    ring
  have difference := (tendsto_const_nhds (x := (momentExperiment width).load.transferredPower)).sub lineLimit
  have target : (momentExperiment width).load.transferredPower -
      ((momentExperiment width).boltzmann * (momentExperiment width).temperature * (momentExperiment width).band.width) = 0 := by
    rw [sourcePower]
    simp [momentExperiment, lowBand]
  rw [target] at difference
  exact difference

theorem the_classical_noise_derivation_has_an_inhabited_physical_domain :
    (momentExperiment 1).PhysicalAt ∧ (momentExperiment 1).ModeThermalizationAt ∧
      (momentExperiment 1).SourceCorrespondenceAt ∧ (momentExperiment 1).load.voltageMeanSquare = 4 := by
  have inputs := the_band_experiment_has_actual_physical_and_thermal_inputs 1 (by norm_num)
  have source := the_constructed_experiment_realizes_the_long_line_source_correspondence 1 (by norm_num)
  exact ⟨inputs.1, inputs.2, source,
    by simpa [momentExperiment, measuredLoad, lowBand] using
      (momentExperiment 1).equipartition_trapping_and_joule_heating_derive_equation_one inputs.1 inputs.2 source⟩

def unmatchedThermalSource : ClassicalLineExperiment :=
  { momentExperiment 1 with load := measuredLoad 0 }

theorem thermal_line_modes_do_not_identify_an_unrelated_source_voltage_law :
    unmatchedThermalSource.PhysicalAt ∧ unmatchedThermalSource.ModeThermalizationAt ∧
      ¬unmatchedThermalSource.SourceCorrespondenceAt := by
  have original := the_band_experiment_has_actual_physical_and_thermal_inputs 1 (by norm_num)
  have physical : unmatchedThermalSource.PhysicalAt :=
    ⟨original.1.1, original.1.2.1, the_measured_band_voltage_law_is_centered_and_has_finite_moments 0,
      original.1.2.2.2⟩
  have thermal : unmatchedThermalSource.ModeThermalizationAt := by
    intro scale index member
    exact original.2 scale index member
  refine ⟨physical, thermal, ?_⟩
  intro correspondence
  have equation := unmatchedThermalSource.equipartition_trapping_and_joule_heating_derive_equation_one
    physical thermal correspondence
  change (measuredLoad 0).voltageMeanSquare = 4 * 1 * 1 * 1 * 1 at equation
  rw [the_actual_voltage_distribution_has_the_computed_band_mean_square 0 (by norm_num)] at equation
  norm_num at equation

theorem a_finite_line_with_positive_bandwidth_need_not_have_any_mode_in_that_band :
    unitLine.PhysicalAt ∧ (lowBand (1 / 8)).PhysicalAt ∧
      (unitLine.modes (lowBand (1 / 8))).card = 0 ∧
      unitLine.continuumCount (lowBand (1 / 8)) = 1 / 4 ∧
      unitLine.finiteDirectionalPower (lowBand (1 / 8)) 1 ≠ (1 : Real) * (1 / 8) := by
  norm_num [TransmissionLine.PhysicalAt, FrequencyBand.PhysicalAt, unitLine, lowBand,
    TransmissionLine.modes, TransmissionLine.scaledFrequency, TransmissionLine.continuumCount,
    TransmissionLine.finiteDirectionalPower, TransmissionLine.speed, FrequencyBand.upper]

theorem counting_both_propagation_directions_as_one_doubles_the_computed_power :
    unitLine.PhysicalAt ∧ (lowBand 1).PhysicalAt ∧
      unitLine.finiteDirectionalPower (lowBand 1) 1 = 1 ∧
      ((unitLine.modes (lowBand 1)).card : Real) / unitLine.transitTime ≠
        unitLine.finiteDirectionalPower (lowBand 1) 1 := by
  norm_num [TransmissionLine.PhysicalAt, FrequencyBand.PhysicalAt, unitLine, lowBand,
    TransmissionLine.modes, TransmissionLine.scaledFrequency, TransmissionLine.finiteDirectionalPower,
    TransmissionLine.transitTime, TransmissionLine.speed, FrequencyBand.upper]

def shrinkingWidth (scale : Nat) : Real := 1 / (2 * ((scale : Real) + 1))

def lineBandwidthFamily : PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily Nat Nat Real where
  valueAt := fun lengthScale bandScale =>
    (unitLine.extended lengthScale).finiteDirectionalPower (lowBand (shrinkingWidth bandScale)) 1 /
      shrinkingWidth bandScale
  firstApproach := atTop
  secondApproach := atTop

theorem the_constructed_bandwidths_are_positive_and_shrink_to_zero :
    (∀ scale, 0 < shrinkingWidth scale) ∧ Tendsto shrinkingWidth atTop (𝓝 0) := by
  refine ⟨fun scale => by unfold shrinkingWidth; positivity, ?_⟩
  convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)).div_const 2 using 1
  · funext scale
    unfold shrinkingWidth
    have positive : (0 : Real) < (scale : Real) + 1 := by positivity
    field_simp [positive.ne']
  · norm_num

theorem the_long_line_first_limit_has_unit_noise_per_unit_bandwidth (bandScale : Nat) :
    Tendsto (fun lengthScale => lineBandwidthFamily.valueAt lengthScale bandScale) atTop (𝓝 1) := by
  have widthPositive := the_constructed_bandwidths_are_positive_and_shrink_to_zero.1 bandScale
  have lineLimit := unitLine.the_finite_mode_power_converges_to_the_continuum_band_power
    the_constructed_line_has_positive_physical_parameters (lowBand (shrinkingWidth bandScale))
    ⟨by norm_num [lowBand], widthPositive⟩ 1 (by norm_num)
  simpa only [lineBandwidthFamily, lowBand, one_mul, div_self widthPositive.ne'] using
    lineLimit.div_const (shrinkingWidth bandScale)

theorem a_fixed_line_eventually_has_no_modes_in_the_shrinking_band (lengthScale bandScale : Nat)
    (smaller : lengthScale < bandScale) : lineBandwidthFamily.valueAt lengthScale bandScale = 0 := by
  have topCoordinate : (unitLine.extended lengthScale).scaledFrequency
      (lowBand (shrinkingWidth bandScale)).upper =
        ((lengthScale : Real) + 1) / ((bandScale : Real) + 1) := by
    dsimp [TransmissionLine.scaledFrequency, TransmissionLine.extended, unitLine, lowBand,
      FrequencyBand.upper, TransmissionLine.speed, shrinkingWidth]
    norm_num
    ring
  have below : (unitLine.extended lengthScale).scaledFrequency (lowBand (shrinkingWidth bandScale)).upper < 1 := by
    rw [topCoordinate, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.add_lt_add_right smaller 1
  have noUpper := Nat.floor_eq_zero.mpr below
  change ((unitLine.extended lengthScale).modes (lowBand (shrinkingWidth bandScale))).card * (1 : Real) /
    (2 * (unitLine.extended lengthScale).transitTime) / shrinkingWidth bandScale = 0
  rw [TransmissionLine.the_mode_count_is_the_floor_difference, noUpper]
  simp

theorem the_bandwidth_first_limit_has_zero_noise_per_unit_bandwidth (lengthScale : Nat) :
    Tendsto (fun bandScale => lineBandwidthFamily.valueAt lengthScale bandScale) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop lengthScale] with bandScale smaller
  exact (a_fixed_line_eventually_has_no_modes_in_the_shrinking_band lengthScale bandScale smaller).symm

theorem the_actual_line_length_and_spectral_resolution_limits_do_not_commute :
    lineBandwidthFamily.HasFirstThenSecondLimitAt 1 ∧
      lineBandwidthFamily.swap.HasFirstThenSecondLimitAt 0 ∧ lineBandwidthFamily.NoncommutingLimitsAt := by
  have forward : lineBandwidthFamily.HasFirstThenSecondLimitAt 1 := by
    exact ⟨fun _ => 1, ⟨by change (atTop : Filter Nat).NeBot; infer_instance,
      by change (atTop : Filter Nat).NeBot; infer_instance⟩,
      Eventually.of_forall the_long_line_first_limit_has_unit_noise_per_unit_bandwidth, tendsto_const_nhds⟩
  have reverse : lineBandwidthFamily.swap.HasFirstThenSecondLimitAt 0 := by
    exact ⟨fun _ => 0, ⟨by change (atTop : Filter Nat).NeBot; infer_instance,
      by change (atTop : Filter Nat).NeBot; infer_instance⟩,
      Eventually.of_forall the_bandwidth_first_limit_has_zero_noise_per_unit_bandwidth, tendsto_const_nhds⟩
  exact ⟨forward, reverse, 1, 0, forward, reverse, by norm_num⟩

theorem the_shared_ordered_limit_paradigm_rejects_interchanging_the_line_and_bandwidth_limits :
    lineBandwidthFamily.NoncommutingLimitsAt ∧ ¬lineBandwidthFamily.CommutingLimitsAt :=
  ⟨the_actual_line_length_and_spectral_resolution_limits_do_not_commute.2.2,
    lineBandwidthFamily.actual_noncommutation_excludes_commutation
      the_actual_line_length_and_spectral_resolution_limits_do_not_commute.2.2⟩

def reactiveNetwork : NetworkCoupling := ⟨1, Complex.I, 4, 0⟩

theorem a_reactive_impedance_has_no_dissipative_noise_even_though_its_modulus_is_nonzero :
    reactiveNetwork.PhysicalAt ∧ reactiveNetwork.BalancedAt ∧
      reactiveNetwork.networkVoltageDensity = 4 * reactiveNetwork.networkImpedance.re ∧
      reactiveNetwork.networkVoltageDensity ≠ 4 * ‖reactiveNetwork.networkImpedance‖ := by
  norm_num [reactiveNetwork, NetworkCoupling.PhysicalAt, NetworkCoupling.BalancedAt,
    NetworkCoupling.forwardPower, NetworkCoupling.backwardPower, NetworkCoupling.denominator]

def unfilteredWhiteCurrent : CurrentNoiseSpectrum where
  boltzmann := 1
  temperature := 1
  resistance := fun _ => 1
  admittance := fun _ => Complex.I
  voltageDensity := fun _ => 4
  ordinaryCurrentDensity := fun _ => 4

theorem imaginary_transfer_has_nonzero_noise_and_requires_the_modulus_square :
    unfilteredWhiteCurrent.ClassicalSourceAt ∧ unfilteredWhiteCurrent.TransferAt ∧
      unfilteredWhiteCurrent.ordinaryCurrentDensity 1 ≠
        unfilteredWhiteCurrent.voltageDensity 1 * (unfilteredWhiteCurrent.admittance (2 * Real.pi)).re ^ 2 := by
  norm_num [unfilteredWhiteCurrent, CurrentNoiseSpectrum.ClassicalSourceAt, CurrentNoiseSpectrum.TransferAt,
    Complex.normSq_apply]

theorem an_unfiltered_white_spectrum_does_not_define_a_finite_total_noise :
    unfilteredWhiteCurrent.TransferAt ∧ ¬unfilteredWhiteCurrent.FiniteResponseAt := by
  refine ⟨imaginary_transfer_has_nonzero_noise_and_requires_the_modulus_square.2.1, ?_⟩
  intro finite
  have total := finite.1
  change IntegrableOn (fun _ : Real => (4 : Real)) (Ioi 0) volume at total
  have impossible := (integrableOn_const_iff (by finiteness)).mp total
  simp at impossible

end

end Countermodels

end


end ThermalCircuit

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uRegime uConductor uNetwork uLine uGas uPiston uReceiver
  uFrequency uTemperature
  uCarrierProperty

/-- Nyquist's second-law/filter and matched-line mode-counting derivation. -/
inductive NyquistNoiseDissipationDerivation where
  | secondLawFilterAndTransmissionLineModes
deriving DecidableEq, Repr

inductive NyquistNoiseTheory where
  | classicalEquilibriumCircuitTheory

inductive NyquistNoiseWorld where
  | selectedPureResistiveConductor

/-- Nyquist's distinct Planck-energy replacement on journal p. 113. -/
structure PlanckReplacementFormulaReadout (Frequency : Type uFrequency) where
  selectedFrequency : Frequency
  selectedFrequencySector : Frequency → Prop
  planckConstantValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  frequencyValueAt : Frequency → Real
  intervalWidthValueAt : Frequency → Real
  resistanceValueAt : Frequency → Real
  thermalOscillatorEnergyValueAt : Frequency → Real
  printedVoltageNoiseSpectralDensityValueAt : Frequency → Real
  alternativeVoltageNoiseSpectralDensityValueAt : Frequency → Real
  zeroPointEnergyContributionValueAt : Frequency → Real

namespace PlanckReplacementFormulaReadout

variable {Frequency : Type uFrequency}

def FormulaDomainAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  0 < readout.planckConstantValue ∧
    0 < readout.boltzmannConstantValue ∧
      0 < readout.temperatureValue ∧
        readout.selectedFrequencySector readout.selectedFrequency ∧
          ∀ frequency,
            readout.selectedFrequencySector frequency →
              0 < readout.frequencyValueAt frequency ∧
                0 < readout.intervalWidthValueAt frequency ∧
                  0 ≤ readout.resistanceValueAt frequency

/-- Equation (7), with ordinary frequency `nu` and Planck's constant `h`. -/
def EquationSevenPlanckOscillatorEnergyAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency →
      readout.thermalOscillatorEnergyValueAt frequency =
        (readout.planckConstantValue * readout.frequencyValueAt frequency) /
          (Real.exp
              (readout.planckConstantValue * readout.frequencyValueAt frequency /
                (readout.boltzmannConstantValue * readout.temperatureValue)) -
            1)

/-- Literal equation (8) on p. 113 has h, without the additional nu supplied
by substituting equation (7). This records the print, not an endorsed correction. -/
def EquationEightPlanckVoltageNoiseAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency →
      readout.printedVoltageNoiseSpectralDensityValueAt frequency *
          readout.intervalWidthValueAt frequency =
        (4 * readout.resistanceValueAt frequency * readout.planckConstantValue *
            readout.intervalWidthValueAt frequency) /
          (Real.exp
              (readout.planckConstantValue * readout.frequencyValueAt frequency /
                (readout.boltzmannConstantValue * readout.temperatureValue)) - 1)

/-- The substitution-consistent expression is kept separate from literal
equation (8). Multiplication by dnu here is a spectral-density convention,
not an assertion that a varying quantum density is constant on a finite band. -/
def EquationSevenSubstitutionVoltageNoiseAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency →
      readout.alternativeVoltageNoiseSpectralDensityValueAt frequency *
          readout.intervalWidthValueAt frequency =
        (4 * readout.resistanceValueAt frequency *
            (readout.planckConstantValue * readout.frequencyValueAt frequency) *
              readout.intervalWidthValueAt frequency) /
          (Real.exp
              (readout.planckConstantValue * readout.frequencyValueAt frequency /
                (readout.boltzmannConstantValue * readout.temperatureValue)) -
            1)

def ZeroPointContributionAbsentAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency →
      readout.zeroPointEnergyContributionValueAt frequency = 0

def IncludesHalfQuantumZeroPointAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency →
      readout.thermalOscillatorEnergyValueAt frequency =
        readout.planckConstantValue * readout.frequencyValueAt frequency / 2 +
          (readout.planckConstantValue * readout.frequencyValueAt frequency) /
            (Real.exp
                (readout.planckConstantValue * readout.frequencyValueAt frequency /
                  (readout.boltzmannConstantValue * readout.temperatureValue)) -
              1)

def SourceFormulaAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationSevenPlanckOscillatorEnergyAt ∧
      readout.EquationEightPlanckVoltageNoiseAt ∧
        readout.EquationSevenSubstitutionVoltageNoiseAt ∧
        readout.ZeroPointContributionAbsentAt

/-- The mode-energy replacement supplies a power density; Joule heating in
two matched positive resistors relates it to the open-circuit voltage density.
This is a continuum spectral correspondence, not finite-band equipartition. -/
def MatchedModePowerRepresentationAt
    (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  ∀ frequency, readout.selectedFrequencySector frequency →
    0 < readout.resistanceValueAt frequency ∧
      readout.alternativeVoltageNoiseSpectralDensityValueAt frequency /
        (4 * readout.resistanceValueAt frequency) = readout.thermalOscillatorEnergyValueAt frequency

def ReplacementInputsAt (readout : PlanckReplacementFormulaReadout Frequency) : Prop :=
  readout.FormulaDomainAt ∧ readout.EquationSevenPlanckOscillatorEnergyAt ∧
    readout.EquationEightPlanckVoltageNoiseAt ∧ readout.MatchedModePowerRepresentationAt ∧
      readout.ZeroPointContributionAbsentAt

theorem mode_energy_and_matched_power_determine_the_substituted_density
    (readout : PlanckReplacementFormulaReadout Frequency)
    (energy : readout.EquationSevenPlanckOscillatorEnergyAt)
    (power : readout.MatchedModePowerRepresentationAt)
    (frequency : Frequency) (inSector : readout.selectedFrequencySector frequency) :
    readout.alternativeVoltageNoiseSpectralDensityValueAt frequency =
      4 * readout.resistanceValueAt frequency *
        (readout.planckConstantValue * readout.frequencyValueAt frequency) /
        (Real.exp (readout.planckConstantValue * readout.frequencyValueAt frequency /
          (readout.boltzmannConstantValue * readout.temperatureValue)) - 1) := by
  have measured := (div_eq_iff (mul_ne_zero (by norm_num) (power frequency inSector).1.ne')).mp
    (power frequency inSector).2
  rw [measured, energy frequency inSector]
  ring

theorem mode_energy_and_matched_power_derive_the_substitution_without_relabeling_the_print
    (readout : PlanckReplacementFormulaReadout Frequency) (inputs : readout.ReplacementInputsAt) :
    readout.SourceFormulaAt := by
  refine ⟨inputs.1, inputs.2.1, inputs.2.2.1, ?_, inputs.2.2.2.2⟩
  intro frequency inSector
  rw [readout.mode_energy_and_matched_power_determine_the_substituted_density
    inputs.2.1 inputs.2.2.2.1 frequency inSector]
  ring

theorem equation_seven_makes_selected_thermal_energy_positive
    (readout : PlanckReplacementFormulaReadout Frequency)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationSevenPlanckOscillatorEnergyAt) :
    0 < readout.thermalOscillatorEnergyValueAt readout.selectedFrequency := by
  have planckPositive := domain.1
  have boltzmannPositive := domain.2.1
  have temperaturePositive := domain.2.2.1
  have selectedSector := domain.2.2.2.1
  have frequencyPositive :=
    (domain.2.2.2.2 readout.selectedFrequency selectedSector).1
  have exponentPositive :
      0 <
        readout.planckConstantValue *
            readout.frequencyValueAt readout.selectedFrequency /
          (readout.boltzmannConstantValue * readout.temperatureValue) := by
    positivity
  have exponentialGreaterThanOne :
      1 <
        Real.exp
          (readout.planckConstantValue *
              readout.frequencyValueAt readout.selectedFrequency /
            (readout.boltzmannConstantValue * readout.temperatureValue)) :=
    (Real.one_lt_exp_iff).2 exponentPositive
  rw [equation readout.selectedFrequency selectedSector]
  exact div_pos (mul_pos domain.1 frequencyPositive) (by linarith)

theorem equation_seven_excludes_a_positive_half_quantum_zero_point
    (readout : PlanckReplacementFormulaReadout Frequency)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationSevenPlanckOscillatorEnergyAt) :
    ¬readout.IncludesHalfQuantumZeroPointAt := by
  intro includesZeroPoint
  have planckPositive := domain.1
  have selectedSector := domain.2.2.2.1
  have frequencyPositive :=
    (domain.2.2.2.2 readout.selectedFrequency selectedSector).1
  have thermal := equation readout.selectedFrequency selectedSector
  have withZeroPoint :=
    includesZeroPoint readout.selectedFrequency selectedSector
  have zeroPointPositive :
      0 <
        readout.planckConstantValue *
          readout.frequencyValueAt readout.selectedFrequency / 2 := by
    positivity
  linarith

namespace Countermodels

noncomputable def wrongNamedPlanckReplacementReadout :
    PlanckReplacementFormulaReadout Unit where
  selectedFrequency := ()
  selectedFrequencySector := fun _ => True
  planckConstantValue := 1
  boltzmannConstantValue := 1
  temperatureValue := 1
  frequencyValueAt := fun _ => 1
  intervalWidthValueAt := fun _ => 1
  resistanceValueAt := fun _ => 1
  thermalOscillatorEnergyValueAt := fun _ => 0
  printedVoltageNoiseSpectralDensityValueAt := fun _ => 0
  alternativeVoltageNoiseSpectralDensityValueAt := fun _ => 0
  zeroPointEnergyContributionValueAt := fun _ => 0

def NamedPlanckReplacementAt
    (readout : PlanckReplacementFormulaReadout Unit) : Prop :=
  readout.FormulaDomainAt ∧
    0 ≤ readout.alternativeVoltageNoiseSpectralDensityValueAt ()

theorem named_planck_replacement_does_not_supply_equations_seven_and_eight :
    NamedPlanckReplacementAt wrongNamedPlanckReplacementReadout ∧
      ¬wrongNamedPlanckReplacementReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedPlanckReplacementAt, FormulaDomainAt,
      wrongNamedPlanckReplacementReadout]
  · intro formulas
    have positive :=
      equation_seven_makes_selected_thermal_energy_positive
        wrongNamedPlanckReplacementReadout formulas.1 formulas.2.1
    norm_num [wrongNamedPlanckReplacementReadout] at positive

noncomputable def zeroPointFreePlanckReplacementReadout :
    PlanckReplacementFormulaReadout Unit where
  selectedFrequency := ()
  selectedFrequencySector := fun _ => True
  planckConstantValue := 1
  boltzmannConstantValue := 1
  temperatureValue := 1
  frequencyValueAt := fun _ => 1
  intervalWidthValueAt := fun _ => 1
  resistanceValueAt := fun _ => 1
  thermalOscillatorEnergyValueAt := fun _ => 1 / (Real.exp 1 - 1)
  printedVoltageNoiseSpectralDensityValueAt := fun _ => 4 / (Real.exp 1 - 1)
  alternativeVoltageNoiseSpectralDensityValueAt :=
    fun _ => 4 / (Real.exp 1 - 1)
  zeroPointEnergyContributionValueAt := fun _ => 0

theorem nyquist_planck_formula_does_not_include_callen_welton_zero_point :
    zeroPointFreePlanckReplacementReadout.SourceFormulaAt ∧
      ¬zeroPointFreePlanckReplacementReadout.IncludesHalfQuantumZeroPointAt := by
  have source : zeroPointFreePlanckReplacementReadout.SourceFormulaAt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [FormulaDomainAt, zeroPointFreePlanckReplacementReadout]
    · intro frequency _
      cases frequency
      norm_num [EquationSevenPlanckOscillatorEnergyAt,
        zeroPointFreePlanckReplacementReadout]
    · intro frequency _
      cases frequency
      norm_num [EquationEightPlanckVoltageNoiseAt,
        zeroPointFreePlanckReplacementReadout]
    · intro frequency _
      cases frequency
      norm_num [EquationSevenSubstitutionVoltageNoiseAt,
        zeroPointFreePlanckReplacementReadout]
    · intro frequency _
      cases frequency
      norm_num [ZeroPointContributionAbsentAt,
        zeroPointFreePlanckReplacementReadout]
  exact
    ⟨source,
      equation_seven_excludes_a_positive_half_quantum_zero_point
        zeroPointFreePlanckReplacementReadout source.1 source.2.1⟩

/-- A frequency-two diagnostic separates the source's literal expression
from the equation-(7) substitution. These are not historical measurements. -/
def literalAndSubstitutedReadout : PlanckReplacementFormulaReadout Unit where
  selectedFrequency := ()
  selectedFrequencySector := fun _ => True
  planckConstantValue := 1
  boltzmannConstantValue := 1
  temperatureValue := 1
  frequencyValueAt := fun _ => 2
  intervalWidthValueAt := fun _ => 1
  resistanceValueAt := fun _ => 1
  thermalOscillatorEnergyValueAt := fun _ => 2 / (Real.exp 2 - 1)
  printedVoltageNoiseSpectralDensityValueAt := fun _ => 4 / (Real.exp 2 - 1)
  alternativeVoltageNoiseSpectralDensityValueAt := fun _ => 8 / (Real.exp 2 - 1)
  zeroPointEnergyContributionValueAt := fun _ => 0

theorem the_literal_equation_eight_is_not_its_equation_seven_substitution :
    literalAndSubstitutedReadout.ReplacementInputsAt ∧
      literalAndSubstitutedReadout.SourceFormulaAt ∧
      literalAndSubstitutedReadout.printedVoltageNoiseSpectralDensityValueAt () ≠
        literalAndSubstitutedReadout.alternativeVoltageNoiseSpectralDensityValueAt () := by
  have inputs : literalAndSubstitutedReadout.ReplacementInputsAt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [FormulaDomainAt, literalAndSubstitutedReadout]
    · intro frequency _
      norm_num [literalAndSubstitutedReadout]
    · intro frequency _
      norm_num [literalAndSubstitutedReadout]
    · intro frequency _
      constructor
      · norm_num [literalAndSubstitutedReadout]
      · dsimp [literalAndSubstitutedReadout]
        ring
    · intro frequency _
      rfl
  refine ⟨inputs, literalAndSubstitutedReadout.mode_energy_and_matched_power_derive_the_substitution_without_relabeling_the_print inputs, ?_⟩
  have positive : 0 < Real.exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  intro equality
  have impossible := (div_left_inj' positive.ne').mp equality
  norm_num at impossible

end Countermodels

end PlanckReplacementFormulaReadout

structure NyquistTypes where
  Regime : Type uRegime
  Conductor : Type uConductor
  Network : Type uNetwork
  Line : Type uLine
  Gas : Type uGas
  Piston : Type uPiston
  Receiver : Type uReceiver
  Frequency : Type uFrequency
  Temperature : Type uTemperature
  CarrierProperty : Type uCarrierProperty

structure ThermalNoiseFramework (T : NyquistTypes) where
  equilibriumRegime : T.Regime
  conductorI : T.Conductor
  conductorII : T.Conductor
  selectedNetwork : T.Network
  matchedTransmissionLine : T.Line
  selectedGas : T.Gas
  selectedPiston : T.Piston
  selectedReceiver : T.Receiver
  selectedTemperature : T.Temperature
  selectedFrequency : T.Frequency
  carrierCharge : T.CarrierProperty
  carrierNumber : T.CarrierProperty
  carrierMass : T.CarrierProperty

  validity : ValidityContext T.Conductor T.Regime
  selectedFrequencySector : T.Frequency → Prop
  resistanceValueAt : T.Conductor → T.Frequency → Real
  networkResistanceValueAt : T.Network → T.Frequency → Real
  voltageNoiseValueAt : T.Conductor → T.Frequency → Real
  planckVoltageNoiseValueAt : T.Conductor → T.Frequency → Real
  networkNoiseValueAt : T.Network → T.Frequency → Real
  networkImpedanceValueAt : T.Network → T.Frequency → Complex
  transferAdmittanceValueAt : T.Network → T.Frequency → Complex

  measuredCurrentNoiseAt :
    T.Network → T.Frequency → Real


  boltzmannConstantValue : Real
  planckConstantValue : Real
  temperatureRealValueAt : T.Temperature → Real
  frequencyRealValueAt : T.Frequency → Real
  planckOscillatorEnergyRealValueAt : T.Temperature → T.Frequency → Real


  frequencyIntervalWidthValueAt : T.Frequency → Real
  planckReplacementFormulaReadout :
    PlanckReplacementFormulaReadout T.Frequency

  sameUniformTemperatureAt :
    T.Conductor → T.Conductor → T.Temperature → Prop
  conductorsConnectedForExchange :
    T.Conductor → T.Conductor → Prop
  thermalEquilibriumAt :
    T.Conductor → T.Temperature → T.Regime → Prop
  pureResistanceAt : T.Conductor → T.Regime → Prop
  linearDissipativeAt : T.Conductor → T.Regime → Prop
  thermalVoltageFluctuationsAt :
    T.Conductor → T.Regime → Prop
  voltageSpectrumAt : T.Conductor → Real → Real
  selectiveNotchAdmittedAt : T.Frequency → Prop
  lineDataAt : T.Line → ThermalCircuit.TransmissionLine
  modeStatisticsAt : T.Line → T.Frequency → Nat → Nat → ThermalCircuit.ModeStatistics
  bandVoltageLawAt : T.Conductor → T.Frequency → MeasureTheory.Measure Real
  continuousCurrentSpectrum : ThermalCircuit.CurrentNoiseSpectrum
  positiveFrequencyLabel : Real → T.Frequency
  frequencyRefinementAt : T.Frequency → Nat → T.Frequency

  resistanceValueRepresentsDissipationAt :
    Real → T.Conductor → T.Frequency → Prop
  voltageNoiseValueRepresentsFluctuationAt :
    Real → T.Conductor → T.Frequency → Prop
  oneSidedPositiveFrequencyVoltageSpectrumAt :
    Real → T.Conductor → T.Frequency → Prop

  equilibriumImpedanceNetworkAt :
    T.Network → T.Temperature → T.Regime → Prop


  networkNoiseValueRepresentsFluctuationAt :
    Real → T.Network → T.Frequency → Prop
  transferAdmittanceSelectedAt :
    T.Network → T.Frequency → Prop
  measuredCurrentValueRepresentsNoiseAt :
    Real → T.Network → T.Frequency → Prop

  carrierPropertyAppearsExplicitlyInUniversalLaw :
    T.CarrierProperty → Prop
  carrierPropertyInfluencesResistance :
    T.CarrierProperty → T.Conductor → Prop

  gasAtTemperature : T.Gas → T.Temperature → Prop
  semiInfiniteTubeContainsGas : T.Gas → Prop
  weightlessInflexiblePiston : T.Piston → Prop
  pistonFormsReceiverDiaphragm : T.Piston → T.Receiver → Prop
  receiverIsIdealNondissipative : T.Receiver → Prop
  receiverHasNoMagneticLeakage : T.Receiver → Prop
  receiverMechanicalImpedanceComesFromGas : T.Receiver → T.Gas → Prop
  receiverElectricalImpedanceMatchesConductorResistanceAt :
    T.Receiver → T.Conductor → T.Frequency → Prop
  gasBombardmentProducesReceiverEmfAt :
    T.Gas → T.Receiver → T.Frequency → Prop
  receiverEmfInStatisticalEquilibriumWithConductorNoiseAt :
    T.Receiver → T.Conductor → T.Frequency → Prop
  kineticTheoryGasCalculationExpectedAt :
    T.Gas → T.Receiver → T.Frequency → Prop
  kineticTheoryGasCalculationCompletedAt :
    T.Gas → T.Receiver → T.Frequency → Prop
  kineticTheoryGasCalculationAsDirectAsTransmissionLineAt :
    T.Gas → T.Receiver → T.Frequency → Prop

  planckEnergyReplacementAppliedAt :
    T.Conductor → T.Frequency → Prop
  zeroPointContributionIncludedInPaperFormulaAt :
    T.Conductor → T.Frequency → Prop
  classicalAndPlanckPredictionsExperimentallyDistinguishableAt :
    T.Conductor → T.Frequency → T.Regime → Prop

namespace ThermalNoiseFramework

variable {T : NyquistTypes}

open MeasureTheory Filter Set ThermalCircuit
open scoped BigOperators Topology

/-- Real-valued readouts retain their existing units and frequency labels. -/
def resistanceRealValueAt (_framework : ThermalNoiseFramework T) (value : Real) : Real := value

def voltageNoiseSpectralDensityRealValueAt
    (_framework : ThermalNoiseFramework T) (value : Real) (_frequency : T.Frequency) : Real := value

def classicalNoiseFromResistanceAt (framework : ThermalNoiseFramework T)
    (temperature : T.Temperature) (_frequency : T.Frequency) (resistance : Real) : Real :=
  4 * resistance * framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature

def planckNoiseFromResistanceAt (framework : ThermalNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) (resistance : Real) : Real :=
  4 * resistance * (framework.planckConstantValue * framework.frequencyRealValueAt frequency) /
    (Real.exp (framework.planckConstantValue * framework.frequencyRealValueAt frequency /
      (framework.boltzmannConstantValue * framework.temperatureRealValueAt temperature)) - 1)

def currentNoiseFromTransferAdmittanceAt (framework : ThermalNoiseFramework T)
    (temperature : T.Temperature) (frequency : T.Frequency) (network : T.Network) : Real :=
  framework.classicalNoiseFromResistanceAt temperature frequency
    (framework.networkResistanceValueAt network frequency) *
      Complex.normSq (framework.transferAdmittanceValueAt network frequency)

def frequencyBandAt (framework : ThermalNoiseFramework T) (frequency : T.Frequency) : FrequencyBand where
  lower := framework.frequencyRealValueAt frequency
  width := framework.frequencyIntervalWidthValueAt frequency

def exchange (framework : ThermalNoiseFramework T) : EqualResistanceExchange where
  resistance := framework.resistanceValueAt framework.conductorI framework.selectedFrequency
  firstVoltageSpectrum := framework.voltageSpectrumAt framework.conductorI
  secondVoltageSpectrum := framework.voltageSpectrumAt framework.conductorII

def lineExperimentAt (framework : ThermalNoiseFramework T) (frequency : T.Frequency) : ClassicalLineExperiment where
  line := framework.lineDataAt framework.matchedTransmissionLine
  band := framework.frequencyBandAt frequency
  load := {
    resistance := framework.resistanceValueAt framework.conductorI frequency
    voltageLaw := framework.bandVoltageLawAt framework.conductorI frequency }
  boltzmann := framework.boltzmannConstantValue
  temperature := framework.temperatureRealValueAt framework.selectedTemperature
  mode := framework.modeStatisticsAt framework.matchedTransmissionLine frequency

def networkCouplingAt (framework : ThermalNoiseFramework T) (frequency : T.Frequency) : NetworkCoupling where
  referenceResistance := framework.resistanceValueAt framework.conductorI frequency
  networkImpedance := framework.networkImpedanceValueAt framework.selectedNetwork frequency
  referenceVoltageDensity := framework.voltageSpectrumAt framework.conductorI (framework.frequencyRealValueAt frequency)
  networkVoltageDensity := framework.networkNoiseValueAt framework.selectedNetwork frequency

def EqualTemperatureExchangeSetup
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.validity.validAt
      framework.conductorI framework.equilibriumRegime ∧
    framework.validity.validAt
        framework.conductorII framework.equilibriumRegime ∧
      framework.sameUniformTemperatureAt
          framework.conductorI framework.conductorII
            framework.selectedTemperature ∧
        framework.conductorsConnectedForExchange
          framework.conductorI framework.conductorII ∧
          framework.thermalEquilibriumAt
              framework.conductorI framework.selectedTemperature
                framework.equilibriumRegime ∧
            framework.thermalEquilibriumAt
              framework.conductorII framework.selectedTemperature
                framework.equilibriumRegime

/-- Thermodynamics constrains average transferred power before and after an
admitted notch. Voltage readouts are band averages of the same actual spectra;
the conclusion that each band balances is not an input. -/
def FrequencyBalanceCalculation (framework : ThermalNoiseFramework T) : Prop :=
  framework.EqualTemperatureExchangeSetup →
    framework.exchange.PhysicalAt ∧ framework.exchange.netPower = 0 ∧
      ∀ frequency, framework.selectedFrequencySector frequency →
        (framework.frequencyBandAt frequency).PhysicalAt ∧
          framework.resistanceValueAt framework.conductorI frequency = framework.exchange.resistance ∧
          framework.resistanceValueAt framework.conductorII frequency = framework.exchange.resistance ∧
          (∫ nu in (framework.frequencyBandAt frequency).carrier,
              framework.exchange.firstVoltageSpectrum nu ∂EqualResistanceExchange.positiveFrequencyMeasure) =
            framework.voltageNoiseValueAt framework.conductorI frequency * framework.frequencyIntervalWidthValueAt frequency ∧
          (∫ nu in (framework.frequencyBandAt frequency).carrier,
              framework.exchange.secondVoltageSpectrum nu ∂EqualResistanceExchange.positiveFrequencyMeasure) =
            framework.voltageNoiseValueAt framework.conductorII frequency * framework.frequencyIntervalWidthValueAt frequency ∧
          framework.selectiveNotchAdmittedAt frequency ∧
          framework.exchange.filteredNetPower
            (LosslessFilter.notch (framework.frequencyBandAt frequency).carrier (1 / 2)) = 0

def EstablishedFrequencyLocalEquilibrium (framework : ThermalNoiseFramework T) : Prop :=
  framework.EqualTemperatureExchangeSetup ∧ framework.exchange.PhysicalAt ∧ framework.exchange.netPower = 0 ∧
    ∀ frequency, framework.selectedFrequencySector frequency →
      framework.selectiveNotchAdmittedAt frequency ∧
        framework.exchange.bandNetPower (framework.frequencyBandAt frequency).carrier = 0 ∧
        framework.voltageNoiseValueAt framework.conductorI frequency =
          framework.voltageNoiseValueAt framework.conductorII frequency

theorem second_law_filter_argument_yields_frequency_local_balance
    (framework : ThermalNoiseFramework T) (setup : framework.EqualTemperatureExchangeSetup)
    (calculation : framework.FrequencyBalanceCalculation) :
    framework.EstablishedFrequencyLocalEquilibrium := by
  obtain ⟨physical, before, inputs⟩ := calculation setup
  refine ⟨setup, physical, before, ?_⟩
  intro frequency inSector
  obtain ⟨window, _firstResistance, _secondResistance, firstReadout, secondReadout, admitted, after⟩ :=
    inputs frequency inSector
  have balance := framework.exchange.equilibrium_before_and_after_selective_attenuation_forces_band_balance
    physical (framework.frequencyBandAt frequency).carrier measurableSet_Ioc (1 / 2)
    (by norm_num) (by norm_num) before after
  have equal := framework.exchange.balanced_band_power_identifies_the_two_actual_voltage_band_integrals
    physical (framework.frequencyBandAt frequency).carrier balance
  rw [firstReadout, secondReadout] at equal
  exact ⟨admitted, balance, (mul_left_inj' window.2.ne').mp equal⟩

/-- Matching concerns the loaded line; subsequent shorting gives a different
reflection coefficient. The source voltage law and both terminations are physical inputs. -/
def MatchedTransmissionLineSetup (framework : ThermalNoiseFramework T) : Prop :=
  framework.selectedFrequencySector framework.selectedFrequency ∧
    ∀ frequency, framework.selectedFrequencySector frequency →
      (framework.lineExperimentAt frequency).PhysicalAt ∧
        framework.resistanceValueAt framework.conductorII frequency =
          (framework.lineDataAt framework.matchedTransmissionLine).impedance

def ModeCountingResult (framework : ThermalNoiseFramework T) : Prop :=
  framework.selectedFrequencySector framework.selectedFrequency ∧
    ∀ frequency, framework.selectedFrequencySector frequency →
      (framework.lineExperimentAt frequency).PhysicalAt ∧
        (framework.lineExperimentAt frequency).ModeThermalizationAt ∧
        ((framework.lineExperimentAt frequency).line.reflection
            (framework.lineExperimentAt frequency).load.resistance = 0 ∧
          (framework.lineExperimentAt frequency).line.reflection 0 = -1) ∧
        (∀ scale, |((framework.lineExperimentAt frequency).line.extended scale).countError
              (framework.frequencyBandAt frequency)| < 1 ∧
          (framework.lineExperimentAt frequency).trappedEnergy scale =
            (((framework.lineExperimentAt frequency).line.extended scale).modes
              (framework.frequencyBandAt frequency)).card *
                (framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature)) ∧
        Tendsto (framework.lineExperimentAt frequency).directionalPower atTop
          (𝓝 (framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature *
            framework.frequencyIntervalWidthValueAt frequency))

/-- The imported thermal calculation supplies each mode's electric and magnetic
mean energies, not the continuum count or the final resistor noise formula. -/
def ModeCountingCalculation (framework : ThermalNoiseFramework T) : Prop :=
  framework.EstablishedFrequencyLocalEquilibrium → framework.MatchedTransmissionLineSetup →
    ∀ frequency, framework.selectedFrequencySector frequency →
      (framework.lineExperimentAt frequency).ModeThermalizationAt

theorem equipartition_and_line_geometry_derive_the_mode_counting_result
    (framework : ThermalNoiseFramework T) (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup) (modes : framework.ModeCountingCalculation) :
    framework.ModeCountingResult := by
  refine ⟨line.1, ?_⟩
  intro frequency inSector
  have physical := (line.2 frequency inSector).1
  have thermal := modes equilibrium line frequency inSector
  let experiment := framework.lineExperimentAt frequency
  refine ⟨physical, thermal, ?_, ?_, ?_⟩
  · rw [physical.2.2.2.1]
    exact experiment.line.matching_and_shorting_have_different_reflection_conditions physical.1
  · intro scale
    exact ⟨(experiment.line.extended scale).the_actual_finite_mode_count_has_a_strict_endpoint_error
      (experiment.line.length_extension_keeps_the_same_physical_propagation physical.1 scale).1
      experiment.band physical.2.1,
      experiment.equipartition_sums_the_actual_modes_without_counting_each_quadrature_twice thermal scale⟩
  · exact experiment.thermalized_line_power_has_the_classical_long_line_limit physical thermal

def ResistanceReadoutCalculation
    (framework : ThermalNoiseFramework T) : Prop :=
  ∀ frequency,
    framework.selectedFrequencySector frequency →
      framework.resistanceValueRepresentsDissipationAt
        (framework.resistanceValueAt framework.conductorI frequency)
        framework.conductorI frequency

def CircuitNoiseReadoutCalculation
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.ModeCountingResult →
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.voltageNoiseValueRepresentsFluctuationAt
          (framework.voltageNoiseValueAt framework.conductorI frequency)
          framework.conductorI frequency ∧
        framework.oneSidedPositiveFrequencyVoltageSpectrumAt
          (framework.voltageNoiseValueAt framework.conductorI frequency)
          framework.conductorI frequency

/--
Physical Review p. 112, equation (1). The one-sided band-averaged density
times the interval width is the actual band voltage mean square. The finite
mode count and circuit calculation below derive the coefficient; the thermal
moments and long-line source correspondence remain explicit physical inputs.
-/
def PrintedEquationOneClassicalVoltageNoiseFormula
    (framework : ThermalNoiseFramework T) : Prop :=
  0 < framework.boltzmannConstantValue ∧
    0 < framework.temperatureRealValueAt framework.selectedTemperature ∧
      framework.selectedFrequencySector framework.selectedFrequency ∧
        ∀ frequency,
          framework.selectedFrequencySector frequency →
            0 < framework.frequencyIntervalWidthValueAt frequency ∧
              0 ≤ framework.resistanceRealValueAt
                (framework.resistanceValueAt framework.conductorI frequency) ∧
                framework.voltageNoiseSpectralDensityRealValueAt
                    (framework.voltageNoiseValueAt
                      framework.conductorI frequency)
                    frequency *
                    framework.frequencyIntervalWidthValueAt frequency =
                  4 *
                    framework.resistanceRealValueAt
                      (framework.resistanceValueAt
                        framework.conductorI frequency) *
                      framework.boltzmannConstantValue *
                        framework.temperatureRealValueAt
                          framework.selectedTemperature *
                          framework.frequencyIntervalWidthValueAt frequency

/-- Source/line correspondence and the definition of a band-averaged voltage
readout. Neither input contains the predicted factor 4*k*T*R. -/
def ClassicalNoiseRelationCalculation (framework : ThermalNoiseFramework T) : Prop :=
  framework.ModeCountingResult →
    ∀ frequency, framework.selectedFrequencySector frequency →
      (framework.lineExperimentAt frequency).SourceCorrespondenceAt ∧
        (framework.lineExperimentAt frequency).load.voltageMeanSquare =
          framework.voltageNoiseValueAt framework.conductorI frequency *
            framework.frequencyIntervalWidthValueAt frequency

theorem the_computed_line_limit_and_actual_voltage_readout_derive_the_classical_relation
    (framework : ThermalNoiseFramework T) (modes : framework.ModeCountingResult)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    (∀ frequency, framework.selectedFrequencySector frequency →
      framework.voltageNoiseValueAt framework.conductorI frequency =
        framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
          (framework.resistanceValueAt framework.conductorI frequency)) ∧
      framework.PrintedEquationOneClassicalVoltageNoiseFormula := by
  have formulas (frequency : T.Frequency) (inSector : framework.selectedFrequencySector frequency) :
      framework.voltageNoiseValueAt framework.conductorI frequency * framework.frequencyIntervalWidthValueAt frequency =
        4 * framework.resistanceValueAt framework.conductorI frequency * framework.boltzmannConstantValue *
          framework.temperatureRealValueAt framework.selectedTemperature * framework.frequencyIntervalWidthValueAt frequency := by
    have physical := (modes.2 frequency inSector).1
    have limit := (modes.2 frequency inSector).2.2.2.2
    have correspondence := (relation modes frequency inSector).1
    have predicted := (tendsto_const_nhds (x := (framework.lineExperimentAt frequency).load.transferredPower)).sub limit
    have power := sub_eq_zero.mp (tendsto_nhds_unique predicted correspondence)
    rw [(framework.lineExperimentAt frequency).load.the_two_series_resistances_give_the_actual_load_power
      physical.2.2.1, (relation modes frequency inSector).2] at power
    have equality := (div_eq_iff (mul_ne_zero (by norm_num) physical.2.2.1.1.ne')).mp power
    change _ = 4 * (framework.lineExperimentAt frequency).load.resistance * _ * _ * _
    rw [equality]
    ring
  have selected := (modes.2 framework.selectedFrequency modes.1).1
  refine ⟨?_, selected.2.2.2.2.1, selected.2.2.2.2.2, modes.1, ?_⟩
  · intro frequency inSector
    exact (mul_left_inj' (modes.2 frequency inSector).1.2.1.2.ne').mp (formulas frequency inSector)
  · intro frequency inSector
    exact ⟨(modes.2 frequency inSector).1.2.1.2, (modes.2 frequency inSector).1.2.2.1.1.le,
      formulas frequency inSector⟩

theorem classical_relation_calculation_retains_printed_equation_one
    (framework : ThermalNoiseFramework T) (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup) (modes : framework.ModeCountingCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.PrintedEquationOneClassicalVoltageNoiseFormula :=
  (framework.the_computed_line_limit_and_actual_voltage_readout_derive_the_classical_relation
    (framework.equipartition_and_line_geometry_derive_the_mode_counting_result equilibrium line modes) relation).2

def EstablishedClassicalVoltageNoiseLaw
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.pureResistanceAt
      framework.conductorI framework.equilibriumRegime ∧
    framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime ∧
      framework.thermalVoltageFluctuationsAt
          framework.conductorI framework.equilibriumRegime ∧
        framework.EstablishedFrequencyLocalEquilibrium ∧
          framework.MatchedTransmissionLineSetup ∧
            framework.ModeCountingResult ∧
              (∀ frequency,
                framework.selectedFrequencySector frequency →
                  framework.resistanceValueRepresentsDissipationAt
                    (framework.resistanceValueAt
                      framework.conductorI frequency)
                    framework.conductorI frequency) ∧
                (∀ frequency,
                  framework.selectedFrequencySector frequency →
                    framework.voltageNoiseValueRepresentsFluctuationAt
                      (framework.voltageNoiseValueAt
                        framework.conductorI frequency)
                      framework.conductorI frequency ∧
                    framework.oneSidedPositiveFrequencyVoltageSpectrumAt
                      (framework.voltageNoiseValueAt
                        framework.conductorI frequency)
                      framework.conductorI frequency) ∧
                  (∀ frequency,
                    framework.selectedFrequencySector frequency →
                      framework.voltageNoiseValueAt
                          framework.conductorI frequency =
                        framework.classicalNoiseFromResistanceAt
                          framework.selectedTemperature frequency
                            (framework.resistanceValueAt
                              framework.conductorI frequency)) ∧
                    framework.PrintedEquationOneClassicalVoltageNoiseFormula

theorem transmission_line_modes_establish_classical_voltage_noise
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuation :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation)
    (printedFormula :
      framework.PrintedEquationOneClassicalVoltageNoiseFormula) :
    framework.EstablishedClassicalVoltageNoiseLaw := by
  have modeResult := framework.equipartition_and_line_geometry_derive_the_mode_counting_result equilibrium line modes
  exact
    ⟨pureResistance, linear, fluctuation, equilibrium, line, modeResult,
      resistance, noise modeResult, (framework.the_computed_line_limit_and_actual_voltage_readout_derive_the_classical_relation modeResult relation).1, printedFormula⟩

/-- A local spectral-density representation follows the long-line limit with
a shrinking positive frequency window. A fixed-width band average alone is
not a pointwise spectrum. The local differentiation/representation input is
explicit, rather than identified with a voltage-noise formula. -/
def ContinuumVoltageRepresentationAt (framework : ThermalNoiseFramework T) : Prop :=
  ∀ frequency, framework.selectedFrequencySector frequency →
    (∀ scale, framework.selectedFrequencySector (framework.frequencyRefinementAt frequency scale) ∧
      framework.frequencyRealValueAt (framework.frequencyRefinementAt frequency scale) =
        framework.frequencyRealValueAt frequency ∧
      0 < framework.frequencyIntervalWidthValueAt (framework.frequencyRefinementAt frequency scale)) ∧
    Tendsto (fun scale => framework.frequencyIntervalWidthValueAt (framework.frequencyRefinementAt frequency scale))
      atTop (𝓝 0) ∧
    Tendsto (fun scale => framework.voltageNoiseValueAt framework.conductorI (framework.frequencyRefinementAt frequency scale))
      atTop (𝓝 (framework.voltageSpectrumAt framework.conductorI (framework.frequencyRealValueAt frequency)))

theorem the_long_line_band_law_and_local_representation_determine_the_pointwise_spectrum
    (framework : ThermalNoiseFramework T) (classical : framework.EstablishedClassicalVoltageNoiseLaw)
    (continuum : framework.ContinuumVoltageRepresentationAt)
    (frequency : T.Frequency) (inSector : framework.selectedFrequencySector frequency) :
    framework.voltageSpectrumAt framework.conductorI (framework.frequencyRealValueAt frequency) =
      framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
        (framework.resistanceValueAt framework.conductorI frequency) := by
  have retained := classical
  obtain ⟨_, _, _, _, line, _, _, _, bandLaw, _⟩ := retained
  have inputs := continuum frequency inSector
  have fixedResistance (scale : Nat) :
      framework.resistanceValueAt framework.conductorI (framework.frequencyRefinementAt frequency scale) =
        framework.resistanceValueAt framework.conductorI frequency :=
    (line.2 _ (inputs.1 scale).1).1.2.2.2.1.trans (line.2 frequency inSector).1.2.2.2.1.symm
  have constant (scale : Nat) : framework.voltageNoiseValueAt framework.conductorI
      (framework.frequencyRefinementAt frequency scale) =
      framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
        (framework.resistanceValueAt framework.conductorI frequency) := by
    rw [bandLaw _ (inputs.1 scale).1, fixedResistance scale]
    rfl
  have limit : Tendsto (fun scale => framework.voltageNoiseValueAt framework.conductorI
      (framework.frequencyRefinementAt frequency scale)) atTop
      (𝓝 (framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
        (framework.resistanceValueAt framework.conductorI frequency))) := by
    simpa only [constant] using (tendsto_const_nhds (f := atTop)
      (x := framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
        (framework.resistanceValueAt framework.conductorI frequency)))
  exact tendsto_nhds_unique inputs.2.2 limit

/-- The current's passband is covered by the classical source regime. The
response vanishes outside it, so no infinite white-noise total is assumed.
Ordinary and angular readouts are tied to the same selected network data. -/
def ContinuousCurrentReadoutAt (framework : ThermalNoiseFramework T) : Prop :=
  framework.continuousCurrentSpectrum.boltzmann = framework.boltzmannConstantValue ∧
    framework.continuousCurrentSpectrum.temperature = framework.temperatureRealValueAt framework.selectedTemperature ∧
    framework.continuousCurrentSpectrum.TransferAt ∧ framework.continuousCurrentSpectrum.FiniteResponseAt ∧
    ∀ frequency, 0 < frequency →
      0 ≤ framework.continuousCurrentSpectrum.resistance (2 * Real.pi * frequency) ∧
      (Complex.normSq (framework.continuousCurrentSpectrum.admittance (2 * Real.pi * frequency)) ≠ 0 →
        framework.selectedFrequencySector (framework.positiveFrequencyLabel frequency) ∧
        framework.frequencyRealValueAt (framework.positiveFrequencyLabel frequency) = frequency ∧
        framework.continuousCurrentSpectrum.resistance (2 * Real.pi * frequency) =
          framework.networkResistanceValueAt framework.selectedNetwork (framework.positiveFrequencyLabel frequency) ∧
        framework.continuousCurrentSpectrum.admittance (2 * Real.pi * frequency) =
          framework.transferAdmittanceValueAt framework.selectedNetwork (framework.positiveFrequencyLabel frequency) ∧
        framework.continuousCurrentSpectrum.voltageDensity frequency =
          framework.networkNoiseValueAt framework.selectedNetwork (framework.positiveFrequencyLabel frequency) ∧
        framework.continuousCurrentSpectrum.ordinaryCurrentDensity frequency =
          framework.measuredCurrentNoiseAt framework.selectedNetwork (framework.positiveFrequencyLabel frequency))

/-- Equations (2)-(3), local spectral representation, and the linear transfer
readout are inputs. Equations (4)-(6) are derived, with a finite-response domain. -/
def GeneralImpedanceCalculation (framework : ThermalNoiseFramework T) : Prop :=
  framework.EstablishedClassicalVoltageNoiseLaw →
    framework.equilibriumImpedanceNetworkAt framework.selectedNetwork framework.selectedTemperature framework.equilibriumRegime →
      framework.ContinuumVoltageRepresentationAt ∧ framework.ContinuousCurrentReadoutAt ∧
      ∀ frequency, framework.selectedFrequencySector frequency →
        (framework.networkCouplingAt frequency).PhysicalAt ∧
          (framework.networkCouplingAt frequency).BalancedAt ∧
          framework.networkResistanceValueAt framework.selectedNetwork frequency =
            (framework.networkImpedanceValueAt framework.selectedNetwork frequency).re ∧
          framework.networkNoiseValueRepresentsFluctuationAt
            (framework.networkNoiseValueAt framework.selectedNetwork frequency) framework.selectedNetwork frequency ∧
          framework.transferAdmittanceSelectedAt framework.selectedNetwork frequency ∧
          framework.measuredCurrentValueRepresentsNoiseAt
            (framework.measuredCurrentNoiseAt framework.selectedNetwork frequency) framework.selectedNetwork frequency ∧
          framework.measuredCurrentNoiseAt framework.selectedNetwork frequency =
            framework.networkNoiseValueAt framework.selectedNetwork frequency *
              Complex.normSq (framework.transferAdmittanceValueAt framework.selectedNetwork frequency)

theorem equilibrium_power_balance_extends_noise_to_general_impedance
    (framework : ThermalNoiseFramework T) (classical : framework.EstablishedClassicalVoltageNoiseLaw)
    (network : framework.equilibriumImpedanceNetworkAt framework.selectedNetwork framework.selectedTemperature framework.equilibriumRegime)
    (calculation : framework.GeneralImpedanceCalculation) :
    (∀ frequency, framework.selectedFrequencySector frequency →
      framework.networkNoiseValueAt framework.selectedNetwork frequency =
        framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
          (framework.networkResistanceValueAt framework.selectedNetwork frequency)) ∧
      ∀ frequency, framework.selectedFrequencySector frequency →
        framework.measuredCurrentNoiseAt framework.selectedNetwork frequency =
          framework.currentNoiseFromTransferAdmittanceAt framework.selectedTemperature frequency framework.selectedNetwork := by
  have reference := framework.the_long_line_band_law_and_local_representation_determine_the_pointwise_spectrum
    classical (calculation classical network).1
  have result (frequency : T.Frequency) (inSector : framework.selectedFrequencySector frequency) :
      framework.networkNoiseValueAt framework.selectedNetwork frequency =
        framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
          (framework.networkResistanceValueAt framework.selectedNetwork frequency) := by
    have inputs := (calculation classical network).2.2 frequency inSector
    have noise := (framework.networkCouplingAt frequency).bidirectional_joule_power_balance_derives_the_real_impedance_noise_law
      inputs.1 framework.boltzmannConstantValue (framework.temperatureRealValueAt framework.selectedTemperature)
      inputs.2.1 (reference frequency inSector)
    change _ = 4 * framework.networkResistanceValueAt framework.selectedNetwork frequency * _ * _
    rw [inputs.2.2.1]
    exact noise
  refine ⟨result, ?_⟩
  intro frequency inSector
  have transfer := ((calculation classical network).2.2 frequency inSector).2.2.2.2.2.2
  rw [transfer, result frequency inSector]
  rfl

def EstablishedGeneralImpedanceAndCurrentNoise (framework : ThermalNoiseFramework T) : Prop :=
  (∀ frequency, framework.selectedFrequencySector frequency →
    framework.networkNoiseValueAt framework.selectedNetwork frequency =
      framework.classicalNoiseFromResistanceAt framework.selectedTemperature frequency
        (framework.networkResistanceValueAt framework.selectedNetwork frequency)) ∧
  (∀ frequency, framework.selectedFrequencySector frequency →
    framework.measuredCurrentNoiseAt framework.selectedNetwork frequency =
      framework.currentNoiseFromTransferAdmittanceAt framework.selectedTemperature frequency framework.selectedNetwork) ∧
  framework.continuousCurrentSpectrum.FiniteResponseAt ∧
  (∀ omega, 0 < omega → framework.continuousCurrentSpectrum.angularCurrentDensity omega =
    (2 / Real.pi) * framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature *
      framework.continuousCurrentSpectrum.responseWeight omega) ∧
  framework.continuousCurrentSpectrum.totalCurrentMeanSquare =
    (2 / Real.pi) * framework.boltzmannConstantValue * framework.temperatureRealValueAt framework.selectedTemperature *
      ∫ omega in Ioi 0, framework.continuousCurrentSpectrum.responseWeight omega

theorem the_selected_network_and_finite_current_readout_derive_equations_four_five_and_six
    (framework : ThermalNoiseFramework T) (classical : framework.EstablishedClassicalVoltageNoiseLaw)
    (network : framework.equilibriumImpedanceNetworkAt framework.selectedNetwork framework.selectedTemperature framework.equilibriumRegime)
    (calculation : framework.GeneralImpedanceCalculation) :
    framework.EstablishedGeneralImpedanceAndCurrentNoise := by
  have pointwise := framework.equilibrium_power_balance_extends_noise_to_general_impedance classical network calculation
  have readout := (calculation classical network).2.1
  have retained := classical
  obtain ⟨_, _, _, _, _, _, _, _, _, formula⟩ := retained
  have source : framework.continuousCurrentSpectrum.ClassicalSourceAt := by
    refine ⟨by rw [readout.1]; exact formula.1, by rw [readout.2.1]; exact formula.2.1, ?_⟩
    intro frequency positive
    have domain := readout.2.2.2.2 frequency positive
    refine ⟨domain.1, ?_⟩
    intro passband
    have identifies := domain.2 passband
    rw [identifies.2.2.2.2.1, identifies.2.2.1, readout.1, readout.2.1]
    exact pointwise.1 _ identifies.1
  have total := framework.continuousCurrentSpectrum.finite_linear_response_gives_equation_six_with_its_integrability_domain
    source readout.2.2.1 readout.2.2.2.1
  refine ⟨pointwise.1, pointwise.2, total.1, ?_, ?_⟩
  · intro omega positive
    simpa only [readout.1, readout.2.1] using framework.continuousCurrentSpectrum.modulus_squared_transfer_and_frequency_jacobian_derive_equation_five
      source readout.2.2.1 omega positive
  · simpa only [readout.1, readout.2.1] using total.2

def CarrierScopeAssessment
    (framework : ThermalNoiseFramework T) : Prop :=
  ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
      framework.carrierCharge ∧
    ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
      framework.carrierNumber ∧
    ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
      framework.carrierMass ∧
    framework.carrierPropertyInfluencesResistance
      framework.carrierCharge framework.conductorI ∧
    framework.carrierPropertyInfluencesResistance
      framework.carrierNumber framework.conductorI ∧
    framework.carrierPropertyInfluencesResistance
      framework.carrierMass framework.conductorI

theorem microscopic_carrier_data_enter_only_through_resistance
    (framework : ThermalNoiseFramework T)
    (assessment : framework.CarrierScopeAssessment) :
    ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
        framework.carrierCharge ∧
      ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
        framework.carrierNumber ∧
      ¬framework.carrierPropertyAppearsExplicitlyInUniversalLaw
        framework.carrierMass ∧
      framework.carrierPropertyInfluencesResistance
        framework.carrierCharge framework.conductorI ∧
      framework.carrierPropertyInfluencesResistance
        framework.carrierNumber framework.conductorI ∧
      framework.carrierPropertyInfluencesResistance
        framework.carrierMass framework.conductorI :=
  assessment

/--
Physical Review p. 113: Nyquist introduces a gas-filled semi-infinite tube,
closed by a weightless inflexible piston forming an ideal nondissipative
telephone receiver. The receiver can be chosen to present the same resistance
as the conductor at the selected frequency.
-/
def GasReceiverAnalogySetup
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.gasAtTemperature framework.selectedGas
      framework.selectedTemperature ∧
    framework.semiInfiniteTubeContainsGas framework.selectedGas ∧
      framework.weightlessInflexiblePiston framework.selectedPiston ∧
        framework.pistonFormsReceiverDiaphragm
            framework.selectedPiston framework.selectedReceiver ∧
          framework.receiverIsIdealNondissipative
              framework.selectedReceiver ∧
            framework.receiverHasNoMagneticLeakage
              framework.selectedReceiver ∧
              framework.receiverMechanicalImpedanceComesFromGas
                framework.selectedReceiver framework.selectedGas ∧
                framework.selectedFrequencySector
                  framework.selectedFrequency ∧
                  framework.receiverElectricalImpedanceMatchesConductorResistanceAt
                    framework.selectedReceiver framework.conductorI
                      framework.selectedFrequency

def GasReceiverEquilibriumCalculation
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.GasReceiverAnalogySetup →
    framework.gasBombardmentProducesReceiverEmfAt
        framework.selectedGas framework.selectedReceiver
          framework.selectedFrequency ∧
      framework.receiverEmfInStatisticalEquilibriumWithConductorNoiseAt
        framework.selectedReceiver framework.conductorI
          framework.selectedFrequency

/--
Nyquist says a kinetic-theory calculation should be possible, but does not
perform it and explicitly says it would not be as direct as the transmission
line derivation.
-/
def KineticTheoryAlternativeAssessment
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.GasReceiverAnalogySetup →
    framework.kineticTheoryGasCalculationExpectedAt
        framework.selectedGas framework.selectedReceiver
          framework.selectedFrequency ∧
      ¬framework.kineticTheoryGasCalculationCompletedAt
        framework.selectedGas framework.selectedReceiver
          framework.selectedFrequency ∧
        ¬framework.kineticTheoryGasCalculationAsDirectAsTransmissionLineAt
          framework.selectedGas framework.selectedReceiver
            framework.selectedFrequency

def EstablishedQualifiedGasReceiverAnalogy
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.GasReceiverAnalogySetup ∧
    framework.gasBombardmentProducesReceiverEmfAt
        framework.selectedGas framework.selectedReceiver
          framework.selectedFrequency ∧
      framework.receiverEmfInStatisticalEquilibriumWithConductorNoiseAt
        framework.selectedReceiver framework.conductorI
          framework.selectedFrequency ∧
        framework.kineticTheoryGasCalculationExpectedAt
          framework.selectedGas framework.selectedReceiver
            framework.selectedFrequency ∧
          ¬framework.kineticTheoryGasCalculationCompletedAt
            framework.selectedGas framework.selectedReceiver
              framework.selectedFrequency ∧
            ¬framework.kineticTheoryGasCalculationAsDirectAsTransmissionLineAt
              framework.selectedGas framework.selectedReceiver
                framework.selectedFrequency

theorem gas_receiver_equilibrium_and_scope_retain_qualified_kinetic_theory_analogy
    (framework : ThermalNoiseFramework T)
    (setup : framework.GasReceiverAnalogySetup)
    (equilibrium : framework.GasReceiverEquilibriumCalculation)
    (alternative : framework.KineticTheoryAlternativeAssessment) :
    framework.EstablishedQualifiedGasReceiverAnalogy := by
  have equilibriumResult := equilibrium setup
  have alternativeResult := alternative setup
  exact
    ⟨setup, equilibriumResult.1, equilibriumResult.2,
      alternativeResult.1, alternativeResult.2.1,
      alternativeResult.2.2⟩

/-- Selected formula data refer to the same conductor, temperature, and spectral convention. -/
def PlanckReadoutIdentificationAt
    (framework : ThermalNoiseFramework T) : Prop :=
  framework.planckReplacementFormulaReadout.selectedFrequency =
      framework.selectedFrequency ∧
    framework.planckReplacementFormulaReadout.selectedFrequencySector =
        framework.selectedFrequencySector ∧
      framework.planckReplacementFormulaReadout.planckConstantValue =
          framework.planckConstantValue ∧
        framework.planckReplacementFormulaReadout.boltzmannConstantValue =
            framework.boltzmannConstantValue ∧
          framework.planckReplacementFormulaReadout.temperatureValue =
              framework.temperatureRealValueAt framework.selectedTemperature ∧
            (∀ frequency,
              framework.planckReplacementFormulaReadout.frequencyValueAt
                    frequency = framework.frequencyRealValueAt frequency ∧
                framework.planckReplacementFormulaReadout.intervalWidthValueAt
                    frequency =
                  framework.frequencyIntervalWidthValueAt frequency ∧
                  framework.planckReplacementFormulaReadout.resistanceValueAt
                      frequency =
                    framework.resistanceRealValueAt
                      (framework.resistanceValueAt
                        framework.conductorI frequency) ∧
                    framework.planckReplacementFormulaReadout.thermalOscillatorEnergyValueAt
                          frequency =
                      framework.planckOscillatorEnergyRealValueAt
                        framework.selectedTemperature frequency ∧
                      framework.planckReplacementFormulaReadout.alternativeVoltageNoiseSpectralDensityValueAt
                            frequency =
                        framework.voltageNoiseSpectralDensityRealValueAt
                          (framework.planckVoltageNoiseValueAt
                            framework.conductorI frequency)
                          frequency)

/-- The literal print and the reconstructed substitution are both retained.
They are not equated, and neither is identified with the classical law. -/
def PrintedEquationsSevenAndEightPlanckNoiseFormula (framework : ThermalNoiseFramework T) : Prop :=
  framework.PlanckReadoutIdentificationAt ∧ framework.planckReplacementFormulaReadout.SourceFormulaAt

theorem printed_planck_formula_excludes_half_quantum_zero_point
    (framework : ThermalNoiseFramework T)
    (formula : framework.PrintedEquationsSevenAndEightPlanckNoiseFormula) :
    ¬framework.planckReplacementFormulaReadout.IncludesHalfQuantumZeroPointAt :=
  framework.planckReplacementFormulaReadout.equation_seven_excludes_a_positive_half_quantum_zero_point
    formula.2.1 formula.2.2.1

/-- Equation (7) is an imported oscillator-energy evaluation. The continuum
power correspondence, literal equation (8), and experimental assessment are
separate inputs; the substituted voltage spectrum is not supplied. -/
def PlanckReplacementCalculation (framework : ThermalNoiseFramework T) : Prop :=
  framework.EstablishedClassicalVoltageNoiseLaw →
    framework.PlanckReadoutIdentificationAt ∧ framework.planckReplacementFormulaReadout.ReplacementInputsAt ∧
      ∀ frequency, framework.selectedFrequencySector frequency →
        framework.planckEnergyReplacementAppliedAt framework.conductorI frequency ∧
          (framework.zeroPointContributionIncludedInPaperFormulaAt framework.conductorI frequency ↔
            framework.planckReplacementFormulaReadout.zeroPointEnergyContributionValueAt frequency ≠ 0) ∧
          ¬framework.classicalAndPlanckPredictionsExperimentallyDistinguishableAt
            framework.conductorI frequency framework.equilibriumRegime

theorem planck_calculation_retains_printed_equations_seven_and_eight
    (framework : ThermalNoiseFramework T) (classical : framework.EstablishedClassicalVoltageNoiseLaw)
    (calculation : framework.PlanckReplacementCalculation) :
    framework.PrintedEquationsSevenAndEightPlanckNoiseFormula := by
  have inputs := calculation classical
  exact ⟨inputs.1, framework.planckReplacementFormulaReadout.mode_energy_and_matched_power_derive_the_substitution_without_relabeling_the_print inputs.2.1⟩

theorem planck_replacement_retains_nyquists_experimental_qualification
    (framework : ThermalNoiseFramework T) (classical : framework.EstablishedClassicalVoltageNoiseLaw)
    (formula : framework.PrintedEquationsSevenAndEightPlanckNoiseFormula)
    (calculation : framework.PlanckReplacementCalculation) :
    framework.PrintedEquationsSevenAndEightPlanckNoiseFormula ∧
      ∀ frequency, framework.selectedFrequencySector frequency →
        framework.planckVoltageNoiseValueAt framework.conductorI frequency =
          framework.planckNoiseFromResistanceAt framework.selectedTemperature frequency
            (framework.resistanceValueAt framework.conductorI frequency) ∧
          ¬framework.zeroPointContributionIncludedInPaperFormulaAt framework.conductorI frequency ∧
          ¬framework.classicalAndPlanckPredictionsExperimentallyDistinguishableAt
            framework.conductorI frequency framework.equilibriumRegime := by
  have inputs := calculation classical
  obtain ⟨_selected, sector, planck, boltzmann, temperature, identifies⟩ := inputs.1
  refine ⟨formula, ?_⟩
  intro frequency inSector
  have readoutSector : framework.planckReplacementFormulaReadout.selectedFrequencySector frequency := by
    rw [sector]
    exact inSector
  have prediction := framework.planckReplacementFormulaReadout.mode_energy_and_matched_power_determine_the_substituted_density
      inputs.2.1.2.1 inputs.2.1.2.2.2.1 frequency readoutSector
  rw [(identifies frequency).2.2.2.2, (identifies frequency).2.2.1,
    (identifies frequency).1, planck, boltzmann, temperature] at prediction
  have zeroPoint := inputs.2.1.2.2.2.2 frequency readoutSector
  refine ⟨prediction, ?_, (inputs.2.2 frequency inSector).2.2⟩
  intro included
  exact ((inputs.2.2 frequency inSector).2.1.mp included) zeroPoint

def toEquilibriumNoiseDissipationContext
    (framework : ThermalNoiseFramework T) :
    EquilibriumNoiseDissipationContext
      T.Conductor T.Regime T.Temperature T.Frequency Unit
        Real Real where
  validity := framework.validity
  selectedSystem := framework.conductorI
  selectedRegime := framework.equilibriumRegime
  selectedTemperature := framework.selectedTemperature
  selectedForce := ()
  selectedFrequencySector := framework.selectedFrequencySector
  dissipationValueAt := framework.resistanceValueAt
  noiseValueAt := fun conductor _ frequency =>
    framework.voltageNoiseValueAt conductor frequency
  noisePredictedFromDissipationAt :=
    framework.classicalNoiseFromResistanceAt
  equilibriumAt := framework.thermalEquilibriumAt
  linearDissipativeAt := fun conductor regime =>
    framework.pureResistanceAt conductor regime ∧
      framework.linearDissipativeAt conductor regime
  generalizedForceFor := fun _ conductor =>
    conductor = framework.conductorI
  spontaneousEquilibriumFluctuationAt := fun conductor _ regime =>
    framework.thermalVoltageFluctuationsAt conductor regime
  dissipationValueRepresentsAt :=
    framework.resistanceValueRepresentsDissipationAt
  noiseValueRepresentsAt := fun value conductor _ frequency =>
    framework.voltageNoiseValueRepresentsFluctuationAt
      value conductor frequency
  noiseValueConventionAt := fun value conductor _ frequency =>
    framework.oneSidedPositiveFrequencyVoltageSpectrumAt
      value conductor frequency
  dissipationCalculation := fun _ =>
    framework.ResistanceReadoutCalculation
  equilibriumNoiseCalculation := fun _ =>
    framework.EstablishedFrequencyLocalEquilibrium ∧
      framework.MatchedTransmissionLineSetup ∧
        framework.ModeCountingCalculation ∧
          framework.CircuitNoiseReadoutCalculation
  noiseDissipationRelationCalculation := fun _ =>
    framework.EstablishedFrequencyLocalEquilibrium ∧
      framework.MatchedTransmissionLineSetup ∧
        framework.ModeCountingCalculation ∧
          framework.ClassicalNoiseRelationCalculation

def equilibriumNoiseDissipationModel
    (framework : ThermalNoiseFramework T) :
    EquilibriumNoiseDissipationCalculationModel
      T.Conductor T.Regime T.Temperature T.Frequency Unit
        Real Real :=
  framework.toEquilibriumNoiseDissipationContext.calculationModel

theorem equilibrium_noise_dissipation_model_retains_exact_paper_semantics
    (framework : ThermalNoiseFramework T) :
    framework.toEquilibriumNoiseDissipationContext
      |>.SelectedEquilibriumNoiseDissipationSemanticsAt
        framework.equilibriumNoiseDissipationModel :=
  rfl

/--
Nyquist's paper-local interpretation separates the classical spectral model
from the equilibrium circuit theory using the matched-line construction and
from the represented pure resistive conductor with thermal voltage
fluctuations.

Primary-source anchors: sections 1-3 for equal-temperature balance and the
matched transmission line; sections 4-5 for resistance and voltage-noise
readouts.
-/
def toEquilibriumNoiseDissipationInterpretation
    (framework : ThermalNoiseFramework T) :
    EquilibriumNoiseDissipationInterpretation
      NyquistNoiseTheory NyquistNoiseWorld
      T.Conductor T.Regime T.Temperature T.Frequency Unit
        Real Real where
  theoryUsesNoiseDissipationModel := fun theory calculation =>
    theory = .classicalEquilibriumCircuitTheory ∧
      calculation = framework.equilibriumNoiseDissipationModel ∧
        framework.EqualTemperatureExchangeSetup ∧
          framework.MatchedTransmissionLineSetup
  noiseDissipationModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedPureResistiveConductor ∧
        calculation = framework.equilibriumNoiseDissipationModel ∧
          framework.pureResistanceAt
              framework.conductorI framework.equilibriumRegime ∧
            framework.linearDissipativeAt
                framework.conductorI framework.equilibriumRegime ∧
              framework.thermalVoltageFluctuationsAt
                framework.conductorI framework.equilibriumRegime
  theoryClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim

/--
Raw source premises that realize Nyquist's derivation. The token requires the
second-law frequency-balance calculation and matched-line mode-counting route,
not merely a completed voltage-noise law.
-/
def NyquistNoiseDissipationDerivationObtains
    (framework : ThermalNoiseFramework T) :
    NyquistNoiseDissipationDerivation → Prop
  | .secondLawFilterAndTransmissionLineModes =>
      framework.pureResistanceAt
          framework.conductorI framework.equilibriumRegime ∧
        framework.linearDissipativeAt
            framework.conductorI framework.equilibriumRegime ∧
          framework.thermalVoltageFluctuationsAt
              framework.conductorI framework.equilibriumRegime ∧
            framework.EqualTemperatureExchangeSetup ∧
              framework.FrequencyBalanceCalculation ∧
                framework.MatchedTransmissionLineSetup ∧
                  framework.ModeCountingCalculation ∧
                    framework.ResistanceReadoutCalculation ∧
                      framework.CircuitNoiseReadoutCalculation ∧
                        framework.ClassicalNoiseRelationCalculation

theorem nyquist_inputs_make_shared_noise_dissipation_route_applicable
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt
        framework.equilibriumNoiseDissipationModel := by
  let context := framework.toEquilibriumNoiseDissipationContext
  exact
    context.setup_calculations_and_bridges_make_route_applicable
    framework.equilibrium_noise_dissipation_model_retains_exact_paper_semantics
    ⟨equilibrium.1.1, equilibrium.1.2.2.2.2.1,
      ⟨pureResistance, linear⟩, rfl, fluctuations,
      ⟨framework.selectedFrequency, line.1⟩⟩
    resistance
    ⟨equilibrium, line, modes, noise⟩
    ⟨equilibrium, line, modes, relation⟩
    (fun supplied => supplied)
    (fun supplied => by
      rcases supplied with
        ⟨frequencyEquilibrium, lineSetup, modeCalculation,
          noiseCalculation⟩
      exact
        fun frequency inSector =>
          (noiseCalculation
            (framework.equipartition_and_line_geometry_derive_the_mode_counting_result frequencyEquilibrium lineSetup modeCalculation)
              frequency inSector).1)
    (fun supplied => by
      rcases supplied with
        ⟨frequencyEquilibrium, lineSetup, modeCalculation,
          noiseCalculation⟩
      exact
        fun frequency inSector =>
          (noiseCalculation
            (framework.equipartition_and_line_geometry_derive_the_mode_counting_result frequencyEquilibrium lineSetup modeCalculation)
              frequency inSector).2)
    (fun supplied => by
      rcases supplied with
        ⟨frequencyEquilibrium, lineSetup, modeCalculation,
          relationCalculation⟩
      exact
        (framework.the_computed_line_limit_and_actual_voltage_readout_derive_the_classical_relation
          (framework.equipartition_and_line_geometry_derive_the_mode_counting_result frequencyEquilibrium lineSetup modeCalculation) relationCalculation).1)

/-
Source: Physical Review 32 (1928), pp. 110-112. The filter argument first
establishes balance in every frequency interval; the matched transmission
line then supplies the mode count and classical voltage-noise relation.
-/
theorem nyquist_raw_source_inputs_make_shared_noise_dissipation_route_applicable
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (exchangeSetup : framework.EqualTemperatureExchangeSetup)
    (balanceCalculation : framework.FrequencyBalanceCalculation)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt framework.equilibriumNoiseDissipationModel := by
  have equilibrium :=
    framework.second_law_filter_argument_yields_frequency_local_balance
      exchangeSetup balanceCalculation
  exact
    framework.nyquist_inputs_make_shared_noise_dissipation_route_applicable
      pureResistance linear fluctuations equilibrium line modes resistance
        noise relation

/--
Nyquist's raw circuit argument realizes the source-sensitive structural
explanation without assuming a completed shared relation.
-/
theorem
    nyquist_raw_source_inputs_realize_source_structural_noise_dissipation_explanation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (exchangeSetup : framework.EqualTemperatureExchangeSetup)
    (balanceCalculation : framework.FrequencyBalanceCalculation)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectSourceStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel
          .secondLawFilterAndTransmissionLineModes
            framework.NyquistNoiseDissipationDerivationObtains := by
  have applicable :=
    framework
      |>.nyquist_raw_source_inputs_make_shared_noise_dissipation_route_applicable
        pureResistance linear fluctuations exchangeSetup balanceCalculation
          line modes resistance noise relation
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.source_derivation_and_applicable_route_realize_structural_noise_dissipation_explanation
        .secondLawFilterAndTransmissionLineModes
          framework.NyquistNoiseDissipationDerivationObtains
            ⟨pureResistance, linear, fluctuations, exchangeSetup,
              balanceCalculation, line, modes, resistance, noise, relation⟩
                applicable

/--
Nyquist 1928, pp. 110-112: equal-temperature frequency-local balance,
matched-line mode counting, resistance and one-sided voltage-noise readouts,
and the classical relation calculation directly realize the shared structural
explanation. No established shared relation or later Planck replacement is
used.
-/
theorem nyquist_source_inputs_realize_structural_noise_dissipation_explanation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel :=
  framework.toEquilibriumNoiseDissipationContext
    |>.applicable_route_realizes_structural_noise_dissipation_explanation
      (framework.nyquist_inputs_make_shared_noise_dissipation_route_applicable
        pureResistance linear fluctuations equilibrium line modes resistance
          noise relation)

theorem nyquist_classical_law_realizes_shared_noise_dissipation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.EstablishedEquilibriumNoiseDissipationAt
        framework.equilibriumNoiseDissipationModel := by
  have sharedSetup :
      framework.equilibriumNoiseDissipationModel.Setup :=
    ⟨equilibrium.1.1, equilibrium.1.2.2.2.2.1,
      ⟨pureResistance, linear⟩, rfl, fluctuations,
      ⟨framework.selectedFrequency, line.1⟩⟩
  have noiseReadout :
      framework.equilibriumNoiseDissipationModel.NoiseReadout := by
    intro frequency inSector
    exact
      (noise (framework.equipartition_and_line_geometry_derive_the_mode_counting_result equilibrium line modes) frequency inSector).1
  have conventionReadout :
      framework.equilibriumNoiseDissipationModel.NoiseConventionReadout := by
    intro frequency inSector
    exact
      (noise (framework.equipartition_and_line_geometry_derive_the_mode_counting_result equilibrium line modes) frequency inSector).2
  have frequencyRelation :
      framework.equilibriumNoiseDissipationModel.FrequencyScopedRelation :=
    (framework.the_computed_line_limit_and_actual_voltage_readout_derive_the_classical_relation (framework.equipartition_and_line_geometry_derive_the_mode_counting_result equilibrium line modes) relation).1
  exact
    ⟨framework
        |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
      sharedSetup,
      resistance,
      ⟨equilibrium, line, modes, noise⟩,
      ⟨equilibrium, line, modes, relation⟩,
      resistance,
      noiseReadout,
      conventionReadout,
      frequencyRelation⟩

/--
Nyquist's complete equilibrium, transmission-line, mode-counting, circuit-
readout, convention, and frequency-local balance route realizes a structural
explanation of the represented one-sided voltage-noise relation. This does not
make dissipation a causal mechanism or turn the calculated spectrum into an
observed record.
-/
theorem nyquist_classical_law_realizes_structural_noise_dissipation_explanation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_realizes_structural_noise_dissipation_explanation
      (framework.nyquist_classical_law_realizes_shared_noise_dissipation
        pureResistance linear fluctuations equilibrium line modes resistance
          noise relation)

/--
Nyquist 1928, pp. 110-112 and Eq. (1): the second-law filter argument makes
equilibrium balance frequency-local, while mode counting and the circuit
readout identify the represented one-sided voltage-noise value at an actual
frequency. This theorem exposes that inhabited route without importing the
later Planck replacement.
-/
theorem nyquist_route_exhibits_nonvacuous_shared_noise_dissipation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.equilibriumNoiseDissipationModel
      |>.NonvacuousEquilibriumNoiseDissipationAt :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exhibits_nonvacuous_frequency_resolved_route
      (framework.nyquist_classical_law_realizes_shared_noise_dissipation
        pureResistance linear fluctuations equilibrium line modes resistance
          noise relation)

/--
The shared result retains Nyquist's one-sided positive-frequency mean-square
voltage spectrum rather than treating its noise value as convention-free.

Primary-source anchors: Physical Review pp. 112-113 for the interval `nu` to
`nu + dnu`, the positive-frequency current integral, and the Planck replacement.
-/
theorem shared_relation_retains_one_sided_positive_frequency_voltage_spectrum
    (framework : ThermalNoiseFramework T)
    (established :
      framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          framework.equilibriumNoiseDissipationModel) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.oneSidedPositiveFrequencyVoltageSpectrumAt
          (framework.voltageNoiseValueAt framework.conductorI frequency)
          framework.conductorI frequency :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exposes_selected_noise_value_convention established

theorem nyquist_inputs_establish_theory_model_grounding
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (exchangeSetup : framework.EqualTemperatureExchangeSetup)
    (line : framework.MatchedTransmissionLineSetup) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundingAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .classicalEquilibriumCircuitTheory
        .selectedPureResistiveConductor
        framework.equilibriumNoiseDissipationModel := by
  have theoryUse :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.theoryUsesNoiseDissipationModel
          .classicalEquilibriumCircuitTheory
          framework.equilibriumNoiseDissipationModel :=
    ⟨rfl, rfl, exchangeSetup, line⟩
  have represents :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.noiseDissipationModelRepresentsWorld
          framework.equilibriumNoiseDissipationModel
          .selectedPureResistiveConductor :=
    ⟨rfl, rfl,
      pureResistance, linear, fluctuations⟩
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.theory_model_inputs_establish_grounding
        framework.toEquilibriumNoiseDissipationInterpretation
        .classicalEquilibriumCircuitTheory
        .selectedPureResistiveConductor
        framework.equilibriumNoiseDissipationModel
        ⟨framework
            |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
          ⟨exchangeSetup.1, exchangeSetup.2.2.2.2.1,
            ⟨pureResistance, linear⟩, rfl, fluctuations,
            ⟨framework.selectedFrequency, line.1⟩⟩⟩
        theoryUse represents
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem nyquist_route_establishes_theory_model_grounded_noise_dissipation
    (framework : ThermalNoiseFramework T)
    (pureResistance :
      framework.pureResistanceAt
        framework.conductorI framework.equilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductorI framework.equilibriumRegime)
    (fluctuations :
      framework.thermalVoltageFluctuationsAt
        framework.conductorI framework.equilibriumRegime)
    (equilibrium : framework.EstablishedFrequencyLocalEquilibrium)
    (line : framework.MatchedTransmissionLineSetup)
    (modes : framework.ModeCountingCalculation)
    (resistance : framework.ResistanceReadoutCalculation)
    (noise : framework.CircuitNoiseReadoutCalculation)
    (relation : framework.ClassicalNoiseRelationCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .classicalEquilibriumCircuitTheory
        .selectedPureResistiveConductor
        framework.equilibriumNoiseDissipationModel := by
  have established :=
    framework.nyquist_classical_law_realizes_shared_noise_dissipation
      pureResistance linear fluctuations equilibrium line modes resistance
        noise relation
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.established_relation_and_grounding_establish_theory_model_grounded_relation
        framework.toEquilibriumNoiseDissipationInterpretation
        established
        (framework
          |>.nyquist_inputs_establish_theory_model_grounding
            pureResistance linear fluctuations equilibrium.1 line)

theorem grounded_nyquist_relation_transfers_every_shared_claim
    (framework : ThermalNoiseFramework T)
    (grounded :
      framework.toEquilibriumNoiseDissipationContext
        |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
          framework.toEquilibriumNoiseDissipationInterpretation
          .classicalEquilibriumCircuitTheory
          .selectedPureResistiveConductor
          framework.equilibriumNoiseDissipationModel) :
    ∀ claim : EquilibriumNoiseDissipationClaim,
      (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.theoryEntails
            (equilibriumNoiseDissipationTheoryAt
              NyquistNoiseTheory.classicalEquilibriumCircuitTheory
              framework.equilibriumNoiseDissipationModel)
            claim ()) ∧
        (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.trueIn
            (equilibriumNoiseDissipationWorldAt
              NyquistNoiseWorld.selectedPureResistiveConductor
              framework.equilibriumNoiseDissipationModel)
            claim ()) :=
  framework.toEquilibriumNoiseDissipationContext
    |>.grounded_relation_transfers_all_claims_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedEquationOneModel where
  intervalWidth : Real
  resistance : Real
  boltzmannConstant : Real
  temperature : Real
  voltageNoiseSpectralDensity : Real

def hasNamedClassicalNoiseRelation
    (model : ReducedEquationOneModel) : Prop :=
  0 < model.boltzmannConstant ∧
    0 < model.temperature ∧
      0 < model.intervalWidth ∧ 0 ≤ model.resistance

def realizesEquationOne
    (model : ReducedEquationOneModel) : Prop :=
  0 < model.boltzmannConstant ∧
    0 < model.temperature ∧
      0 < model.intervalWidth ∧
        0 ≤ model.resistance ∧
          model.voltageNoiseSpectralDensity * model.intervalWidth =
            4 * model.resistance * model.boltzmannConstant *
              model.temperature * model.intervalWidth

def wrongEquationOneModel : ReducedEquationOneModel where
  intervalWidth := 1
  resistance := 1
  boltzmannConstant := 1
  temperature := 1
  voltageNoiseSpectralDensity := 0

theorem named_classical_noise_relation_does_not_supply_equation_one :
    hasNamedClassicalNoiseRelation wrongEquationOneModel ∧
      ¬realizesEquationOne wrongEquationOneModel := by
  norm_num [hasNamedClassicalNoiseRelation, realizesEquationOne,
    wrongEquationOneModel]

structure ReducedGasReceiverModel where
  temperature : Real
  receiverResistance : Real
  gasBombardmentNoise : Real
  conductorNoise : Real
  kineticTheoryEvaluationCount : Nat
  kineticTheoryPrediction : Real

def gasReceiverEquilibriumRetained
    (model : ReducedGasReceiverModel) : Prop :=
  0 < model.temperature ∧
    0 ≤ model.receiverResistance ∧
      0 ≤ model.gasBombardmentNoise ∧
        model.gasBombardmentNoise = model.conductorNoise

def kineticTheoryCalculationCompleted
    (model : ReducedGasReceiverModel) : Prop :=
  0 < model.kineticTheoryEvaluationCount ∧
    model.kineticTheoryPrediction = model.gasBombardmentNoise

def equilibriumWithoutKineticCalculation : ReducedGasReceiverModel :=
  { temperature := 1
    receiverResistance := 1
    gasBombardmentNoise := 1
    conductorNoise := 1
    kineticTheoryEvaluationCount := 0
    kineticTheoryPrediction := 0 }

theorem gas_receiver_equilibrium_does_not_supply_completed_kinetic_theory_calculation :
    gasReceiverEquilibriumRetained equilibriumWithoutKineticCalculation ∧
      ¬kineticTheoryCalculationCompleted
        equilibriumWithoutKineticCalculation := by
  norm_num [gasReceiverEquilibriumRetained,
    kineticTheoryCalculationCompleted, equilibriumWithoutKineticCalculation]

end Countermodels

end ThermalNoiseFramework

end

end PhysicsLogic.Papers.Nyquist1928
