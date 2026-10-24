import PhysicsLogic.Framework.ControlledResonanceModelTest
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.Measurement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# Formal Logic of Pound and Rebka 1960

This module parses the reported terrestrial gravitational-redshift
experiment. The argument separates apparatus preparation, Doppler
calibration, temperature and monitor controls, source-absorber reversal,
the assumption that the inherent source-absorber offset is unchanged by
reversal, the extracted two-way shift, the Einstein prediction, and their
finite-uncertainty agreement.

The checked conclusion supports the selected redshift model. It does not turn
one experiment into exact local position invariance or a proof of a complete
equivalence principle.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PoundRebka1960

open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Framework

universe
  uTheory uModel uEvidence uSource uAbsorber uDetector uDirection uBaseline
  uRecord uShift uRatio uUncertainty uTemperature uCalibration uControl uRegime

/-- Pound-Rebka's source derivation is not Hughes's nuclear anisotropy argument. -/
inductive PoundRebkaControlledResonanceDerivation where
  | dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement

/-!
The following count-response reconstruction is grounded in pp. 338-341 of
the original experiment and pp. 274-275 of the cited Pound-Rebka temperature
paper. The mass-change explanation is separately attributed to Josephson,
PRL 4 (1960), pp. 341-342. Response and lattice representation, local
approximations, and the sampling law remain explicit physical/analytic inputs.
-/
namespace ExperimentalInference

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- Counts in the two quarter-cycle gates, with their own live exposures. -/
structure GatedCounts where
  towardCount : Nat
  awayCount : Nat
  towardExposure : Real
  awayExposure : Real

namespace GatedCounts

def ValidAt (counts : GatedCounts) : Prop :=
  0 < counts.towardExposure ∧ 0 < counts.awayExposure

def contrast (counts : GatedCounts) : Real :=
  counts.towardCount / counts.towardExposure - counts.awayCount / counts.awayExposure

theorem equal_exposures_reduce_rate_contrast_to_count_difference
    (counts : GatedCounts) (equal : counts.towardExposure = counts.awayExposure) :
    counts.contrast = ((counts.towardCount : Real) - counts.awayCount) / counts.towardExposure := by
  rw [contrast, ← equal, sub_div]

end GatedCounts

/-- A measured transmission profile; no Lorentzian line shape is assumed. -/
structure ResonantResponse where
  sourceDensity : Real -> Real
  absorberTransmission : Real -> Real
  incidentFlux : Real
  backgroundRate : Real
  modulationDopplerAmplitude : Real
  lineWidth : Real

namespace ResonantResponse

def rate (response : ResonantResponse) (detuning : Real) : Real :=
  response.backgroundRate + response.incidentFlux *
    ∫ frequency, response.sourceDensity frequency * response.absorberTransmission (frequency + detuning)

/-- The two quarter-cycle gates are centered at opposite maximum velocities. -/
def towardGate (response : ResonantResponse) (detuning : Real) : Real :=
  (2 / Real.pi) * ∫ phase in (-Real.pi / 4)..(Real.pi / 4),
    response.rate (detuning + response.modulationDopplerAmplitude * Real.cos phase)

def awayGate (response : ResonantResponse) (detuning : Real) : Real :=
  (2 / Real.pi) * ∫ phase in (-Real.pi / 4)..(Real.pi / 4),
    response.rate (detuning - response.modulationDopplerAmplitude * Real.cos phase)

def contrast (response : ResonantResponse) (detuning : Real) : Real :=
  response.towardGate detuning - response.awayGate detuning

def zeroContrast (response : ResonantResponse) : Real := response.contrast 0

def slope (response : ResonantResponse) : Real := deriv response.contrast 0

def linearRemainder (response : ResonantResponse) (detuning : Real) : Real :=
  response.contrast detuning - response.zeroContrast - response.slope * detuning

def PhysicalAt (response : ResonantResponse) : Prop :=
  0 < response.incidentFlux ∧ 0 ≤ response.backgroundRate ∧
    0 < response.modulationDopplerAmplitude ∧ 0 < response.lineWidth ∧
    (∀ frequency, 0 ≤ response.sourceDensity frequency) ∧
    Integrable response.sourceDensity ∧ (∫ frequency, response.sourceDensity frequency) = 1 ∧
    (∀ frequency, 0 ≤ response.absorberTransmission frequency ∧ response.absorberTransmission frequency ≤ 1)

def ResponseDomainAt (response : ResonantResponse) (detuning : Real) : Prop :=
  (∀ shift, Integrable (fun frequency =>
    response.sourceDensity frequency * response.absorberTransmission (frequency + shift))) ∧
    IntervalIntegrable (fun phase => response.rate (detuning + response.modulationDopplerAmplitude * Real.cos phase))
      volume (-Real.pi / 4) (Real.pi / 4) ∧
    IntervalIntegrable (fun phase => response.rate (detuning - response.modulationDopplerAmplitude * Real.cos phase))
      volume (-Real.pi / 4) (Real.pi / 4) ∧
    HasDerivAt response.contrast response.slope 0

theorem the_transmitted_rate_is_nonnegative
    (response : ResonantResponse) (physical : response.PhysicalAt) (detuning : Real) :
    0 ≤ response.rate detuning := by
  unfold rate
  exact add_nonneg physical.2.1 (mul_nonneg physical.1.le (integral_nonneg (fun frequency =>
    mul_nonneg (physical.2.2.2.2.1 frequency) (physical.2.2.2.2.2.2.2 _).1)))

end ResonantResponse

/-- The known calibration inputs are opposite first-order Doppler shifts. -/
structure OppositeDopplerCalibration where
  appliedSpeed : Real
  lightSpeed : Real
  positive : GatedCounts
  negative : GatedCounts

namespace OppositeDopplerCalibration

/-- The source's first-order Doppler convention; higher-order corrections
belong to the calibration error, not to an exact odd relativistic law. -/
def shift (calibration : OppositeDopplerCalibration) : Real := calibration.appliedSpeed / calibration.lightSpeed

def PhysicalDopplerAt (calibration : OppositeDopplerCalibration) : Prop :=
  0 < calibration.lightSpeed ∧ 0 < calibration.appliedSpeed ∧ calibration.appliedSpeed < calibration.lightSpeed

def gain (calibration : OppositeDopplerCalibration) : Real :=
  (calibration.positive.contrast - calibration.negative.contrast) / (2 * calibration.shift)

def centralContrast (calibration : OppositeDopplerCalibration) : Real :=
  (calibration.positive.contrast + calibration.negative.contrast) / 2

def centralShiftEstimate (calibration : OppositeDopplerCalibration) : Real :=
  calibration.centralContrast / calibration.gain

def ValidAt (calibration : OppositeDopplerCalibration) : Prop :=
  0 < calibration.shift ∧ calibration.positive.ValidAt ∧ calibration.negative.ValidAt ∧ calibration.gain ≠ 0

def AffineResponseAt (calibration : OppositeDopplerCalibration)
    (slope center offset positiveResidual negativeResidual : Real) : Prop :=
  calibration.positive.contrast = slope * (center + calibration.shift) + offset + positiveResidual ∧
    calibration.negative.contrast = slope * (center - calibration.shift) + offset + negativeResidual

theorem opposite_doppler_differences_compute_the_gain_and_its_residual
    (calibration : OppositeDopplerCalibration) (nonzero : calibration.shift ≠ 0)
    (slope center offset positiveResidual negativeResidual : Real)
    (response : calibration.AffineResponseAt slope center offset positiveResidual negativeResidual) :
    calibration.gain = slope + (positiveResidual - negativeResidual) / (2 * calibration.shift) := by
  rw [gain, response.1, response.2]
  field_simp
  ring

theorem the_doppler_sum_retains_the_center_and_common_offset
    (calibration : OppositeDopplerCalibration)
    (slope center offset positiveResidual negativeResidual : Real)
    (response : calibration.AffineResponseAt slope center offset positiveResidual negativeResidual) :
    calibration.centralContrast = slope * center + offset + (positiveResidual + negativeResidual) / 2 := by
  rw [centralContrast, response.1, response.2]
  ring

theorem exact_opposite_doppler_calibration_does_not_remove_an_unknown_zero_offset
    (calibration : OppositeDopplerCalibration) (nonzero : calibration.shift ≠ 0)
    (slope center offset : Real) (sensitive : slope ≠ 0)
    (response : calibration.AffineResponseAt slope center offset 0 0) :
    calibration.gain = slope ∧ calibration.centralShiftEstimate = center + offset / slope := by
  have gainValue := calibration.opposite_doppler_differences_compute_the_gain_and_its_residual
    nonzero slope center offset 0 0 response
  have centerValue := calibration.the_doppler_sum_retains_the_center_and_common_offset slope center offset 0 0 response
  simp only [sub_self, zero_div, add_zero] at gainValue
  refine ⟨gainValue, ?_⟩
  rw [centralShiftEstimate, centerValue, gainValue]
  field_simp
  ring

end OppositeDopplerCalibration

/-- First-order mass-energy perturbation of a recoil-free lattice transition.
Unchanged phonon numbers do not assert unchanged lattice energy. -/
structure RecoilFreeTransition where
  phononModes : Nat
  phononsBefore : Fin phononModes -> Nat
  phononsAfter : Fin phononModes -> Nat
  barePhotonEnergy : Real
  emitterMass : Real
  lightSpeed : Real
  meanKineticEnergy : Real

namespace RecoilFreeTransition

def RecoilFreeAt (transition : RecoilFreeTransition) : Prop :=
  transition.phononsAfter = transition.phononsBefore

def PhysicalAt (transition : RecoilFreeTransition) : Prop :=
  0 < transition.barePhotonEnergy ∧ 0 < transition.emitterMass ∧
    0 < transition.lightSpeed ∧ 0 ≤ transition.meanKineticEnergy

def massChange (transition : RecoilFreeTransition) : Real :=
  -transition.barePhotonEnergy / transition.lightSpeed ^ 2

def firstOrderLatticeEnergyChange (transition : RecoilFreeTransition) : Real :=
  -(transition.massChange / transition.emitterMass) * transition.meanKineticEnergy

def emittedEnergy (transition : RecoilFreeTransition) : Real :=
  transition.barePhotonEnergy - transition.firstOrderLatticeEnergyChange

theorem the_mass_change_derives_the_negative_fractional_thermal_shift
    (transition : RecoilFreeTransition) (physical : transition.PhysicalAt) :
    (transition.emittedEnergy - transition.barePhotonEnergy) / transition.barePhotonEnergy =
      -transition.meanKineticEnergy / (transition.emitterMass * transition.lightSpeed ^ 2) := by
  unfold emittedEnergy firstOrderLatticeEnergyChange massChange
  field_simp [physical.1.ne', physical.2.1.ne', physical.2.2.1.ne']
  ring

end RecoilFreeTransition

/-- Energies and mass use the same per-atom or per-mole convention. -/
structure LatticeThermalLaw where
  mass : Real
  lightSpeed : Real
  kineticEnergy : Real -> Real
  internalEnergy : Real -> Real
  latticeHeatCapacity : Real -> Real

namespace LatticeThermalLaw

def fractionalShift (law : LatticeThermalLaw) (temperature : Real) : Real :=
  -law.kineticEnergy temperature / (law.mass * law.lightSpeed ^ 2)

def HarmonicEnergySharingAt (law : LatticeThermalLaw) : Prop :=
  ∀ temperature, law.kineticEnergy temperature = law.internalEnergy temperature / 2

def PhysicalAt (law : LatticeThermalLaw) : Prop :=
  0 < law.mass ∧ 0 < law.lightSpeed ∧ ∀ temperature, 0 < temperature -> 0 ≤ law.kineticEnergy temperature

theorem harmonic_energy_sharing_and_heat_capacity_give_the_source_temperature_coefficient
    (law : LatticeThermalLaw) (temperature : Real) (harmonic : law.HarmonicEnergySharingAt)
    (calculus : HasDerivAt law.internalEnergy (law.latticeHeatCapacity temperature) temperature) :
    HasDerivAt law.fractionalShift
      (-law.latticeHeatCapacity temperature / (2 * law.mass * law.lightSpeed ^ 2)) temperature := by
  have derivative := ((calculus.div_const 2).neg).div_const (law.mass * law.lightSpeed ^ 2)
  convert derivative using 1
  · funext value
    rw [fractionalShift, harmonic value]
    rfl
  · ring

theorem positive_lattice_heat_capacity_makes_the_frequency_coefficient_negative
    (law : LatticeThermalLaw) (temperature : Real) (physical : law.PhysicalAt)
    (capacity : 0 < law.latticeHeatCapacity temperature) :
    -law.latticeHeatCapacity temperature / (2 * law.mass * law.lightSpeed ^ 2) < 0 := by
  apply div_neg_of_neg_of_pos (neg_neg_of_pos capacity)
  exact mul_pos (mul_pos (by norm_num) physical.1) (sq_pos_of_pos physical.2.1)

end LatticeThermalLaw

/-- Counting-weighted temperatures; thermometer accuracy and linearization
are separate from the normalized sampling weights. -/
structure ThermalHistory where
  sampleCount : Nat
  weight : Fin sampleCount -> Real
  sourceLaw : LatticeThermalLaw
  absorberLaw : LatticeThermalLaw
  referenceTemperature : Real
  sourceTemperature : Fin sampleCount -> Real
  absorberTemperature : Fin sampleCount -> Real
  measuredMeanDifference : Real
  coefficient : Real
  thermometerError : Real
  linearizationError : Real

namespace ThermalHistory

def instantaneousShift (history : ThermalHistory) (sample : Fin history.sampleCount) : Real :=
  (history.sourceLaw.fractionalShift (history.sourceTemperature sample) -
    history.sourceLaw.fractionalShift history.referenceTemperature) -
  (history.absorberLaw.fractionalShift (history.absorberTemperature sample) -
    history.absorberLaw.fractionalShift history.referenceTemperature)

def actualShift (history : ThermalHistory) : Real :=
  ∑ sample, history.weight sample * history.instantaneousShift sample

def actualMeanDifference (history : ThermalHistory) : Real :=
  ∑ sample, history.weight sample * (history.sourceTemperature sample - history.absorberTemperature sample)

def estimatedShift (history : ThermalHistory) : Real := history.coefficient * history.measuredMeanDifference

def residual (history : ThermalHistory) : Real := history.actualShift - history.estimatedShift

def errorBudget (history : ThermalHistory) : Real :=
  history.linearizationError + |history.coefficient| * history.thermometerError

def PhysicalAt (history : ThermalHistory) : Prop :=
  (∀ sample, 0 ≤ history.weight sample) ∧ (∑ sample, history.weight sample) = 1 ∧
    history.sourceLaw.PhysicalAt ∧ history.absorberLaw.PhysicalAt ∧
    0 < history.referenceTemperature ∧
    (∀ sample, 0 < history.sourceTemperature sample ∧ 0 < history.absorberTemperature sample)

def ControlledAt (history : ThermalHistory) : Prop :=
  history.PhysicalAt ∧ 0 ≤ history.thermometerError ∧ 0 ≤ history.linearizationError ∧
    |history.actualMeanDifference - history.measuredMeanDifference| ≤ history.thermometerError ∧
    ∀ sample, |history.instantaneousShift sample -
      history.coefficient * (history.sourceTemperature sample - history.absorberTemperature sample)| ≤ history.linearizationError

theorem the_temperature_correction_retains_calculated_and_measured_errors
    (history : ThermalHistory) (controlled : history.ControlledAt) :
    |history.residual| ≤ history.errorBudget := by
  have remainder : |history.actualShift - history.coefficient * history.actualMeanDifference| ≤ history.linearizationError := by
    have equality : history.actualShift - history.coefficient * history.actualMeanDifference =
        ∑ sample, history.weight sample * (history.instantaneousShift sample -
          history.coefficient * (history.sourceTemperature sample - history.absorberTemperature sample)) := by
      unfold actualShift actualMeanDifference
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro sample _
      ring
    rw [equality]
    calc
      _ ≤ ∑ sample, |history.weight sample * (history.instantaneousShift sample -
          history.coefficient * (history.sourceTemperature sample - history.absorberTemperature sample))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ sample, history.weight sample * history.linearizationError := by
        apply Finset.sum_le_sum
        intro sample _
        rw [abs_mul, abs_of_nonneg (controlled.1.1 sample)]
        exact mul_le_mul_of_nonneg_left (controlled.2.2.2.2 sample) (controlled.1.1 sample)
      _ = _ := by rw [← Finset.sum_mul, controlled.1.2.1, one_mul]
  have split : history.residual = (history.actualShift - history.coefficient * history.actualMeanDifference) +
      history.coefficient * (history.actualMeanDifference - history.measuredMeanDifference) := by
    unfold residual estimatedShift
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add remainder (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left controlled.2.2.2.1 (abs_nonneg _)))

end ThermalHistory

structure CountingPeriod where
  calibration : OppositeDopplerCalibration
  measurement : GatedCounts
  response : ResonantResponse
  calibrationDetuning : Real
  physicalDetuning : Real
  intrinsicOffset : Real
  thermal : ThermalHistory
  gainTransferBound : Real

namespace CountingPeriod

def rawShift (period : CountingPeriod) : Real := period.measurement.contrast / period.calibration.gain

def correctedShift (period : CountingPeriod) : Real := period.rawShift - period.thermal.estimatedShift

def signalCountingResidual (period : CountingPeriod) : Real :=
  period.measurement.contrast - period.response.contrast period.physicalDetuning

def gainTransferError (period : CountingPeriod) : Real := period.response.slope - period.calibration.gain

def calibrationCountingResidual (period : CountingPeriod) (positive : Bool) : Real :=
  (if positive then period.calibration.positive else period.calibration.negative).contrast -
    period.response.contrast (period.calibrationDetuning + (if positive then period.calibration.shift else -period.calibration.shift))

def reconstructionError (period : CountingPeriod) : Real :=
  (period.response.zeroContrast + period.gainTransferError * period.physicalDetuning +
    period.response.linearRemainder period.physicalDetuning + period.signalCountingResidual) / period.calibration.gain +
    period.thermal.residual

def ValidAt (period : CountingPeriod) : Prop :=
  period.calibration.ValidAt ∧ period.measurement.ValidAt ∧ period.thermal.PhysicalAt

def ResponseModelAt (period : CountingPeriod) : Prop :=
  period.response.PhysicalAt ∧ period.response.ResponseDomainAt period.physicalDetuning ∧
    period.response.ResponseDomainAt (period.calibrationDetuning + period.calibration.shift) ∧
    period.response.ResponseDomainAt (period.calibrationDetuning - period.calibration.shift)

def GainTransferControlledAt (period : CountingPeriod) : Prop :=
  0 ≤ period.gainTransferBound ∧ |period.gainTransferError| ≤ period.gainTransferBound

def PhysicalDetuningAt (period : CountingPeriod) (direction gravity : Real) : Prop :=
  period.physicalDetuning = period.intrinsicOffset + direction * gravity + period.thermal.actualShift

theorem the_counting_estimator_retains_response_calibration_and_thermal_residuals
    (period : CountingPeriod) (sensitive : period.calibration.gain ≠ 0) :
    period.correctedShift = period.physicalDetuning - period.thermal.actualShift + period.reconstructionError := by
  unfold correctedShift rawShift reconstructionError gainTransferError signalCountingResidual
    ResonantResponse.linearRemainder ThermalHistory.residual
  field_simp
  ring

theorem a_counting_period_separates_gravity_offset_and_reconstruction_error
    (period : CountingPeriod) (direction gravity : Real)
    (valid : period.ValidAt) (physical : period.PhysicalDetuningAt direction gravity) :
    period.correctedShift = direction * gravity + period.intrinsicOffset + period.reconstructionError := by
  rw [period.the_counting_estimator_retains_response_calibration_and_thermal_residuals valid.1.2.2.2,
    physical]
  ring

theorem the_observed_calibration_slope_retains_both_line_and_counting_errors
    (period : CountingPeriod) (nonzero : period.calibration.shift ≠ 0) :
    period.calibration.gain = period.response.slope +
      ((period.response.linearRemainder (period.calibrationDetuning + period.calibration.shift) +
          period.calibrationCountingResidual true) -
       (period.response.linearRemainder (period.calibrationDetuning - period.calibration.shift) +
          period.calibrationCountingResidual false)) / (2 * period.calibration.shift) := by
  apply period.calibration.opposite_doppler_differences_compute_the_gain_and_its_residual nonzero
    period.response.slope period.calibrationDetuning period.response.zeroContrast
  constructor
  · simp only [calibrationCountingResidual, ite_true, ResonantResponse.linearRemainder]
    ring
  · simp only [calibrationCountingResidual, Bool.false_eq_true, ite_false, sub_eq_add_neg,
      ResonantResponse.linearRemainder]
    ring

end CountingPeriod

/-- Period weights are supplied by the experimental reduction, not inferred
from rounded Table I errors. Calibration sharing can correlate periods. -/
structure CountingSeries where
  periodCount : Nat
  weight : Fin periodCount -> Real
  period : Fin periodCount -> CountingPeriod

namespace CountingSeries

def correctedMean (series : CountingSeries) : Real := ∑ index, series.weight index * (series.period index).correctedShift

def intrinsicMean (series : CountingSeries) : Real := ∑ index, series.weight index * (series.period index).intrinsicOffset

def reconstructionMean (series : CountingSeries) : Real := ∑ index, series.weight index * (series.period index).reconstructionError

def NormalizedAt (series : CountingSeries) : Prop :=
  (∀ index, 0 ≤ series.weight index) ∧ (∑ index, series.weight index) = 1

def ValidAt (series : CountingSeries) : Prop := series.NormalizedAt ∧ ∀ index, (series.period index).ValidAt

def PhysicalAt (series : CountingSeries) (direction gravity : Real) : Prop :=
  series.ValidAt ∧ ∀ index, (series.period index).PhysicalDetuningAt direction gravity

theorem normalized_counting_weights_have_an_actual_positive_weight_period
    (series : CountingSeries) (normalized : series.NormalizedAt) :
    ∃ index, 0 < series.weight index := by
  by_contra none
  push_neg at none
  have nonpositive := Finset.sum_nonpos (s := Finset.univ) (fun index _ => none index)
  rw [normalized.2] at nonpositive
  norm_num at nonpositive

theorem normalized_period_weighting_preserves_the_gravity_coefficient
    (series : CountingSeries) (direction gravity : Real) (physical : series.PhysicalAt direction gravity) :
    series.correctedMean = direction * gravity + series.intrinsicMean + series.reconstructionMean := by
  unfold correctedMean intrinsicMean reconstructionMean
  simp_rw [fun index => (series.period index).a_counting_period_separates_gravity_offset_and_reconstruction_error
    direction gravity (physical.1.2 index) (physical.2 index), mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, physical.1.1.2]
  ring

end CountingSeries

structure ReversalExperiment where
  upward : CountingSeries
  downward : CountingSeries
  oneWayGravityShift : Real

namespace ReversalExperiment

def difference (experiment : ReversalExperiment) : Real := experiment.upward.correctedMean - experiment.downward.correctedMean

def average (experiment : ReversalExperiment) : Real := (experiment.upward.correctedMean + experiment.downward.correctedMean) / 2

def offsetDrift (experiment : ReversalExperiment) : Real := experiment.upward.intrinsicMean - experiment.downward.intrinsicMean

def residual (experiment : ReversalExperiment) : Real := experiment.upward.reconstructionMean - experiment.downward.reconstructionMean

def PhysicalAt (experiment : ReversalExperiment) : Prop :=
  experiment.upward.PhysicalAt 1 experiment.oneWayGravityShift ∧
    experiment.downward.PhysicalAt (-1) experiment.oneWayGravityShift

def InversionStableAt (experiment : ReversalExperiment) : Prop := experiment.upward.intrinsicMean = experiment.downward.intrinsicMean

theorem reversal_difference_retains_offset_drift_and_the_full_reconstruction_residual
    (experiment : ReversalExperiment) (physical : experiment.PhysicalAt) :
    experiment.difference = 2 * experiment.oneWayGravityShift + experiment.offsetDrift + experiment.residual := by
  rw [difference,
    experiment.upward.normalized_period_weighting_preserves_the_gravity_coefficient 1 _ physical.1,
    experiment.downward.normalized_period_weighting_preserves_the_gravity_coefficient (-1) _ physical.2]
  unfold offsetDrift residual
  ring

theorem inversion_stability_removes_only_the_intrinsic_offset_drift
    (experiment : ReversalExperiment) (physical : experiment.PhysicalAt) (stable : experiment.InversionStableAt) :
    experiment.difference = 2 * experiment.oneWayGravityShift + experiment.residual := by
  rw [experiment.reversal_difference_retains_offset_drift_and_the_full_reconstruction_residual physical,
    offsetDrift, stable]
  ring

theorem reversal_averaging_cancels_gravity_but_retains_common_residuals
    (experiment : ReversalExperiment) (physical : experiment.PhysicalAt) :
    experiment.average = (experiment.upward.intrinsicMean + experiment.downward.intrinsicMean) / 2 +
      (experiment.upward.reconstructionMean + experiment.downward.reconstructionMean) / 2 := by
  rw [average,
    experiment.upward.normalized_period_weighting_preserves_the_gravity_coefficient 1 _ physical.1,
    experiment.downward.normalized_period_weighting_preserves_the_gravity_coefficient (-1) _ physical.2]
  ring

theorem an_independent_residual_bound_gives_a_gravity_error_bound
    (experiment : ReversalExperiment) (physical : experiment.PhysicalAt) (stable : experiment.InversionStableAt)
    (bound : Real) (controlled : |experiment.residual| ≤ bound) :
    |experiment.difference / 2 - experiment.oneWayGravityShift| ≤ bound / 2 := by
  rw [experiment.inversion_stability_removes_only_the_intrinsic_offset_drift physical stable]
  have equality : (2 * experiment.oneWayGravityShift + experiment.residual) / 2 - experiment.oneWayGravityShift = experiment.residual / 2 := by ring
  rw [equality, abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
  exact div_le_div_of_nonneg_right controlled (by norm_num)

/-- Access to the two corrected readings is weaker than knowledge of the
physical gravity parameter when the admissible offset can change. -/
def recordAccess : PhysicsLogic.Philosophy.Measurement.RecordAccessContext
    ReversalExperiment Bool (Real × Real) Real where
  admissible := PhysicalAt
  recordAt := fun _ experiment => (experiment.upward.correctedMean, experiment.downward.correctedMean)
  valueAt := oneWayGravityShift

theorem indistinguishable_reversal_records_with_different_gravity_exclude_unique_determination
    (first second : ReversalExperiment) (firstPhysical : first.PhysicalAt) (secondPhysical : second.PhysicalAt)
    (same : recordAccess.recordAt false first = recordAccess.recordAt false second)
    (different : first.oneWayGravityShift ≠ second.oneWayGravityShift) :
    ¬∃ value, recordAccess.RecordDeterminesValueAt false (recordAccess.recordAt false first) value :=
  recordAccess.ambiguous_record_does_not_determine_a_value false first second firstPhysical secondPhysical same different

/-- An ideal additional residual-reference channel, not a claimed feature of
the historical experiment. Its physical domain also retains inversion stability. -/
def residualReferencedAccess : PhysicsLogic.Philosophy.Measurement.RecordAccessContext
    ReversalExperiment Bool (Real × Real × Real) Real where
  admissible := fun experiment => experiment.PhysicalAt ∧ experiment.InversionStableAt
  recordAt := fun referenceAvailable experiment =>
    (experiment.upward.correctedMean, experiment.downward.correctedMean,
      if referenceAvailable then experiment.residual else 0)
  valueAt := oneWayGravityShift

theorem exact_residual_reference_and_inversion_stability_determine_the_gravity_parameter
    (experiment : ReversalExperiment) (physical : experiment.PhysicalAt) (stable : experiment.InversionStableAt) :
    residualReferencedAccess.RecordDeterminesValueAt true
      (residualReferencedAccess.recordAt true experiment) experiment.oneWayGravityShift := by
  apply residualReferencedAccess.calibrated_decoder_determines_record_value true
    (fun record => (record.1 - record.2.1 - record.2.2) / 2) _ experiment ⟨physical, stable⟩
  intro alternative admitted
  have identity := alternative.inversion_stability_removes_only_the_intrinsic_offset_drift admitted.1 admitted.2
  change alternative.upward.correctedMean - alternative.downward.correctedMean =
    2 * alternative.oneWayGravityShift + alternative.residual at identity
  change (alternative.upward.correctedMean - alternative.downward.correctedMean - alternative.residual) / 2 =
    alternative.oneWayGravityShift
  rw [identity]
  ring

end ReversalExperiment

/-- A sampling law for the actual nonlinear count/calibration estimator.
Calibration records may fluctuate along with the signal records. -/
structure ReversalSamplingModel where
  law : Measure Nat
  experiment : Nat -> ReversalExperiment
  observedOutcome : Nat

namespace ReversalSamplingModel

def upwardValue (model : ReversalSamplingModel) (outcome : Nat) : Real :=
  (model.experiment outcome).upward.correctedMean

def downwardValue (model : ReversalSamplingModel) (outcome : Nat) : Real :=
  (model.experiment outcome).downward.correctedMean

def estimator (model : ReversalSamplingModel) (outcome : Nat) : Real := (model.experiment outcome).difference

def observedValue (model : ReversalSamplingModel) : Real := model.estimator model.observedOutcome

def upwardMean (model : ReversalSamplingModel) : Real := ∫ outcome, model.upwardValue outcome ∂model.law

def downwardMean (model : ReversalSamplingModel) : Real := ∫ outcome, model.downwardValue outcome ∂model.law

def mean (model : ReversalSamplingModel) : Real := ∫ outcome, model.estimator outcome ∂model.law

def centeredUpward (model : ReversalSamplingModel) (outcome : Nat) : Real := model.upwardValue outcome - model.upwardMean

def centeredDownward (model : ReversalSamplingModel) (outcome : Nat) : Real := model.downwardValue outcome - model.downwardMean

def upwardVariance (model : ReversalSamplingModel) : Real := ∫ outcome, model.centeredUpward outcome ^ 2 ∂model.law

def downwardVariance (model : ReversalSamplingModel) : Real := ∫ outcome, model.centeredDownward outcome ^ 2 ∂model.law

def covariance (model : ReversalSamplingModel) : Real :=
  ∫ outcome, model.centeredUpward outcome * model.centeredDownward outcome ∂model.law

def variance (model : ReversalSamplingModel) : Real := ∫ outcome, (model.estimator outcome - model.mean) ^ 2 ∂model.law

def rms (model : ReversalSamplingModel) : Real := Real.sqrt model.variance

def MomentsAt (model : ReversalSamplingModel) : Prop :=
  IsProbabilityMeasure model.law ∧ Integrable model.upwardValue model.law ∧ Integrable model.downwardValue model.law ∧
    Integrable (fun outcome => model.centeredUpward outcome ^ 2) model.law ∧
    Integrable (fun outcome => model.centeredDownward outcome ^ 2) model.law ∧
    Integrable (fun outcome => model.centeredUpward outcome * model.centeredDownward outcome) model.law ∧
    ∀ᵐ outcome ∂model.law, (model.experiment outcome).upward.ValidAt ∧ (model.experiment outcome).downward.ValidAt

theorem the_actual_reversal_mean_is_the_difference_of_orientation_means
    (model : ReversalSamplingModel) (moments : model.MomentsAt) :
    model.mean = model.upwardMean - model.downwardMean :=
  integral_sub moments.2.1 moments.2.2.1

theorem rms_squared_is_the_actual_nonnegative_variance (model : ReversalSamplingModel) :
    0 ≤ model.rms ∧ model.rms ^ 2 = model.variance := by
  exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))⟩

theorem reversal_variance_retains_orientation_covariance
    (model : ReversalSamplingModel) (moments : model.MomentsAt) :
    model.variance = model.upwardVariance + model.downwardVariance - 2 * model.covariance := by
  have pointwise (outcome : Nat) : (model.estimator outcome - model.mean) ^ 2 =
      model.centeredUpward outcome ^ 2 + model.centeredDownward outcome ^ 2 -
        2 * (model.centeredUpward outcome * model.centeredDownward outcome) := by
    rw [model.the_actual_reversal_mean_is_the_difference_of_orientation_means moments]
    unfold estimator ReversalExperiment.difference centeredUpward centeredDownward upwardValue downwardValue
    ring
  unfold variance
  simp_rw [pointwise]
  have sumIntegrable : Integrable (fun outcome =>
      model.centeredUpward outcome ^ 2 + model.centeredDownward outcome ^ 2) model.law :=
    moments.2.2.2.1.add moments.2.2.2.2.1
  rw [integral_sub sumIntegrable (moments.2.2.2.2.2.1.const_mul 2),
    integral_add moments.2.2.2.1 moments.2.2.2.2.1, integral_const_mul]
  rfl

theorem uncorrelated_orientation_estimates_add_variances
    (model : ReversalSamplingModel) (moments : model.MomentsAt) (uncorrelated : model.covariance = 0) :
    model.variance = model.upwardVariance + model.downwardVariance := by
  rw [model.reversal_variance_retains_orientation_covariance moments, uncorrelated]
  ring

end ReversalSamplingModel

/-- The original short-baseline test samples part, not all, of each absorber.
Illumination weights need not equal geometric area weights. -/
structure AbsorberAreaSample where
  patchCount : Nat
  patchArea : Fin patchCount -> Real
  sampled : Fin patchCount -> Bool
  patchOffset : Fin patchCount -> Real
  closeWeight : Fin patchCount -> Real
  upwardWeight : Fin patchCount -> Real
  downwardWeight : Fin patchCount -> Real

namespace AbsorberAreaSample

def sampledArea (sample : AbsorberAreaSample) : Real :=
  ∑ patch, if sample.sampled patch then sample.patchArea patch else 0

def totalArea (sample : AbsorberAreaSample) : Real := ∑ patch, sample.patchArea patch

def closeOffset (sample : AbsorberAreaSample) : Real := ∑ patch, sample.closeWeight patch * sample.patchOffset patch

def upwardOffset (sample : AbsorberAreaSample) : Real := ∑ patch, sample.upwardWeight patch * sample.patchOffset patch

def downwardOffset (sample : AbsorberAreaSample) : Real := ∑ patch, sample.downwardWeight patch * sample.patchOffset patch

def PartialAreaAt (sample : AbsorberAreaSample) : Prop :=
  (∀ patch, 0 < sample.patchArea patch) ∧ 0 < sample.sampledArea ∧ sample.sampledArea < sample.totalArea ∧
    (∀ patch, 0 ≤ sample.closeWeight patch ∧ 0 ≤ sample.upwardWeight patch ∧ 0 ≤ sample.downwardWeight patch) ∧
    (∑ patch, sample.closeWeight patch) = 1 ∧ (∑ patch, sample.upwardWeight patch) = 1 ∧
    (∑ patch, sample.downwardWeight patch) = 1 ∧
    ∀ patch, sample.sampled patch = false -> sample.closeWeight patch = 0

end AbsorberAreaSample

universe uReadoutRecord

/-- The report's arithmetic acts on calibrated records, not freely assigned
real values named "average" or "difference". Imported predictions use `supplied`. -/
inductive ShiftReadout (Record : Type uReadoutRecord) where
  | supplied (value : Real)
  | corrected (record : Record)
  | average (upward downward : Record)
  | difference (upward downward : Record)

def ShiftReadout.value {Record : Type uReadoutRecord} (records : Record -> CountingSeries) : ShiftReadout Record -> Real
  | .supplied value => value
  | .corrected record => (records record).correctedMean
  | .average upward downward => ((records upward).correctedMean + (records downward).correctedMean) / 2
  | .difference upward downward => (records upward).correctedMean - (records downward).correctedMean

end


end ExperimentalInference

structure PoundRebkaTypes where
  Theory : Type uTheory
  Model : Type uModel
  Evidence : Type uEvidence
  Source : Type uSource
  Absorber : Type uAbsorber
  Detector : Type uDetector
  Direction : Type uDirection
  Baseline : Type uBaseline
  Record : Type uRecord
  Shift : Type uShift
  Ratio : Type uRatio
  Uncertainty : Type uUncertainty
  Temperature : Type uTemperature
  Calibration : Type uCalibration
  Control : Type uControl
  Regime : Type uRegime

/-- Paper-local objects and proof-free experimental relations. -/
structure PoundRebkaFramework (T : PoundRebkaTypes) where
  einsteinGravityTheory : T.Theory
  terrestrialRedshiftModel : T.Model
  reportedExperimentEvidence : T.Evidence
  cobaltIronSource : T.Source
  ironAbsorber : T.Absorber
  scintillationDetector : T.Detector
  upwardDirection : T.Direction
  downwardDirection : T.Direction
  towerBaseline : T.Baseline
  twoWayEffectiveBaseline : T.Baseline
  closeBaseline : T.Baseline
  upwardRecord : T.Record
  downwardRecord : T.Record
  monitorRecord : T.Record
  dopplerCalibration : T.Calibration
  temperatureControl : T.Control
  monitorControl : T.Control
  interchangeControl : T.Control
  inherentOffsetControl : T.Control
  measuredTemperatureDifference : T.Temperature
  upwardCorrectedShift : T.Shift
  downwardCorrectedShift : T.Shift
  mainOrientationAverageShift : T.Shift
  closeBaselineOffsetShift : T.Shift
  measuredTwoWayShift : T.Shift
  predictedTwoWayShift : T.Shift
  agreementRatio : T.Ratio
  offsetDiagnosticUncertainty : T.Uncertainty
  reportedUncertainty : T.Uncertainty
  reportedRatioUncertainty : T.Uncertainty
  selectedRegime : T.Regime

  recordDataAt : T.Record -> ExperimentalInference.CountingSeries
  shiftReadoutAt : T.Shift -> ExperimentalInference.ShiftReadout T.Record
  samplingModel : ExperimentalInference.ReversalSamplingModel
  physicalOneWayGravityShiftAt : T.Regime -> Real
  offsetAreaSample : ExperimentalInference.AbsorberAreaSample
  baselineLengthFeetAt : T.Baseline -> Real
  localGravityAccelerationFeetPerSecondSquaredAt :
    T.Model -> T.Regime -> Real
  referenceLightSpeedFeetPerSecondAt : T.Model -> T.Regime -> Real
  gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt :
    T.Model -> T.Baseline -> T.Regime -> Real
  uncertaintyValueAt : T.Uncertainty -> Real
  agreementRatioValueAt : T.Ratio -> Real

  modelOf : T.Model -> T.Theory -> Prop
  evidenceAccessibleAt : T.Evidence -> T.Regime -> Prop
  evidenceObtainedAt : T.Evidence -> T.Regime -> Prop
  evidenceSupportsModelAt : T.Evidence -> T.Model -> T.Regime -> Prop
  evidenceSupportsTheoryAt : T.Evidence -> T.Theory -> T.Regime -> Prop

  recoilFreeGammaSourceAt : T.Source -> T.Regime -> Prop
  resonantAbsorberAt : T.Absorber -> T.Regime -> Prop
  detectorCoupledToAbsorberAt : T.Detector -> T.Absorber -> T.Regime -> Prop
  verticalBaselineAt : T.Baseline -> T.Regime -> Prop
  sourceAndAbsorberSeparatedByAt :
    T.Source -> T.Absorber -> T.Baseline -> T.Regime -> Prop
  reversalEffectiveBaselineAt :
    T.Baseline -> T.Baseline -> T.Regime -> Prop
  propagationDirectionAt : T.Record -> T.Direction -> T.Regime -> Prop
  recordObtainedAt : T.Record -> T.Regime -> Prop

  calibrationPerformedAt : T.Calibration -> T.Regime -> Prop
  oppositeDopplerShiftsAppliedAt : T.Calibration -> T.Regime -> Prop

  controlPerformedAt : T.Control -> T.Regime -> Prop
  temperatureDifferenceMeasuredAt :
    T.Control -> T.Temperature -> T.Regime -> Prop
  monitorTracksModulationAt : T.Control -> T.Record -> T.Regime -> Prop
  sourceAbsorberInterchangedAt : T.Control -> T.Regime -> Prop
  closeBaselineOffsetMeasuredAt : T.Control -> T.Baseline -> T.Regime -> Prop
  closeBaselineOffsetEstimatedAt :
    T.Control -> T.Baseline -> T.Shift -> T.Regime -> Prop

  gravitationalFrequencyShiftDetectedAt : T.Shift -> T.Regime -> Prop
  substantiallyHigherPrecisionRequiresNewArrangementAt : T.Regime -> Prop

namespace PoundRebkaFramework

variable {T : PoundRebkaTypes}

open ExperimentalInference

noncomputable def fractionalShiftValueAt (framework : PoundRebkaFramework T) (shift : T.Shift) : Real :=
  (framework.shiftReadoutAt shift).value framework.recordDataAt

def reversalExperimentAt (framework : PoundRebkaFramework T) (regime : T.Regime) : ReversalExperiment where
  upward := framework.recordDataAt framework.upwardRecord
  downward := framework.recordDataAt framework.downwardRecord
  oneWayGravityShift := framework.physicalOneWayGravityShiftAt regime

def calibrationDeterminesSensitivityAt (framework : PoundRebkaFramework T)
    (calibration : T.Calibration) (regime : T.Regime) : Prop :=
  calibration = framework.dopplerCalibration ∧ regime = framework.selectedRegime ∧
    ∀ record, record = framework.upwardRecord ∨ record = framework.downwardRecord ->
      (framework.recordDataAt record).NormalizedAt ∧
        ∀ index, ((framework.recordDataAt record).period index).calibration.ValidAt ∧
          ((framework.recordDataAt record).period index).calibration.PhysicalDopplerAt

def calibrationControlsDriftAt (framework : PoundRebkaFramework T)
    (calibration : T.Calibration) (regime : T.Regime) : Prop :=
  calibration = framework.dopplerCalibration ∧ regime = framework.selectedRegime ∧
    ∀ record, record = framework.upwardRecord ∨ record = framework.downwardRecord ->
      ∀ index, ((framework.recordDataAt record).period index).ResponseModelAt ∧
        ((framework.recordDataAt record).period index).GainTransferControlledAt

def temperatureCorrectionAppliedToAt (framework : PoundRebkaFramework T)
    (control : T.Control) (record : T.Record) (regime : T.Regime) : Prop :=
  control = framework.temperatureControl ∧ regime = framework.selectedRegime ∧
    ∀ index, ((framework.recordDataAt record).period index).thermal.ControlledAt ∧
      ((framework.recordDataAt record).period index).thermal.thermometerError ≤ (3 : Real) / 100

def recordYieldsCorrectedShiftAt (framework : PoundRebkaFramework T)
    (record : T.Record) (shift : T.Shift) (regime : T.Regime) : Prop :=
  framework.shiftReadoutAt shift = .corrected record ∧
    (framework.recordDataAt record).ValidAt ∧ regime = framework.selectedRegime

def inherentOffsetUnchangedByInversionAt (framework : PoundRebkaFramework T)
    (source : T.Source) (absorber : T.Absorber) (regime : T.Regime) : Prop :=
  source = framework.cobaltIronSource ∧ absorber = framework.ironAbsorber ∧
    (framework.reversalExperimentAt regime).InversionStableAt

def reversalAverageIsOtherOriginOffsetAt (framework : PoundRebkaFramework T)
    (upward downward average : T.Shift) (regime : T.Regime) : Prop :=
  framework.fractionalShiftValueAt average =
      (framework.fractionalShiftValueAt upward + framework.fractionalShiftValueAt downward) / 2 ∧
    framework.fractionalShiftValueAt average =
      ((framework.reversalExperimentAt regime).upward.intrinsicMean +
        (framework.reversalExperimentAt regime).downward.intrinsicMean) / 2 +
      ((framework.reversalExperimentAt regime).upward.reconstructionMean +
        (framework.reversalExperimentAt regime).downward.reconstructionMean) / 2

def closeBaselineTestUsesPartialAbsorberAreaAt (framework : PoundRebkaFramework T)
    (control : T.Control) (regime : T.Regime) : Prop :=
  control = framework.inherentOffsetControl ∧ regime = framework.selectedRegime ∧
    framework.offsetAreaSample.PartialAreaAt

def closeBaselineOffsetAgreesWithMainAverageAt (framework : PoundRebkaFramework T)
    (close average : T.Shift) (uncertainty : T.Uncertainty) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧ 0 ≤ framework.uncertaintyValueAt uncertainty ∧
    |framework.fractionalShiftValueAt close - framework.fractionalShiftValueAt average| ≤
      framework.uncertaintyValueAt uncertainty

/-- Gravity remains accompanied by the actual calibration, counting, and
thermal residual. The reported RMS is not substituted as a hard bound. -/
def reversalDifferenceIsGravityShiftAt (framework : PoundRebkaFramework T)
    (upward downward difference : T.Shift) (regime : T.Regime) : Prop :=
  framework.fractionalShiftValueAt difference =
      framework.fractionalShiftValueAt upward - framework.fractionalShiftValueAt downward ∧
    framework.fractionalShiftValueAt difference =
      2 * framework.physicalOneWayGravityShiftAt regime + (framework.reversalExperimentAt regime).residual

def SamplingRecordsAt (framework : PoundRebkaFramework T) (upward downward : T.Record) : Prop :=
  (framework.samplingModel.experiment framework.samplingModel.observedOutcome).upward = framework.recordDataAt upward ∧
    (framework.samplingModel.experiment framework.samplingModel.observedOutcome).downward = framework.recordDataAt downward

def CalibratedCountingRecordAt (framework : PoundRebkaFramework T) (record : T.Record) : Prop :=
  (framework.recordDataAt record).ValidAt ∧
    ∀ index, ((framework.recordDataAt record).period index).calibration.PhysicalDopplerAt ∧
      ((framework.recordDataAt record).period index).ResponseModelAt ∧
      ((framework.recordDataAt record).period index).GainTransferControlledAt ∧
      ((framework.recordDataAt record).period index).thermal.ControlledAt ∧
      ((framework.recordDataAt record).period index).thermal.thermometerError ≤ (3 : Real) / 100

def observedShiftCalculatedAt (framework : PoundRebkaFramework T)
    (upward downward : T.Record) (shift : T.Shift) (uncertainty : T.Uncertainty) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    framework.CalibratedCountingRecordAt upward ∧ framework.CalibratedCountingRecordAt downward ∧
    framework.SamplingRecordsAt upward downward ∧ framework.samplingModel.MomentsAt ∧
    framework.fractionalShiftValueAt shift = framework.samplingModel.observedValue ∧
    framework.uncertaintyValueAt uncertainty = framework.samplingModel.rms

def measuredAgreesWithPredictionAt (framework : PoundRebkaFramework T)
    (measured predicted : T.Shift) (uncertainty : T.Uncertainty) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧ 0 < framework.uncertaintyValueAt uncertainty ∧
    |framework.fractionalShiftValueAt measured - framework.fractionalShiftValueAt predicted| ≤
      framework.uncertaintyValueAt uncertainty

noncomputable def exactMeasuredPredictionRatio (framework : PoundRebkaFramework T)
    (measured predicted : T.Shift) : Real :=
  framework.fractionalShiftValueAt measured / framework.fractionalShiftValueAt predicted

/-- Compatibility of the separately printed ratio with the quotient of the
printed shifts. This is not exact quotient equality or a rounding certificate. -/
def ratioCalculatedAt (framework : PoundRebkaFramework T)
    (measured predicted : T.Shift) (ratio : T.Ratio) (uncertainty : T.Uncertainty) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧ framework.fractionalShiftValueAt predicted ≠ 0 ∧
    0 < framework.uncertaintyValueAt uncertainty ∧
      |framework.agreementRatioValueAt ratio - framework.exactMeasuredPredictionRatio measured predicted| ≤
        framework.uncertaintyValueAt uncertainty

/-- Einstein's local weak-field gravitational potential difference is `g h`. -/
def LocalTerrestrialPotentialDifferenceAt
    (framework : PoundRebkaFramework T)
    (model : T.Model) (baseline : T.Baseline) (regime : T.Regime) : Prop :=
  0 < framework.localGravityAccelerationFeetPerSecondSquaredAt model regime ∧
    0 < framework.baselineLengthFeetAt baseline ∧
      framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
          model baseline regime =
        framework.localGravityAccelerationFeetPerSecondSquaredAt model regime *
          framework.baselineLengthFeetAt baseline

/--
The experiment imports Einstein's weak-field prediction rather than deriving
it from the reported number: both selected heights have potential differences,
and the fractional frequency shift is `-DeltaPhi / c^2`.
-/
def gravitationalPredictionCalculatedAt
    (framework : PoundRebkaFramework T)
    (model : T.Model) (baseline : T.Baseline)
    (shift : T.Shift) (regime : T.Regime) : Prop :=
  framework.LocalTerrestrialPotentialDifferenceAt model baseline regime ∧
    framework.LocalTerrestrialPotentialDifferenceAt
        model framework.towerBaseline regime ∧
      0 < framework.referenceLightSpeedFeetPerSecondAt model regime ∧
        framework.fractionalShiftValueAt shift =
          -(framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
              model baseline regime /
            framework.referenceLightSpeedFeetPerSecondAt model regime ^ 2)

/--
The tower measurement and the short-baseline offset check are physically
different arrangements.  A relation named `closeBaselineOffsetMeasuredAt`
cannot make one selected baseline play both roles.
-/
def DistinctBaselineControl (framework : PoundRebkaFramework T) : Prop :=
  framework.towerBaseline ≠ framework.closeBaseline

/--
Reversal means two distinct propagation directions represented by two distinct
records.  This content is not delegated to the names of the direction-indexed
record predicates.
-/
def DistinctReversalGeometry (framework : PoundRebkaFramework T) : Prop :=
  framework.upwardDirection ≠ framework.downwardDirection /\
    framework.upwardRecord ≠ framework.downwardRecord

def ApparatusSetup (framework : PoundRebkaFramework T) : Prop :=
  framework.recoilFreeGammaSourceAt framework.cobaltIronSource
      framework.selectedRegime /\
    framework.resonantAbsorberAt framework.ironAbsorber
      framework.selectedRegime /\
    framework.detectorCoupledToAbsorberAt framework.scintillationDetector
      framework.ironAbsorber framework.selectedRegime /\
    framework.verticalBaselineAt framework.towerBaseline
      framework.selectedRegime /\
    framework.sourceAndAbsorberSeparatedByAt framework.cobaltIronSource
      framework.ironAbsorber framework.towerBaseline framework.selectedRegime

def SensitivityCalibration (framework : PoundRebkaFramework T) : Prop :=
  framework.calibrationPerformedAt framework.dopplerCalibration
      framework.selectedRegime /\
    framework.oppositeDopplerShiftsAppliedAt framework.dopplerCalibration
      framework.selectedRegime /\
    framework.calibrationDeterminesSensitivityAt framework.dopplerCalibration
      framework.selectedRegime /\
    framework.calibrationControlsDriftAt framework.dopplerCalibration
      framework.selectedRegime

def SystematicControlPackage (framework : PoundRebkaFramework T) : Prop :=
  framework.DistinctBaselineControl /\
    framework.controlPerformedAt framework.temperatureControl
      framework.selectedRegime /\
    framework.temperatureDifferenceMeasuredAt framework.temperatureControl
      framework.measuredTemperatureDifference framework.selectedRegime /\
    framework.temperatureCorrectionAppliedToAt framework.temperatureControl
      framework.upwardRecord framework.selectedRegime /\
    framework.temperatureCorrectionAppliedToAt framework.temperatureControl
      framework.downwardRecord framework.selectedRegime /\
    framework.controlPerformedAt framework.monitorControl
      framework.selectedRegime /\
    framework.monitorTracksModulationAt framework.monitorControl
      framework.monitorRecord framework.selectedRegime /\
    framework.controlPerformedAt framework.interchangeControl
      framework.selectedRegime /\
    framework.sourceAbsorberInterchangedAt framework.interchangeControl
      framework.selectedRegime /\
    framework.controlPerformedAt framework.inherentOffsetControl
      framework.selectedRegime /\
    framework.closeBaselineOffsetMeasuredAt framework.inherentOffsetControl
      framework.closeBaseline framework.selectedRegime

def ReversalObservation (framework : PoundRebkaFramework T) : Prop :=
  framework.DistinctReversalGeometry /\
    framework.recordObtainedAt framework.upwardRecord framework.selectedRegime /\
    framework.recordObtainedAt framework.downwardRecord
      framework.selectedRegime /\
    framework.propagationDirectionAt framework.upwardRecord
      framework.upwardDirection framework.selectedRegime /\
    framework.propagationDirectionAt framework.downwardRecord
      framework.downwardDirection framework.selectedRegime /\
    framework.recordYieldsCorrectedShiftAt framework.upwardRecord
      framework.upwardCorrectedShift framework.selectedRegime /\
    framework.recordYieldsCorrectedShiftAt framework.downwardRecord
      framework.downwardCorrectedShift framework.selectedRegime

theorem systematic_controls_require_distinct_baseline_control
    (framework : PoundRebkaFramework T)
    (controls : framework.SystematicControlPackage) :
    framework.DistinctBaselineControl :=
  controls.1

theorem reversal_observation_requires_distinct_geometry
    (framework : PoundRebkaFramework T)
    (observation : framework.ReversalObservation) :
    framework.DistinctReversalGeometry :=
  observation.1

theorem calibration_and_temperature_controls_realize_actual_counting_records
    (framework : PoundRebkaFramework T) (calibration : framework.SensitivityCalibration)
    (controls : framework.SystematicControlPackage) (observation : framework.ReversalObservation) :
    framework.CalibratedCountingRecordAt framework.upwardRecord ∧
      framework.CalibratedCountingRecordAt framework.downwardRecord := by
  constructor
  · refine ⟨observation.2.2.2.2.2.1.2.1, fun index => ?_⟩
    have kinematic := (calibration.2.2.1.2.2 _ (Or.inl rfl)).2 index
    have response := calibration.2.2.2.2.2 _ (Or.inl rfl) index
    have thermal := controls.2.2.2.1.2.2 index
    exact ⟨kinematic.2, response.1, response.2, thermal⟩
  · refine ⟨observation.2.2.2.2.2.2.2.1, fun index => ?_⟩
    have kinematic := (calibration.2.2.1.2.2 _ (Or.inr rfl)).2 index
    have response := calibration.2.2.2.2.2 _ (Or.inr rfl) index
    have thermal := controls.2.2.2.2.1.2.2 index
    exact ⟨kinematic.2, response.1, response.2, thermal⟩

theorem corrected_record_labels_evaluate_the_actual_weighted_counting_estimates
    (framework : PoundRebkaFramework T) (observation : framework.ReversalObservation) :
    framework.fractionalShiftValueAt framework.upwardCorrectedShift =
        (framework.recordDataAt framework.upwardRecord).correctedMean ∧
      framework.fractionalShiftValueAt framework.downwardCorrectedShift =
        (framework.recordDataAt framework.downwardRecord).correctedMean := by
  constructor
  · rw [fractionalShiftValueAt, observation.2.2.2.2.2.1.1]
    rfl
  · rw [fractionalShiftValueAt, observation.2.2.2.2.2.2.1]
    rfl

/--
Physical Review Letters p. 339: the rising/falling average is the selected
other-origin offset. The paper's verbal averaging step is kept as an actual
value equality rather than hidden inside the named offset relation.
-/
def OriginalReversalAverageFormulaAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.fractionalShiftValueAt framework.mainOrientationAverageShift =
    (framework.fractionalShiftValueAt framework.upwardCorrectedShift +
      framework.fractionalShiftValueAt framework.downwardCorrectedShift) /
      (2 : Real)

/--
Physical Review Letters p. 339: the difference between the rising and falling
corrected shifts is the selected two-way gravity shift.
-/
def OriginalReversalDifferenceFormulaAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.fractionalShiftValueAt framework.measuredTwoWayShift =
    framework.fractionalShiftValueAt framework.upwardCorrectedShift -
      framework.fractionalShiftValueAt framework.downwardCorrectedShift

/-- The two literal reversal arithmetic steps retained by the paper. -/
def OriginalReversalArithmeticFormulaPackageAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.OriginalReversalAverageFormulaAt /\
    framework.OriginalReversalDifferenceFormulaAt

/--
Physical Review Letters pp. 338-340: the apparatus has a 74-foot vertical
baseline, while inversion compares rising and falling photons through the
authors' 148-foot "two-way" height difference. The selected effective
baseline is not silently identified with either the physical tower baseline
or the short-baseline offset control.
-/
def OriginalTwoWayBaselineFormulaAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.towerBaseline ≠ framework.twoWayEffectiveBaseline /\
    framework.twoWayEffectiveBaseline ≠ framework.closeBaseline /\
      framework.baselineLengthFeetAt framework.towerBaseline = (74 : Real) /\
        framework.baselineLengthFeetAt framework.twoWayEffectiveBaseline =
          (148 : Real) /\
          framework.baselineLengthFeetAt framework.twoWayEffectiveBaseline =
            2 * framework.baselineLengthFeetAt framework.towerBaseline

/--
The physical reversal relation and the literal 74-to-148-foot arithmetic are
kept together. A relation named "two-way" does not itself supply the selected
height values or their doubling.
-/
def TwoWayPredictionGeometryAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.reversalEffectiveBaselineAt framework.towerBaseline
      framework.twoWayEffectiveBaseline framework.selectedRegime /\
    framework.OriginalTwoWayBaselineFormulaAt

/--
The short-baseline check stays qualified: agreement of the offset diagnostic
does not itself establish inversion stability.
-/
def QualifiedOffsetDiagnosis (framework : PoundRebkaFramework T) : Prop :=
  framework.reversalAverageIsOtherOriginOffsetAt
      framework.upwardCorrectedShift framework.downwardCorrectedShift
        framework.mainOrientationAverageShift framework.selectedRegime /\
    framework.closeBaselineOffsetEstimatedAt framework.inherentOffsetControl
        framework.closeBaseline framework.closeBaselineOffsetShift
          framework.selectedRegime /\
      framework.closeBaselineTestUsesPartialAbsorberAreaAt
          framework.inherentOffsetControl framework.selectedRegime /\
        framework.closeBaselineOffsetAgreesWithMainAverageAt
          framework.closeBaselineOffsetShift framework.mainOrientationAverageShift
            framework.offsetDiagnosticUncertainty framework.selectedRegime

/--
Physical Review Letters p. 339: the average of the rising and falling
shifts diagnoses an offset of other origin. A short-baseline measurement
agrees with that average, but the authors explicitly qualify the check because
only about half of each absorber area was involved.
-/
def OffsetDiagnosisCalculation (framework : PoundRebkaFramework T) : Prop :=
  (framework.reversalExperimentAt framework.selectedRegime).PhysicalAt ∧
    framework.shiftReadoutAt framework.mainOrientationAverageShift =
      .average framework.upwardRecord framework.downwardRecord ∧
    framework.closeBaselineOffsetEstimatedAt framework.inherentOffsetControl
      framework.closeBaseline framework.closeBaselineOffsetShift framework.selectedRegime ∧
    framework.offsetAreaSample.PartialAreaAt ∧
    (framework.recordDataAt framework.upwardRecord).intrinsicMean = framework.offsetAreaSample.upwardOffset ∧
    (framework.recordDataAt framework.downwardRecord).intrinsicMean = framework.offsetAreaSample.downwardOffset ∧
    0 ≤ framework.uncertaintyValueAt framework.offsetDiagnosticUncertainty ∧
    |framework.fractionalShiftValueAt framework.closeBaselineOffsetShift -
      ((framework.offsetAreaSample.upwardOffset + framework.offsetAreaSample.downwardOffset) / 2 +
        ((framework.recordDataAt framework.upwardRecord).reconstructionMean +
          (framework.recordDataAt framework.downwardRecord).reconstructionMean) / 2)| ≤
      framework.uncertaintyValueAt framework.offsetDiagnosticUncertainty

theorem physical_reversal_and_partial_area_data_derive_the_offset_diagnosis
    (framework : PoundRebkaFramework T) (observation : framework.ReversalObservation)
    (calculation : framework.OffsetDiagnosisCalculation) :
    framework.QualifiedOffsetDiagnosis ∧ framework.OriginalReversalAverageFormulaAt := by
  obtain ⟨physical, encoding, close, partialArea, upwardArea, downwardArea, errorNonnegative, comparison⟩ := calculation
  have records := framework.corrected_record_labels_evaluate_the_actual_weighted_counting_estimates observation
  have averageValue : framework.fractionalShiftValueAt framework.mainOrientationAverageShift =
      (framework.reversalExperimentAt framework.selectedRegime).average := by
    rw [fractionalShiftValueAt, encoding]
    rfl
  have arithmetic : framework.OriginalReversalAverageFormulaAt := by
    unfold OriginalReversalAverageFormulaAt
    rw [averageValue, records.1, records.2]
    rfl
  have physicalAverage := ReversalExperiment.reversal_averaging_cancels_gravity_but_retains_common_residuals
    (framework.reversalExperimentAt framework.selectedRegime) physical
  have identification := averageValue.trans physicalAverage
  refine ⟨⟨⟨arithmetic, identification⟩, close, ⟨rfl, rfl, partialArea⟩,
    ⟨rfl, errorNonnegative, ?_⟩⟩, arithmetic⟩
  rw [identification]
  change |framework.fractionalShiftValueAt framework.closeBaselineOffsetShift -
    (((framework.recordDataAt framework.upwardRecord).intrinsicMean +
      (framework.recordDataAt framework.downwardRecord).intrinsicMean) / 2 +
      ((framework.recordDataAt framework.upwardRecord).reconstructionMean +
        (framework.recordDataAt framework.downwardRecord).reconstructionMean) / 2)| ≤ _
  rw [upwardArea, downwardArea]
  exact comparison

theorem reversal_average_and_close_baseline_calculation_establish_qualified_offset_diagnosis
    (framework : PoundRebkaFramework T)
    (_controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (calculation : framework.OffsetDiagnosisCalculation) :
    framework.QualifiedOffsetDiagnosis :=
  (framework.physical_reversal_and_partial_area_data_derive_the_offset_diagnosis observation calculation).1

theorem offset_diagnosis_calculation_retains_original_reversal_average_formula
    (framework : PoundRebkaFramework T)
    (_controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (calculation : framework.OffsetDiagnosisCalculation) :
    framework.OriginalReversalAverageFormulaAt :=
  (framework.physical_reversal_and_partial_area_data_derive_the_offset_diagnosis observation calculation).2

theorem offset_diagnosis_calculation_establishes_diagnosis_and_average_formula
    (framework : PoundRebkaFramework T)
    (_controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (calculation : framework.OffsetDiagnosisCalculation) :
    framework.QualifiedOffsetDiagnosis /\
      framework.OriginalReversalAverageFormulaAt :=
  framework.physical_reversal_and_partial_area_data_derive_the_offset_diagnosis observation calculation

/--
The reversal isolates gravity only with the paper's explicit assumption that
the source-absorber offset is unchanged when their relative positions invert.
-/
def GravityIsolationCalculation (framework : PoundRebkaFramework T) : Prop :=
  (framework.reversalExperimentAt framework.selectedRegime).PhysicalAt ∧
    framework.shiftReadoutAt framework.measuredTwoWayShift =
      .difference framework.upwardRecord framework.downwardRecord

theorem actual_reversal_dynamics_and_stability_isolate_gravity_with_residuals
    (framework : PoundRebkaFramework T) (observation : framework.ReversalObservation)
    (offsetStable : framework.inherentOffsetUnchangedByInversionAt
      framework.cobaltIronSource framework.ironAbsorber framework.selectedRegime)
    (calculation : framework.GravityIsolationCalculation) :
    framework.reversalDifferenceIsGravityShiftAt framework.upwardCorrectedShift
      framework.downwardCorrectedShift framework.measuredTwoWayShift framework.selectedRegime ∧
      framework.OriginalReversalDifferenceFormulaAt := by
  have records := framework.corrected_record_labels_evaluate_the_actual_weighted_counting_estimates observation
  have measured : framework.fractionalShiftValueAt framework.measuredTwoWayShift =
      (framework.reversalExperimentAt framework.selectedRegime).difference := by
    rw [fractionalShiftValueAt, calculation.2]
    rfl
  have arithmetic : framework.OriginalReversalDifferenceFormulaAt := by
    unfold OriginalReversalDifferenceFormulaAt
    rw [measured, records.1, records.2]
    rfl
  refine ⟨⟨arithmetic, ?_⟩, arithmetic⟩
  exact measured.trans (ReversalExperiment.inversion_stability_removes_only_the_intrinsic_offset_drift
    (framework.reversalExperimentAt framework.selectedRegime) calculation.1 offsetStable.2.2)

theorem gravity_isolation_calculation_retains_original_reversal_difference_formula
    (framework : PoundRebkaFramework T)
    (_setup : framework.ApparatusSetup)
    (_calibration : framework.SensitivityCalibration)
    (_controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (offsetStable : framework.inherentOffsetUnchangedByInversionAt
      framework.cobaltIronSource framework.ironAbsorber
        framework.selectedRegime)
    (calculation : framework.GravityIsolationCalculation) :
    framework.OriginalReversalDifferenceFormulaAt :=
  (framework.actual_reversal_dynamics_and_stability_isolate_gravity_with_residuals observation offsetStable calculation).2

/--
The extraction inputs for the final, approximately ten-day data set. The two-way measured shift is
not read off raw reversal records alone: the opposite-Doppler sensitivity
calibration and temperature/control package must already apply.
-/
def ObservedShiftCalculation (framework : PoundRebkaFramework T) : Prop :=
  framework.shiftReadoutAt framework.measuredTwoWayShift =
      .difference framework.upwardRecord framework.downwardRecord ∧
    framework.SamplingRecordsAt framework.upwardRecord framework.downwardRecord ∧
    framework.samplingModel.MomentsAt ∧
    framework.uncertaintyValueAt framework.reportedUncertainty = framework.samplingModel.rms

/-- The final calibrated two-way estimator and its RMS statistical uncertainty.
The first four days of Table I are a distinct reported data cohort. -/
def CalibratedObservedShift (framework : PoundRebkaFramework T) : Prop :=
  framework.observedShiftCalculatedAt framework.upwardRecord
    framework.downwardRecord framework.measuredTwoWayShift
      framework.reportedUncertainty framework.selectedRegime

theorem calibration_controls_and_reversal_extract_observed_shift
    (framework : PoundRebkaFramework T)
    (calibration : framework.SensitivityCalibration)
    (controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (calculation : framework.ObservedShiftCalculation) :
    framework.CalibratedObservedShift := by
  obtain ⟨encoding, records, moments, uncertainty⟩ := calculation
  have calibrated := framework.calibration_and_temperature_controls_realize_actual_counting_records calibration controls observation
  refine ⟨rfl, calibrated.1, calibrated.2,
    records, moments, ?_, uncertainty⟩
  rw [fractionalShiftValueAt, encoding]
  change (framework.recordDataAt framework.upwardRecord).correctedMean -
    (framework.recordDataAt framework.downwardRecord).correctedMean =
      (framework.samplingModel.experiment framework.samplingModel.observedOutcome).upward.correctedMean -
        (framework.samplingModel.experiment framework.samplingModel.observedOutcome).downward.correctedMean
  rw [records.1, records.2]

/-- Convert the paper's tabulated mantissa into a fractional frequency
shift in units of `10^(-15)`. -/
noncomputable def scaledByTenToMinusFifteen (mantissa : Real) : Real :=
  mantissa / (10 ^ (15 : Nat))

namespace ReportedData

/-- Literal displayed mantissas in Table I, with the superscript-a calibration flag. -/
structure TableRow where
  observed : Real
  uncertainty : Real
  temperatureCorrection : Real
  corrected : Real
  simultaneousCalibration : Bool

noncomputable def firstFourDaysUpward : Fin 6 -> TableRow :=
  ![⟨-11.5, 3.0, -9.2, -20.7, false⟩,
    ⟨-16.4, 2.2, -5.9, -22.3, true⟩,
    ⟨-13.8, 1.3, -5.3, -19.1, false⟩,
    ⟨-11.9, 2.1, -8.0, -19.9, true⟩,
    ⟨-8.7, 2.0, -10.5, -19.2, true⟩,
    ⟨-10.5, 2.0, -10.6, -21.0, false⟩]

noncomputable def firstFourDaysDownward : Fin 8 -> TableRow :=
  ![⟨-12.0, 4.1, -8.6, -20.6, false⟩,
    ⟨-5.7, 1.4, -9.6, -15.3, false⟩,
    ⟨-7.4, 2.1, -7.4, -14.8, true⟩,
    ⟨-6.5, 2.1, -5.8, -12.3, true⟩,
    ⟨-13.9, 3.1, -7.5, -21.4, true⟩,
    ⟨-6.6, 3.0, -5.7, -12.3, false⟩,
    ⟨-6.5, 2.0, -8.9, -15.4, true⟩,
    ⟨-10.0, 2.6, -7.9, -17.9, false⟩]

/-- The published weighted means are observations, not reconstructed weights
from rounded row errors; the calibration covariance and raw counts are absent. -/
noncomputable def firstFourDaysUpwardMean : Real := -19.7
noncomputable def firstFourDaysDownwardMean : Real := -15.5
noncomputable def firstFourDaysDifference : Real := firstFourDaysUpwardMean - firstFourDaysDownwardMean
noncomputable def firstFourDaysAverage : Real := (firstFourDaysUpwardMean + firstFourDaysDownwardMean) / 2
noncomputable def firstFourDaysRMS : Real := 1.1
noncomputable def finalApproximatelyTenDaysDifference : Real := -5.13
noncomputable def finalApproximatelyTenDaysRMS : Real := 0.51
noncomputable def finalPredictedDifference : Real := -4.92
noncomputable def finalPrintedRatio : Real := 1.05

theorem the_final_displayed_ratio_and_quotient_are_compatible_but_not_identical :
    (finalApproximatelyTenDaysDifference = -5.13 ∧ finalPredictedDifference = -4.92 ∧
      finalPrintedRatio = 1.05 ∧
      |finalPrintedRatio - finalApproximatelyTenDaysDifference / finalPredictedDifference| ≤ 0.10) ∧
    finalPrintedRatio ≠ finalApproximatelyTenDaysDifference / finalPredictedDifference := by
  norm_num [finalApproximatelyTenDaysDifference, finalPredictedDifference, finalPrintedRatio]

theorem the_four_day_table_and_final_ten_day_report_are_distinct_data :
    firstFourDaysDifference = -4.2 ∧ firstFourDaysAverage = -17.6 ∧
      firstFourDaysDifference ≠ finalApproximatelyTenDaysDifference ∧
      firstFourDaysRMS ≠ finalApproximatelyTenDaysRMS := by
  norm_num [firstFourDaysDifference, firstFourDaysAverage, firstFourDaysUpwardMean,
    firstFourDaysDownwardMean, firstFourDaysRMS, finalApproximatelyTenDaysDifference,
    finalApproximatelyTenDaysRMS]

theorem the_last_upward_row_does_not_have_exact_displayed_additive_arithmetic :
    (firstFourDaysUpward 5).observed + (firstFourDaysUpward 5).temperatureCorrection = -21.1 ∧
      (firstFourDaysUpward 5).observed + (firstFourDaysUpward 5).temperatureCorrection ≠
        (firstFourDaysUpward 5).corrected := by
  have lastRow : firstFourDaysUpward 5 = ⟨-10.5, 2.0, -10.6, -21.0, false⟩ := rfl
  rw [lastRow]
  norm_num

/-- An explicitly constructed possible rounding witness, not recovered raw data. -/
theorem the_nonexact_printed_row_is_compatible_with_an_exact_unrounded_sum :
    ∃ observed correction corrected : Real,
      corrected = observed + correction ∧
      |observed - (firstFourDaysUpward 5).observed| < 0.05 ∧
      |correction - (firstFourDaysUpward 5).temperatureCorrection| < 0.05 ∧
      |corrected - (firstFourDaysUpward 5).corrected| < 0.05 := by
  refine ⟨-10.46, -10.56, -21.02, ?_⟩
  have lastRow : firstFourDaysUpward 5 = ⟨-10.5, 2.0, -10.6, -21.0, false⟩ := rfl
  rw [lastRow]
  norm_num

end ReportedData

/-- Physical Review Letters pp. 340-341: the temperature-corrected two-way
fractional shift is `-(5.13 plus/minus 0.51) x 10^(-15)`, the Einstein
prediction is `-4.92 x 10^(-15)`, and the reported experimental-to-theoretical
ratio is `1.05 plus/minus 0.10`. The value bundle is paper-local; it does not
redo the calibration statistics or the gravitational prediction. -/
def ReportedTwoWayShiftValuesAt
    (framework : PoundRebkaFramework T) : Prop :=
  framework.fractionalShiftValueAt framework.measuredTwoWayShift =
      scaledByTenToMinusFifteen (-(513 / 100 : Real)) ∧
    framework.uncertaintyValueAt framework.reportedUncertainty =
      scaledByTenToMinusFifteen (51 / 100 : Real) ∧
      framework.fractionalShiftValueAt framework.predictedTwoWayShift =
        scaledByTenToMinusFifteen (-(492 / 100 : Real)) ∧
        framework.agreementRatioValueAt framework.agreementRatio =
          (105 / 100 : Real) ∧
          framework.uncertaintyValueAt framework.reportedRatioUncertainty =
            (10 / 100 : Real)

def PredictedShiftCalculation (framework : PoundRebkaFramework T) : Prop :=
  framework.modelOf framework.terrestrialRedshiftModel
      framework.einsteinGravityTheory /\
    framework.TwoWayPredictionGeometryAt /\
      framework.gravitationalPredictionCalculatedAt
        framework.terrestrialRedshiftModel framework.twoWayEffectiveBaseline
          framework.predictedTwoWayShift framework.selectedRegime

def AgreementCalculation (framework : PoundRebkaFramework T) : Prop :=
  framework.samplingModel.observedValue = scaledByTenToMinusFifteen (-(513 / 100 : Real)) ∧
    framework.samplingModel.rms = scaledByTenToMinusFifteen (51 / 100 : Real) ∧
    framework.fractionalShiftValueAt framework.predictedTwoWayShift =
      scaledByTenToMinusFifteen (-(492 / 100 : Real)) ∧
    framework.agreementRatioValueAt framework.agreementRatio = (105 / 100 : Real) ∧
    framework.uncertaintyValueAt framework.reportedRatioUncertainty = (10 / 100 : Real)

def EstablishedControlledRedshiftAgreement
    (framework : PoundRebkaFramework T) : Prop :=
  framework.ApparatusSetup /\
    framework.SensitivityCalibration /\
      framework.SystematicControlPackage /\
        framework.ReversalObservation /\
          framework.QualifiedOffsetDiagnosis /\
            framework.OriginalReversalArithmeticFormulaPackageAt /\
              framework.inherentOffsetUnchangedByInversionAt
                  framework.cobaltIronSource framework.ironAbsorber
                    framework.selectedRegime /\
                framework.reversalDifferenceIsGravityShiftAt
                  framework.upwardCorrectedShift framework.downwardCorrectedShift
                    framework.measuredTwoWayShift framework.selectedRegime /\
                framework.observedShiftCalculatedAt framework.upwardRecord
                  framework.downwardRecord framework.measuredTwoWayShift
                    framework.reportedUncertainty framework.selectedRegime /\
                framework.modelOf framework.terrestrialRedshiftModel
                  framework.einsteinGravityTheory /\
                framework.TwoWayPredictionGeometryAt /\
                  framework.gravitationalPredictionCalculatedAt
                    framework.terrestrialRedshiftModel
                      framework.twoWayEffectiveBaseline
                      framework.predictedTwoWayShift framework.selectedRegime /\
                framework.measuredAgreesWithPredictionAt
                  framework.measuredTwoWayShift framework.predictedTwoWayShift
                    framework.reportedUncertainty framework.selectedRegime /\
                framework.ratioCalculatedAt framework.measuredTwoWayShift
                  framework.predictedTwoWayShift framework.agreementRatio
                    framework.reportedRatioUncertainty framework.selectedRegime /\
                  framework.ReportedTwoWayShiftValuesAt

/-- The agreement calculation retains the literal pp. 340-341 measured,
predicted, and ratio values rather than only named agreement and ratio
predicates. -/
theorem agreement_calculation_retains_reported_two_way_shift_values
    (framework : PoundRebkaFramework T)
    (observed : framework.CalibratedObservedShift)
    (_predicted : framework.PredictedShiftCalculation)
    (agreement : framework.AgreementCalculation) :
    framework.ReportedTwoWayShiftValuesAt := by
  obtain ⟨_, _, _, _, _, measured, uncertainty⟩ := observed
  exact ⟨measured.trans agreement.1, uncertainty.trans agreement.2.1, agreement.2.2⟩

theorem numerical_report_comparison_establishes_finite_shift_and_ratio_agreement
    (framework : PoundRebkaFramework T) (reported : framework.ReportedTwoWayShiftValuesAt) :
    framework.measuredAgreesWithPredictionAt framework.measuredTwoWayShift framework.predictedTwoWayShift
      framework.reportedUncertainty framework.selectedRegime ∧
    framework.ratioCalculatedAt framework.measuredTwoWayShift framework.predictedTwoWayShift
      framework.agreementRatio framework.reportedRatioUncertainty framework.selectedRegime := by
  obtain ⟨measured, error, predicted, ratio, ratioError⟩ := reported
  constructor
  · unfold measuredAgreesWithPredictionAt
    rw [measured, predicted, error]
    norm_num [scaledByTenToMinusFifteen]
  · unfold ratioCalculatedAt exactMeasuredPredictionRatio
    rw [measured, predicted, ratio, ratioError]
    norm_num [scaledByTenToMinusFifteen]

theorem the_printed_ratio_is_not_the_exact_quotient_of_the_printed_shifts
    (framework : PoundRebkaFramework T) (reported : framework.ReportedTwoWayShiftValuesAt) :
    framework.exactMeasuredPredictionRatio framework.measuredTwoWayShift framework.predictedTwoWayShift = (513 : Real) / 492 ∧
      framework.agreementRatioValueAt framework.agreementRatio ≠
        framework.exactMeasuredPredictionRatio framework.measuredTwoWayShift framework.predictedTwoWayShift := by
  unfold exactMeasuredPredictionRatio
  rw [reported.1, reported.2.2.1, reported.2.2.2.1]
  norm_num [scaledByTenToMinusFifteen]

theorem the_calibrated_report_retains_rms_as_a_sampling_moment
    (framework : PoundRebkaFramework T) (observed : framework.CalibratedObservedShift) :
    framework.samplingModel.MomentsAt ∧
      0 ≤ framework.uncertaintyValueAt framework.reportedUncertainty ∧
      framework.uncertaintyValueAt framework.reportedUncertainty ^ 2 = framework.samplingModel.variance := by
  obtain ⟨_, _, _, _, moments, _, uncertainty⟩ := observed
  rw [uncertainty]
  exact ⟨moments, framework.samplingModel.rms_squared_is_the_actual_nonnegative_variance⟩

/--
The imported Einstein prediction is still tied to the paper's selected
reversal geometry: the 148-foot effective comparison is twice the 74-foot
tower separation rather than another label for that separation.
-/
theorem predicted_shift_calculation_retains_two_way_prediction_geometry
    (framework : PoundRebkaFramework T)
    (predicted : framework.PredictedShiftCalculation) :
    framework.TwoWayPredictionGeometryAt :=
  predicted.2.1

/-- The imported Einstein prediction retains actual `g h` and `-DeltaPhi / c^2`. -/
theorem predicted_shift_calculation_retains_einstein_potential_formula
    (framework : PoundRebkaFramework T)
    (predicted : framework.PredictedShiftCalculation) :
    0 < framework.localGravityAccelerationFeetPerSecondSquaredAt
          framework.terrestrialRedshiftModel framework.selectedRegime ∧
      0 < framework.referenceLightSpeedFeetPerSecondAt
          framework.terrestrialRedshiftModel framework.selectedRegime ∧
        framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
            framework.terrestrialRedshiftModel framework.twoWayEffectiveBaseline
              framework.selectedRegime =
          framework.localGravityAccelerationFeetPerSecondSquaredAt
              framework.terrestrialRedshiftModel framework.selectedRegime *
            framework.baselineLengthFeetAt framework.twoWayEffectiveBaseline ∧
          framework.fractionalShiftValueAt framework.predictedTwoWayShift =
            -(framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
                framework.terrestrialRedshiftModel
                  framework.twoWayEffectiveBaseline framework.selectedRegime /
              framework.referenceLightSpeedFeetPerSecondAt
                framework.terrestrialRedshiftModel framework.selectedRegime ^ 2) := by
  obtain ⟨_, _, effectivePotential, _, lightSpeed, shift⟩ := predicted
  exact ⟨effectivePotential.1, lightSpeed, effectivePotential.2.2, shift⟩

/-- Reversing the original 74-foot experiment doubles its gravitational potential. -/
theorem reversal_effective_baseline_doubles_gravitational_potential
    (framework : PoundRebkaFramework T)
    (predicted : framework.PredictedShiftCalculation) :
    framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
        framework.terrestrialRedshiftModel framework.twoWayEffectiveBaseline
          framework.selectedRegime =
      2 *
        framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
          framework.terrestrialRedshiftModel framework.towerBaseline
            framework.selectedRegime := by
  obtain ⟨_, geometry, effectivePotential, towerPotential, _, _⟩ := predicted
  have doubledHeight := geometry.2.2.2.2.2
  rw [effectivePotential.2.2, towerPotential.2.2, doubledHeight]
  ring

/-- Positive local gravity, height, and light speed fix the observed sign. -/
theorem positive_gravity_and_height_imply_negative_two_way_redshift
    (framework : PoundRebkaFramework T)
    (predicted : framework.PredictedShiftCalculation) :
    framework.fractionalShiftValueAt framework.predictedTwoWayShift < 0 := by
  obtain ⟨_, _, effectivePotential, _, positiveLightSpeed, shift⟩ := predicted
  have positivePotential :
      0 < framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
        framework.terrestrialRedshiftModel framework.twoWayEffectiveBaseline
          framework.selectedRegime := by
    rw [effectivePotential.2.2]
    exact mul_pos effectivePotential.1 effectivePotential.2.1
  rw [shift]
  exact neg_lt_zero.mpr
    (div_pos positivePotential (pow_pos positiveLightSpeed 2))

theorem two_way_prediction_is_twice_one_way_potential_shift
    (framework : PoundRebkaFramework T)
    (predicted : framework.PredictedShiftCalculation) :
    framework.fractionalShiftValueAt framework.predictedTwoWayShift =
      -(2 *
        framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
          framework.terrestrialRedshiftModel framework.towerBaseline
            framework.selectedRegime /
        framework.referenceLightSpeedFeetPerSecondAt
          framework.terrestrialRedshiftModel framework.selectedRegime ^ 2) := by
  have shift :=
    (framework.predicted_shift_calculation_retains_einstein_potential_formula
      predicted).2.2.2
  rw [framework.reversal_effective_baseline_doubles_gravitational_potential
    predicted] at shift
  exact shift

theorem reversal_controls_and_calculations_establish_redshift_agreement
    (framework : PoundRebkaFramework T)
    (setup : framework.ApparatusSetup)
    (calibration : framework.SensitivityCalibration)
    (controls : framework.SystematicControlPackage)
    (observation : framework.ReversalObservation)
    (offsetDiagnosis :
      framework.QualifiedOffsetDiagnosis /\
        framework.OriginalReversalAverageFormulaAt)
    (offsetStable : framework.inherentOffsetUnchangedByInversionAt
      framework.cobaltIronSource framework.ironAbsorber
        framework.selectedRegime)
    (isolation : framework.GravityIsolationCalculation)
    (observed : framework.CalibratedObservedShift)
    (predicted : framework.PredictedShiftCalculation)
    (agreement : framework.AgreementCalculation)
    (formula : framework.ReportedTwoWayShiftValuesAt) :
    framework.EstablishedControlledRedshiftAgreement := by
  have isolated :=
    framework.actual_reversal_dynamics_and_stability_isolate_gravity_with_residuals observation offsetStable isolation
  have reported := framework.agreement_calculation_retains_reported_two_way_shift_values observed predicted agreement
  have agreementResult := framework.numerical_report_comparison_establishes_finite_shift_and_ratio_agreement reported
  exact
    ⟨setup, calibration, controls, observation, offsetDiagnosis.1,
      ⟨offsetDiagnosis.2, isolated.2⟩, offsetStable, isolated.1, observed,
      predicted.1, predicted.2.1, predicted.2.2, agreementResult.1,
      agreementResult.2, formula⟩

def RedshiftInterpretationBridge (framework : PoundRebkaFramework T) : Prop :=
  framework.EstablishedControlledRedshiftAgreement ->
    framework.gravitationalFrequencyShiftDetectedAt
      framework.measuredTwoWayShift framework.selectedRegime

def EstablishedQualifiedRedshiftResult
    (framework : PoundRebkaFramework T) : Prop :=
  framework.EstablishedControlledRedshiftAgreement /\
    framework.gravitationalFrequencyShiftDetectedAt
        framework.measuredTwoWayShift framework.selectedRegime /\
      framework.substantiallyHigherPrecisionRequiresNewArrangementAt
        framework.selectedRegime

theorem controlled_agreement_and_interpretation_establish_qualified_result
    (framework : PoundRebkaFramework T)
    (agreement : framework.EstablishedControlledRedshiftAgreement)
    (interpretation : framework.RedshiftInterpretationBridge)
    (scope : framework.substantiallyHigherPrecisionRequiresNewArrangementAt
      framework.selectedRegime) :
    framework.EstablishedQualifiedRedshiftResult :=
  ⟨agreement, interpretation agreement, scope⟩

def toEvidenceSupportContext (framework : PoundRebkaFramework T) :
    EvidenceSupportContext T.Theory T.Model T.Evidence T.Regime where
  modelEvidence :=
    { accessible := framework.evidenceAccessibleAt
      obtains := framework.evidenceObtainedAt
      supportsModel := framework.evidenceSupportsModelAt }
  modelOf := framework.modelOf
  supportsTheory := framework.evidenceSupportsTheoryAt

def QualifiedResultSupportsRedshiftModel
    (framework : PoundRebkaFramework T) : Prop :=
  framework.EstablishedQualifiedRedshiftResult ->
    framework.evidenceSupportsModelAt framework.reportedExperimentEvidence
      framework.terrestrialRedshiftModel framework.selectedRegime

theorem qualified_result_realizes_model_support_only_through_bridge
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult)
    (accessible : framework.evidenceAccessibleAt
      framework.reportedExperimentEvidence framework.selectedRegime)
    (obtained : framework.evidenceObtainedAt
      framework.reportedExperimentEvidence framework.selectedRegime)
    (bridge : framework.QualifiedResultSupportsRedshiftModel) :
    framework.toEvidenceSupportContext.SupportsModel
      framework.reportedExperimentEvidence framework.terrestrialRedshiftModel
        framework.selectedRegime :=
  ⟨accessible, obtained, bridge result⟩

theorem model_support_reaches_gravity_theory_only_with_explicit_transfer
    (framework : PoundRebkaFramework T)
    (support : framework.toEvidenceSupportContext.SupportsModel
      framework.reportedExperimentEvidence framework.terrestrialRedshiftModel
        framework.selectedRegime)
    (transfer : framework.toEvidenceSupportContext.ModelEvidenceTransfersToTheory
      framework.terrestrialRedshiftModel framework.einsteinGravityTheory
        framework.selectedRegime) :
    framework.toEvidenceSupportContext.SupportsTheory
      framework.reportedExperimentEvidence framework.einsteinGravityTheory
        framework.selectedRegime :=
  support_for_model_reaches_theory_only_through_explicit_transfer
    framework.toEvidenceSupportContext framework.terrestrialRedshiftModel
      framework.einsteinGravityTheory framework.reportedExperimentEvidence
        framework.selectedRegime support transfer

/--
The controlled agreement already retains both literal reversal arithmetic
steps: the orientation average used for the other-origin offset and the
difference used for the gravity shift. No later redshift interpretation or
precision-scope premise is needed to recover them.
-/
theorem controlled_result_retains_original_reversal_arithmetic
    (framework : PoundRebkaFramework T)
    (agreement : framework.EstablishedControlledRedshiftAgreement) :
    framework.OriginalReversalArithmeticFormulaPackageAt := by
  rcases agreement with
    ⟨_setup, _calibration, _controls, _observation, _offsetDiagnosis,
      reversalArithmetic, _offsetStable, _isolated, _observed, _modelOf,
      _predictionGeometry, _predicted, _finiteAgreement, _ratio, _formula⟩
  exact reversalArithmetic

/--
The final result retains both literal reversal arithmetic steps: the
orientation average used for the other-origin offset and the difference used
for the gravity shift.
-/
theorem qualified_result_retains_original_reversal_arithmetic
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.OriginalReversalArithmeticFormulaPackageAt := by
  rcases result with ⟨agreement, _detected, _precisionScope⟩
  exact framework.controlled_result_retains_original_reversal_arithmetic
    agreement

/--
The final result retains the physical/effective baseline distinction and the
literal 74-to-148-foot doubling used by the imported prediction.
-/
theorem qualified_result_retains_two_way_prediction_geometry
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.TwoWayPredictionGeometryAt := by
  rcases result with ⟨agreement, _detected, _precisionScope⟩
  rcases agreement with
    ⟨_setup, _calibration, _controls, _observation, _offsetDiagnosis,
      _reversalArithmetic, _offsetStable, _isolated, _observed, _modelOf,
      predictionGeometry, _predicted, _finiteAgreement, _ratio, _formula⟩
  exact predictionGeometry

/-- The final experimental claim still retains the imported weak-field prediction. -/
theorem qualified_result_retains_einstein_potential_prediction
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.PredictedShiftCalculation := by
  rcases result with ⟨agreement, _detected, _precisionScope⟩
  rcases agreement with
    ⟨_setup, _calibration, _controls, _observation, _offsetDiagnosis,
      _reversalArithmetic, _offsetStable, _isolated, _observed, modelOf,
      predictionGeometry, prediction, _finiteAgreement, _ratio, _formula⟩
  exact ⟨modelOf, predictionGeometry, prediction⟩

theorem qualified_result_retains_negative_two_way_redshift
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.fractionalShiftValueAt framework.predictedTwoWayShift < 0 :=
  framework.positive_gravity_and_height_imply_negative_two_way_redshift
    (framework.qualified_result_retains_einstein_potential_prediction result)

/--
The qualified result still contains the three cautions that make the
experiment's inference honest: inversion stability is an independent premise,
agreement is only agreement within the reported uncertainty, and substantially
higher precision remains outside the reported arrangement.
-/
theorem qualified_result_retains_inversion_stability_uncertainty_and_scope
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.inherentOffsetUnchangedByInversionAt
        framework.cobaltIronSource framework.ironAbsorber
          framework.selectedRegime /\
      framework.measuredAgreesWithPredictionAt
        framework.measuredTwoWayShift framework.predictedTwoWayShift
          framework.reportedUncertainty framework.selectedRegime /\
        framework.substantiallyHigherPrecisionRequiresNewArrangementAt
          framework.selectedRegime := by
  rcases result with ⟨agreement, _detected, precisionScope⟩
  rcases agreement with
    ⟨_setup, _calibration, _controls, _observation, _offsetDiagnosis,
      _reversalArithmetic, offsetStable, _isolated, _observed, _modelOf,
      _predictionGeometry, _predicted, finiteAgreement, _ratio⟩
  exact ⟨offsetStable, finiteAgreement, precisionScope⟩

theorem controlled_result_retains_calibrated_counts_sampling_rms_and_the_gravity_residual
    (framework : PoundRebkaFramework T) (result : framework.EstablishedControlledRedshiftAgreement) :
    framework.CalibratedCountingRecordAt framework.upwardRecord ∧
      framework.CalibratedCountingRecordAt framework.downwardRecord ∧
      framework.samplingModel.MomentsAt ∧
      framework.uncertaintyValueAt framework.reportedUncertainty ^ 2 = framework.samplingModel.variance ∧
      framework.fractionalShiftValueAt framework.measuredTwoWayShift =
        2 * framework.physicalOneWayGravityShiftAt framework.selectedRegime +
          (framework.reversalExperimentAt framework.selectedRegime).residual := by
  obtain ⟨_, _, _, _, _, _, _, isolated, observed, _⟩ := result
  have rms := framework.the_calibrated_report_retains_rms_as_a_sampling_moment observed
  exact ⟨observed.2.1, observed.2.2.1, rms.1, rms.2.2, isolated.2⟩

theorem the_calibrated_observation_contains_actual_nonzero_sensitivity_periods
    (framework : PoundRebkaFramework T) (observed : framework.CalibratedObservedShift) :
    (∃ index, 0 < (framework.recordDataAt framework.upwardRecord).weight index ∧
      ((framework.recordDataAt framework.upwardRecord).period index).calibration.gain ≠ 0) ∧
    (∃ index, 0 < (framework.recordDataAt framework.downwardRecord).weight index ∧
      ((framework.recordDataAt framework.downwardRecord).period index).calibration.gain ≠ 0) := by
  obtain ⟨_, upward, downward, _⟩ := observed
  constructor
  · obtain ⟨index, positive⟩ := CountingSeries.normalized_counting_weights_have_an_actual_positive_weight_period
      (framework.recordDataAt framework.upwardRecord) upward.1.1
    exact ⟨index, positive, (upward.1.2 index).1.2.2.2⟩
  · obtain ⟨index, positive⟩ := CountingSeries.normalized_counting_weights_have_an_actual_positive_weight_period
      (framework.recordDataAt framework.downwardRecord) downward.1.1
    exact ⟨index, positive, (downward.1.2 index).1.2.2.2⟩

/--
The final qualified result retains the paper's inexact short-baseline offset
diagnostic, but this retained evidence is not used to manufacture the
separate inversion-stability premise.
-/
theorem qualified_result_retains_inexact_offset_diagnosis
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.QualifiedOffsetDiagnosis := by
  rcases result with ⟨agreement, _detected, _precisionScope⟩
  rcases agreement with
    ⟨_setup, _calibration, _controls, _observation, offsetDiagnosis,
      _reversalArithmetic, _offsetStable, _isolated, _observed, _modelOf,
      _predictionGeometry, _predicted, _finiteAgreement, _ratio⟩
  exact offsetDiagnosis

/--
The final result still remembers that the two reversal records and the two
baseline roles are physically distinct; a collapsed experiment cannot inherit
the reported redshift conclusion through relation names alone.
-/
theorem qualified_result_retains_noncollapsed_reversal_and_baseline
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    framework.DistinctReversalGeometry /\
      framework.DistinctBaselineControl := by
  rcases result with ⟨agreement, _detected, _precisionScope⟩
  rcases agreement with
    ⟨_setup, _calibration, controls, observation, _offsetDiagnosis,
      _reversalArithmetic, _offsetStable, _isolated, _observed, _modelOf,
      _predictionGeometry, _predicted, _finiteAgreement, _ratio, _formula⟩
  exact ⟨observation.1, controls.1⟩

/--
The shared resonance experiment retains the actual Fe-57 source, opposite
propagation directions, Doppler calibration, corrected shift, imported
prediction, and finite reported uncertainty. Source/absorber, temperature,
monitor, offset, and inversion facts stay attached to the paper-local relations.
-/
def toControlledResonanceModelTestContext
    (framework : PoundRebkaFramework T) :
    ControlledResonanceModelTestContext
      T.Model T.Evidence T.Source T.Direction T.Calibration T.Shift T.Shift
        T.Uncertainty T.Regime where
  selectedModel := framework.terrestrialRedshiftModel
  selectedExperiment := framework.reportedExperimentEvidence
  selectedResonance := framework.cobaltIronSource
  selectedFirstConfiguration := framework.upwardDirection
  selectedSecondConfiguration := framework.downwardDirection
  selectedReference := framework.dopplerCalibration
  selectedReadout := framework.measuredTwoWayShift
  selectedOutcome := framework.predictedTwoWayShift
  selectedSensitivity := framework.reportedUncertainty
  selectedRegime := framework.selectedRegime
  selectedBranch := .reversalFiniteUncertaintyAgreement
  validity.validAt := fun model regime =>
    model = framework.terrestrialRedshiftModel /\
      regime = framework.selectedRegime /\
        framework.modelOf model framework.einsteinGravityTheory
  resonanceSelectedAt := fun source evidence model regime =>
    source = framework.cobaltIronSource /\
      evidence = framework.reportedExperimentEvidence /\
        model = framework.terrestrialRedshiftModel /\
          regime = framework.selectedRegime /\
            framework.ApparatusSetup
  configurationsComparedAt := fun first second evidence regime =>
    first = framework.upwardDirection /\
      second = framework.downwardDirection /\
        evidence = framework.reportedExperimentEvidence /\
          regime = framework.selectedRegime /\
            framework.ReversalObservation
  referenceProtectedAt := fun calibration source evidence regime =>
    calibration = framework.dopplerCalibration /\
      source = framework.cobaltIronSource /\
        evidence = framework.reportedExperimentEvidence /\
          regime = framework.selectedRegime /\
            framework.SensitivityCalibration /\
              framework.SystematicControlPackage
  resonanceMeasuredAcrossConfigurationsAt :=
    fun source first second calibration evidence regime =>
      source = framework.cobaltIronSource /\
        first = framework.upwardDirection /\
          second = framework.downwardDirection /\
            calibration = framework.dopplerCalibration /\
              evidence = framework.reportedExperimentEvidence /\
                regime = framework.selectedRegime /\
                  framework.ReversalObservation /\
                    framework.SystematicControlPackage
  finiteSensitivityEstablishedAt :=
    fun uncertainty observed source evidence regime =>
      uncertainty = framework.reportedUncertainty /\
        observed = framework.measuredTwoWayShift /\
          source = framework.cobaltIronSource /\
            evidence = framework.reportedExperimentEvidence /\
              regime = framework.selectedRegime /\
                0 < framework.uncertaintyValueAt uncertainty /\
                  framework.ReportedTwoWayShiftValuesAt
  observedReadoutObtainedAt :=
    fun observed source first second evidence regime =>
      observed = framework.measuredTwoWayShift /\
        source = framework.cobaltIronSource /\
          first = framework.upwardDirection /\
            second = framework.downwardDirection /\
              evidence = framework.reportedExperimentEvidence /\
                regime = framework.selectedRegime /\
                  framework.observedShiftCalculatedAt
                    framework.upwardRecord framework.downwardRecord observed
                      framework.reportedUncertainty regime
  sourceModelCalculationCompletedAt :=
    fun branch model source observed uncertainty predicted regime =>
      branch = .reversalFiniteUncertaintyAgreement /\
        model = framework.terrestrialRedshiftModel /\
          source = framework.cobaltIronSource /\
            observed = framework.measuredTwoWayShift /\
              uncertainty = framework.reportedUncertainty /\
                predicted = framework.predictedTwoWayShift /\
                  regime = framework.selectedRegime /\
                    framework.inherentOffsetUnchangedByInversionAt
                        framework.cobaltIronSource framework.ironAbsorber
                          regime /\
                      framework.TwoWayPredictionGeometryAt /\
                        framework.gravitationalPredictionCalculatedAt
                            model framework.twoWayEffectiveBaseline predicted
                              regime /\
                          framework.measuredAgreesWithPredictionAt
                            observed predicted uncertainty regime
  modelTestConclusionObtainsAt :=
    fun branch model evidence source observed predicted uncertainty regime =>
      branch = .reversalFiniteUncertaintyAgreement /\
        model = framework.terrestrialRedshiftModel /\
          evidence = framework.reportedExperimentEvidence /\
            source = framework.cobaltIronSource /\
              observed = framework.measuredTwoWayShift /\
                predicted = framework.predictedTwoWayShift /\
                  uncertainty = framework.reportedUncertainty /\
                    regime = framework.selectedRegime /\
                      framework.measuredAgreesWithPredictionAt
                          observed predicted uncertainty regime /\
                        framework.ReportedTwoWayShiftValuesAt
  evidenceAccessibleAt := framework.evidenceAccessibleAt
  evidenceObtainedAt := framework.evidenceObtainedAt
  evidenceSupportsModelAt := framework.evidenceSupportsModelAt

/-- The actual reported controlled agreement inhabits every shared physical role. -/
theorem pound_rebka_controlled_agreement_realizes_nonvacuous_resonance_test
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedControlledRedshiftAgreement) :
    framework.toControlledResonanceModelTestContext
      |>.NonvacuousControlledResonanceModelTestAt := by
  obtain ⟨apparatus, calibration, controls, observation, _diagnosis,
      _arithmetic, stable, _isolated, observed, modelOf,
      geometry, predicted, agreement, _ratio, reported⟩ := result
  have positiveUncertainty :
      0 < framework.uncertaintyValueAt framework.reportedUncertainty := by
    rw [reported.2.1]
    norm_num [scaledByTenToMinusFifteen]
  simp [ControlledResonanceModelTestContext.NonvacuousControlledResonanceModelTestAt,
    ControlledResonanceModelTestContext.SelectedControlledResonanceSetupAt,
    ControlledResonanceModelTestContext.SelectedFiniteSensitivityResonanceReadoutAt,
    ControlledResonanceModelTestContext.SelectedCalculatedResonanceModelConclusionAt,
    toControlledResonanceModelTestContext, apparatus, calibration, controls,
    observation, observation.1.1, stable, observed, modelOf, geometry,
    predicted, agreement, reported, positiveUncertainty]

/-- Pound-Rebka provenance retains its literal reversal, baseline, and shift formulas. -/
def poundRebkaControlledResonanceDerivationObtains
    (framework : PoundRebkaFramework T) :
    PoundRebkaControlledResonanceDerivation -> Prop
  | .dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement =>
      framework.EstablishedControlledRedshiftAgreement /\
        framework.OriginalReversalArithmeticFormulaPackageAt /\
          framework.OriginalTwoWayBaselineFormulaAt /\
            framework.ReportedTwoWayShiftValuesAt

theorem
    pound_rebka_reversal_inputs_realize_source_structural_resonance_explanation
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedControlledRedshiftAgreement) :
    framework.toControlledResonanceModelTestContext
      |>.SourceStructuralControlledResonanceModelTestExplanationAt
        .dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement
          framework.poundRebkaControlledResonanceDerivationObtains := by
  have arithmetic := framework.controlled_result_retains_original_reversal_arithmetic
    result
  have complete := result
  obtain ⟨_apparatus, _calibration, _controls, _observation, _diagnosis,
      _arithmetic, _stable, _isolated, _observed, _modelOf,
      geometry, _predicted, _agreement, _ratio, reported⟩ := result
  have source :
      framework.poundRebkaControlledResonanceDerivationObtains
        .dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement :=
    ⟨complete, arithmetic, geometry.2, reported⟩
  exact
    framework.toControlledResonanceModelTestContext
      |>.source_derivation_and_nonvacuous_resonance_test_realize_source_structural_explanation
        .dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement
          framework.poundRebkaControlledResonanceDerivationObtains source
            (framework
              |>.pound_rebka_controlled_agreement_realizes_nonvacuous_resonance_test
                complete)

theorem source_structural_pound_rebka_resonance_retains_original_formulas
    (framework : PoundRebkaFramework T)
    (explanation :
      framework.toControlledResonanceModelTestContext
        |>.SourceStructuralControlledResonanceModelTestExplanationAt
          .dopplerCalibratedReversalOffsetIsolationAndFiniteRedshiftAgreement
            framework.poundRebkaControlledResonanceDerivationObtains) :
    framework.OriginalReversalArithmeticFormulaPackageAt /\
      framework.OriginalTwoWayBaselineFormulaAt /\
        framework.ReportedTwoWayShiftValuesAt :=
  (framework.toControlledResonanceModelTestContext
    |>.source_structural_resonance_test_explanation_exposes_derivation
      explanation).2

theorem
    pound_rebka_resonance_test_preserves_inversion_stability_and_finite_agreement
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult) :
    (framework.toControlledResonanceModelTestContext
        |>.NonvacuousControlledResonanceModelTestAt) /\
      framework.inherentOffsetUnchangedByInversionAt
          framework.cobaltIronSource framework.ironAbsorber
            framework.selectedRegime /\
        framework.measuredAgreesWithPredictionAt
            framework.measuredTwoWayShift framework.predictedTwoWayShift
              framework.reportedUncertainty framework.selectedRegime /\
          framework.substantiallyHigherPrecisionRequiresNewArrangementAt
            framework.selectedRegime := by
  have cautions :=
    framework.qualified_result_retains_inversion_stability_uncertainty_and_scope
      result
  exact
    ⟨framework
        |>.pound_rebka_controlled_agreement_realizes_nonvacuous_resonance_test
          result.1,
      cautions⟩

theorem
    pound_rebka_resonance_and_explicit_bridge_establish_selected_model_support
    (framework : PoundRebkaFramework T)
    (result : framework.EstablishedQualifiedRedshiftResult)
    (accessible : framework.evidenceAccessibleAt
      framework.reportedExperimentEvidence framework.selectedRegime)
    (obtained : framework.evidenceObtainedAt
      framework.reportedExperimentEvidence framework.selectedRegime)
    (bridge : framework.QualifiedResultSupportsRedshiftModel) :
    framework.toControlledResonanceModelTestContext.toModelEvidenceContext
      |>.SupportsModel framework.reportedExperimentEvidence
        framework.terrestrialRedshiftModel framework.selectedRegime :=
  framework.toControlledResonanceModelTestContext
    |>.controlled_resonance_model_support_requires_independent_evidence_bridge
      (framework
        |>.pound_rebka_controlled_agreement_realizes_nonvacuous_resonance_test
          result.1)
      accessible obtained (fun _ => bridge result)

namespace Countermodels

structure ReducedWeakFieldPredictionReadout where
  towerHeightFeet : Real
  effectiveHeightFeet : Real
  localGravityAcceleration : Real
  referenceLightSpeed : Real
  oneWayPotentialDifference : Real
  twoWayPotentialDifference : Real
  predictedFractionalShift : Real

def HasWeakFieldTwoWayGeometryAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.towerHeightFeet = 74 ∧
    readout.effectiveHeightFeet = 148 ∧
      readout.effectiveHeightFeet = 2 * readout.towerHeightFeet

def HasPositiveWeakFieldScalesAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  0 < readout.localGravityAcceleration ∧ 0 < readout.referenceLightSpeed

def HasWeakFieldPotentialHeightLawAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.oneWayPotentialDifference =
      readout.localGravityAcceleration * readout.towerHeightFeet ∧
    readout.twoWayPotentialDifference =
      readout.localGravityAcceleration * readout.effectiveHeightFeet

def HasEinsteinWeakFieldFrequencyShiftAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.predictedFractionalShift =
    -(readout.twoWayPotentialDifference / readout.referenceLightSpeed ^ 2)

def HasOneWayWeakFieldFrequencyShiftAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.predictedFractionalShift =
    -(readout.oneWayPotentialDifference / readout.referenceLightSpeed ^ 2)

def HasNegativeWeakFieldPredictionAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.predictedFractionalShift < 0

def HasReportedWeakFieldPredictedMantissaAt
    (readout : ReducedWeakFieldPredictionReadout) : Prop :=
  readout.predictedFractionalShift =
    scaledByTenToMinusFifteen (-(492 / 100 : Real))

noncomputable def correctWeakFieldTwoWayPrediction :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := 1
  referenceLightSpeed := 1
  oneWayPotentialDifference := 74
  twoWayPotentialDifference := 148
  predictedFractionalShift := -148

theorem weak_field_two_way_prediction_is_nonvacuously_realized :
    HasWeakFieldTwoWayGeometryAt correctWeakFieldTwoWayPrediction ∧
      HasPositiveWeakFieldScalesAt correctWeakFieldTwoWayPrediction ∧
        HasWeakFieldPotentialHeightLawAt correctWeakFieldTwoWayPrediction ∧
          HasEinsteinWeakFieldFrequencyShiftAt
              correctWeakFieldTwoWayPrediction ∧
            HasNegativeWeakFieldPredictionAt
              correctWeakFieldTwoWayPrediction := by
  norm_num [HasWeakFieldTwoWayGeometryAt, HasPositiveWeakFieldScalesAt,
    HasWeakFieldPotentialHeightLawAt, HasEinsteinWeakFieldFrequencyShiftAt,
    HasNegativeWeakFieldPredictionAt, correctWeakFieldTwoWayPrediction]

noncomputable def correctGeometryWithoutPotentialHeightLaw :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := 1
  referenceLightSpeed := 1
  oneWayPotentialDifference := 0
  twoWayPotentialDifference := 0
  predictedFractionalShift := 0

theorem correct_two_way_geometry_does_not_supply_potential_height_law :
    HasWeakFieldTwoWayGeometryAt correctGeometryWithoutPotentialHeightLaw ∧
      HasPositiveWeakFieldScalesAt correctGeometryWithoutPotentialHeightLaw ∧
        ¬HasWeakFieldPotentialHeightLawAt
          correctGeometryWithoutPotentialHeightLaw := by
  norm_num [HasWeakFieldTwoWayGeometryAt, HasPositiveWeakFieldScalesAt,
    HasWeakFieldPotentialHeightLawAt, correctGeometryWithoutPotentialHeightLaw]

noncomputable def correctPotentialWithoutEinsteinFrequencyPrediction :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := 1
  referenceLightSpeed := 1
  oneWayPotentialDifference := 74
  twoWayPotentialDifference := 148
  predictedFractionalShift := 0

theorem potential_height_law_does_not_supply_einstein_frequency_prediction :
    HasWeakFieldTwoWayGeometryAt
          correctPotentialWithoutEinsteinFrequencyPrediction ∧
      HasPositiveWeakFieldScalesAt
          correctPotentialWithoutEinsteinFrequencyPrediction ∧
        HasWeakFieldPotentialHeightLawAt
            correctPotentialWithoutEinsteinFrequencyPrediction ∧
          ¬HasEinsteinWeakFieldFrequencyShiftAt
            correctPotentialWithoutEinsteinFrequencyPrediction := by
  norm_num [HasWeakFieldTwoWayGeometryAt, HasPositiveWeakFieldScalesAt,
    HasWeakFieldPotentialHeightLawAt, HasEinsteinWeakFieldFrequencyShiftAt,
    correctPotentialWithoutEinsteinFrequencyPrediction]

noncomputable def oneWayHeightSubstitutedForTwoWayPrediction :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := 1
  referenceLightSpeed := 1
  oneWayPotentialDifference := 74
  twoWayPotentialDifference := 148
  predictedFractionalShift := -74

theorem one_way_height_does_not_supply_two_way_frequency_prediction :
    HasWeakFieldTwoWayGeometryAt
          oneWayHeightSubstitutedForTwoWayPrediction ∧
      HasPositiveWeakFieldScalesAt
          oneWayHeightSubstitutedForTwoWayPrediction ∧
        HasWeakFieldPotentialHeightLawAt
            oneWayHeightSubstitutedForTwoWayPrediction ∧
          HasOneWayWeakFieldFrequencyShiftAt
              oneWayHeightSubstitutedForTwoWayPrediction ∧
            ¬HasEinsteinWeakFieldFrequencyShiftAt
              oneWayHeightSubstitutedForTwoWayPrediction := by
  norm_num [HasWeakFieldTwoWayGeometryAt, HasPositiveWeakFieldScalesAt,
    HasWeakFieldPotentialHeightLawAt, HasEinsteinWeakFieldFrequencyShiftAt,
    HasOneWayWeakFieldFrequencyShiftAt,
    oneWayHeightSubstitutedForTwoWayPrediction]

noncomputable def reportedMantissaWithoutEinsteinPrediction :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := 1
  referenceLightSpeed := 1
  oneWayPotentialDifference := 74
  twoWayPotentialDifference := 148
  predictedFractionalShift :=
    scaledByTenToMinusFifteen (-(492 / 100 : Real))

theorem reported_prediction_mantissa_does_not_supply_einstein_formula :
    HasReportedWeakFieldPredictedMantissaAt
          reportedMantissaWithoutEinsteinPrediction ∧
      HasWeakFieldTwoWayGeometryAt
          reportedMantissaWithoutEinsteinPrediction ∧
        HasPositiveWeakFieldScalesAt
            reportedMantissaWithoutEinsteinPrediction ∧
          HasWeakFieldPotentialHeightLawAt
              reportedMantissaWithoutEinsteinPrediction ∧
            ¬HasEinsteinWeakFieldFrequencyShiftAt
              reportedMantissaWithoutEinsteinPrediction := by
  norm_num [HasReportedWeakFieldPredictedMantissaAt,
    HasWeakFieldTwoWayGeometryAt, HasPositiveWeakFieldScalesAt,
    HasWeakFieldPotentialHeightLawAt, HasEinsteinWeakFieldFrequencyShiftAt,
    reportedMantissaWithoutEinsteinPrediction, scaledByTenToMinusFifteen]

noncomputable def reversedGravityOrientationWithPositiveShift :
    ReducedWeakFieldPredictionReadout where
  towerHeightFeet := 74
  effectiveHeightFeet := 148
  localGravityAcceleration := -1
  referenceLightSpeed := 1
  oneWayPotentialDifference := -74
  twoWayPotentialDifference := -148
  predictedFractionalShift := 148

theorem unsigned_potential_frequency_formula_does_not_fix_redshift_sign :
    HasWeakFieldTwoWayGeometryAt
          reversedGravityOrientationWithPositiveShift ∧
      HasWeakFieldPotentialHeightLawAt
          reversedGravityOrientationWithPositiveShift ∧
        HasEinsteinWeakFieldFrequencyShiftAt
            reversedGravityOrientationWithPositiveShift ∧
          0 < reversedGravityOrientationWithPositiveShift.referenceLightSpeed ∧
            ¬HasNegativeWeakFieldPredictionAt
              reversedGravityOrientationWithPositiveShift := by
  norm_num [HasWeakFieldTwoWayGeometryAt, HasWeakFieldPotentialHeightLawAt,
    HasEinsteinWeakFieldFrequencyShiftAt, HasNegativeWeakFieldPredictionAt,
    reversedGravityOrientationWithPositiveShift]

structure ReducedAgreementRatioReadout where
  measuredShiftValue : Real
  predictedShiftValue : Real
  reportedShiftUncertaintyValue : Real
  reportedRatioValue : Real
  reportedRatioUncertaintyValue : Real
  namedAgreementResidualValue : Real

def HasNamedFiniteAgreementAt
    (readout : ReducedAgreementRatioReadout) : Prop :=
  |readout.measuredShiftValue - readout.predictedShiftValue| ≤
      readout.reportedShiftUncertaintyValue /\
    0 < readout.reportedShiftUncertaintyValue /\
      0 < readout.reportedRatioUncertaintyValue /\
        readout.namedAgreementResidualValue = 0

noncomputable def namedAgreementWithoutReportedRatio :
    ReducedAgreementRatioReadout where
  measuredShiftValue := -(513 / 100 : Real)
  predictedShiftValue := -(492 / 100 : Real)
  reportedShiftUncertaintyValue := (51 : Real) / 100
  reportedRatioValue := 0
  reportedRatioUncertaintyValue := (10 : Real) / 100
  namedAgreementResidualValue := 0

theorem named_agreement_does_not_supply_reported_ratio_value :
    HasNamedFiniteAgreementAt namedAgreementWithoutReportedRatio /\
      namedAgreementWithoutReportedRatio.reportedRatioValue ≠
        (105 / 100 : Real) := by
  norm_num [HasNamedFiniteAgreementAt, namedAgreementWithoutReportedRatio]

structure ReducedReversalArithmeticReadout where
  risingRecordIndex : Nat
  fallingRecordIndex : Nat
  risingCorrectedShiftValue : Real
  fallingCorrectedShiftValue : Real
  orientationAverageValue : Real
  twoWayShiftValue : Real
  namedAverageResidualValue : Real
  namedDifferenceResidualValue : Real

def HasNamedReversalAverageAt
    (readout : ReducedReversalArithmeticReadout) : Prop :=
  readout.risingRecordIndex ≠ readout.fallingRecordIndex /\
    readout.risingCorrectedShiftValue ≠ readout.fallingCorrectedShiftValue /\
      readout.namedAverageResidualValue = 0

def HasNamedReversalDifferenceAt
    (readout : ReducedReversalArithmeticReadout) : Prop :=
  readout.risingRecordIndex ≠ readout.fallingRecordIndex /\
    readout.risingCorrectedShiftValue ≠ readout.fallingCorrectedShiftValue /\
      readout.namedDifferenceResidualValue = 0

def RetainsOriginalReversalArithmeticAt
    (readout : ReducedReversalArithmeticReadout) : Prop :=
  readout.orientationAverageValue =
      (readout.risingCorrectedShiftValue +
        readout.fallingCorrectedShiftValue) / 2 /\
    readout.twoWayShiftValue =
      readout.risingCorrectedShiftValue - readout.fallingCorrectedShiftValue

/--
The named offset and gravity-isolation relations can both hold while the
selected shift values violate the actual rising/falling average and
difference formulas.
-/
noncomputable def namedReversalArithmeticWithoutFormulas :
    ReducedReversalArithmeticReadout where
  risingRecordIndex := 0
  fallingRecordIndex := 1
  risingCorrectedShiftValue := -(197 / 10 : Real)
  fallingCorrectedShiftValue := -(155 / 10 : Real)
  orientationAverageValue := 0
  twoWayShiftValue := 0
  namedAverageResidualValue := 0
  namedDifferenceResidualValue := 0

theorem named_reversal_relations_do_not_supply_original_arithmetic_formulas :
    HasNamedReversalAverageAt namedReversalArithmeticWithoutFormulas /\
      HasNamedReversalDifferenceAt
          namedReversalArithmeticWithoutFormulas /\
        ¬RetainsOriginalReversalArithmeticAt
          namedReversalArithmeticWithoutFormulas := by
  norm_num [HasNamedReversalAverageAt, HasNamedReversalDifferenceAt,
    RetainsOriginalReversalArithmeticAt,
    namedReversalArithmeticWithoutFormulas]

structure ReducedReversalGeometryReadout where
  risingRecordIndex : Nat
  fallingRecordIndex : Nat
  risingDirectionSign : Int
  fallingDirectionSign : Int
  risingPropagationResidualValue : Real
  fallingPropagationResidualValue : Real
  risingRecordResidualValue : Real
  fallingRecordResidualValue : Real

def HasNamedRisingPropagationAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  (readout.risingDirectionSign = -1 \/ readout.risingDirectionSign = 1) /\
    readout.risingPropagationResidualValue = 0

def HasNamedFallingPropagationAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  (readout.fallingDirectionSign = -1 \/
      readout.fallingDirectionSign = 1) /\
    readout.fallingPropagationResidualValue = 0

def HasNamedRisingRecordAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  readout.risingRecordResidualValue = 0

def HasNamedFallingRecordAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  readout.fallingRecordResidualValue = 0

def HasDistinctReversalGeometryAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  readout.risingDirectionSign ≠ readout.fallingDirectionSign /\
    readout.risingRecordIndex ≠ readout.fallingRecordIndex

def HasReversalObservationAt
    (readout : ReducedReversalGeometryReadout) : Prop :=
  HasDistinctReversalGeometryAt readout /\
    HasNamedRisingRecordAt readout /\
      HasNamedFallingRecordAt readout /\
        HasNamedRisingPropagationAt readout /\
          HasNamedFallingPropagationAt readout

def collapsedDirectionExperiment : ReducedReversalGeometryReadout where
  risingRecordIndex := 0
  fallingRecordIndex := 1
  risingDirectionSign := 1
  fallingDirectionSign := 1
  risingPropagationResidualValue := 0
  fallingPropagationResidualValue := 0
  risingRecordResidualValue := 0
  fallingRecordResidualValue := 0

def collapsedRecordExperiment : ReducedReversalGeometryReadout where
  risingRecordIndex := 0
  fallingRecordIndex := 0
  risingDirectionSign := 1
  fallingDirectionSign := -1
  risingPropagationResidualValue := 0
  fallingPropagationResidualValue := 0
  risingRecordResidualValue := 0
  fallingRecordResidualValue := 0

structure ReducedBaselineGeometryReadout where
  towerBaselineIndex : Nat
  twoWayBaselineIndex : Nat
  closeBaselineIndex : Nat
  towerLengthFeet : Real
  twoWayLengthFeet : Real
  closeLengthFeet : Real
  namedTwoWayResidualValue : Real
  namedCloseBaselineResidualValue : Real

def HasNamedTwoWayPredictionAt
    (readout : ReducedBaselineGeometryReadout) : Prop :=
  readout.towerBaselineIndex ≠ readout.twoWayBaselineIndex /\
    0 < readout.towerLengthFeet /\
      0 < readout.twoWayLengthFeet /\
        readout.namedTwoWayResidualValue = 0

def RetainsOriginalTwoWayHeightFormulaAt
    (readout : ReducedBaselineGeometryReadout) : Prop :=
  readout.towerBaselineIndex ≠ readout.twoWayBaselineIndex /\
    readout.twoWayBaselineIndex ≠ readout.closeBaselineIndex /\
      readout.towerLengthFeet = 74 /\
        readout.twoWayLengthFeet = 148 /\
          readout.twoWayLengthFeet = 2 * readout.towerLengthFeet

def HasNamedCloseBaselineControlAt
    (readout : ReducedBaselineGeometryReadout) : Prop :=
  0 < readout.towerLengthFeet /\
    0 < readout.closeLengthFeet /\
      readout.namedCloseBaselineResidualValue = 0

def HasDistinctBaselineControlAt
    (readout : ReducedBaselineGeometryReadout) : Prop :=
  readout.towerBaselineIndex ≠ readout.closeBaselineIndex

def HasSystematicBaselineControlAt
    (readout : ReducedBaselineGeometryReadout) : Prop :=
  HasNamedCloseBaselineControlAt readout /\
    HasDistinctBaselineControlAt readout

noncomputable def collapsedBaselineExperiment :
    ReducedBaselineGeometryReadout where
  towerBaselineIndex := 0
  twoWayBaselineIndex := 1
  closeBaselineIndex := 0
  towerLengthFeet := 74
  twoWayLengthFeet := 148
  closeLengthFeet := 74
  namedTwoWayResidualValue := 0
  namedCloseBaselineResidualValue := 0

/--
A named reversal-to-effective-baseline relation can hold while the selected
effective baseline is assigned the wrong length. The 74-to-148-foot formula
therefore cannot be recovered from the relation name alone.
-/
noncomputable def namedTwoWayPredictionWithoutHeightFormula :
    ReducedBaselineGeometryReadout where
  towerBaselineIndex := 0
  twoWayBaselineIndex := 1
  closeBaselineIndex := 2
  towerLengthFeet := 74
  twoWayLengthFeet := 74
  closeLengthFeet := (1 : Real) / 2
  namedTwoWayResidualValue := 0
  namedCloseBaselineResidualValue := 0

theorem
    named_two_way_prediction_relation_does_not_supply_original_height_formula :
    HasNamedTwoWayPredictionAt
        namedTwoWayPredictionWithoutHeightFormula /\
      ¬RetainsOriginalTwoWayHeightFormulaAt
        namedTwoWayPredictionWithoutHeightFormula := by
  norm_num [HasNamedTwoWayPredictionAt,
    RetainsOriginalTwoWayHeightFormulaAt,
    namedTwoWayPredictionWithoutHeightFormula]

/--
Named upward and downward propagation predicates do not create two physical
directions when the selected directions are equal.
-/
theorem named_reversal_relations_do_not_supply_distinct_directions :
    HasNamedRisingPropagationAt collapsedDirectionExperiment /\
      HasNamedFallingPropagationAt collapsedDirectionExperiment /\
        ¬HasDistinctReversalGeometryAt collapsedDirectionExperiment /\
          ¬HasReversalObservationAt collapsedDirectionExperiment := by
  norm_num [HasNamedRisingPropagationAt, HasNamedFallingPropagationAt,
    HasDistinctReversalGeometryAt, HasReversalObservationAt,
    collapsedDirectionExperiment]

/--
Two named record slots do not create a reversal observation when both slots
select the same record.
-/
theorem named_reversal_relations_do_not_supply_distinct_records :
    HasNamedRisingRecordAt collapsedRecordExperiment /\
      HasNamedFallingRecordAt collapsedRecordExperiment /\
        ¬HasDistinctReversalGeometryAt collapsedRecordExperiment /\
          ¬HasReversalObservationAt collapsedRecordExperiment := by
  norm_num [HasNamedRisingRecordAt, HasNamedFallingRecordAt,
    HasDistinctReversalGeometryAt, HasReversalObservationAt,
    collapsedRecordExperiment]

/--
Declaring a close-baseline control relation does not make it a distinct
control if it selects the main tower baseline itself.
-/
theorem named_close_baseline_relation_does_not_supply_distinct_control :
    HasNamedCloseBaselineControlAt collapsedBaselineExperiment /\
      ¬HasDistinctBaselineControlAt collapsedBaselineExperiment /\
        ¬HasSystematicBaselineControlAt collapsedBaselineExperiment := by
  norm_num [HasNamedCloseBaselineControlAt, HasDistinctBaselineControlAt,
    HasSystematicBaselineControlAt, collapsedBaselineExperiment]

/--
A pair of reversal records can exist while the inherent source-absorber
offset drifts under inversion. The experimental record therefore cannot
replace Pound and Rebka's separate stability premise.
-/
structure ReducedInversionReadout where
  risingRecordIndex : Nat
  fallingRecordIndex : Nat
  risingCorrectedShift : Real
  fallingCorrectedShift : Real
  offsetBeforeInversion : Real
  offsetAfterInversion : Real

def reversalRecordsObtained (readout : ReducedInversionReadout) : Prop :=
  readout.risingRecordIndex ≠ readout.fallingRecordIndex /\
    readout.risingCorrectedShift ≠ readout.fallingCorrectedShift

def offsetUnchangedByInversion (readout : ReducedInversionReadout) : Prop :=
  readout.offsetBeforeInversion = readout.offsetAfterInversion

noncomputable def reversalWithDriftingOffset : ReducedInversionReadout where
  risingRecordIndex := 0
  fallingRecordIndex := 1
  risingCorrectedShift := -(197 / 10 : Real)
  fallingCorrectedShift := -(155 / 10 : Real)
  offsetBeforeInversion := -(176 / 10 : Real)
  offsetAfterInversion := -(175 / 10 : Real)

theorem reversal_observation_does_not_supply_inversion_stability :
    reversalRecordsObtained reversalWithDriftingOffset /\
      Not (offsetUnchangedByInversion reversalWithDriftingOffset) := by
  norm_num [reversalRecordsObtained, offsetUnchangedByInversion,
    reversalWithDriftingOffset]

/--
Raw reversal records do not by themselves represent the sensitivity-calibrated
and temperature-corrected Table-I shift.
-/
structure ReducedObservedShiftExtractionReadout where
  risingRecordIndex : Nat
  fallingRecordIndex : Nat
  risingObservedShift : Real
  fallingObservedShift : Real
  sensitivityScale : Real
  calibrationPeriodCount : Nat
  temperatureResolution : Real
  risingTemperatureCorrection : Real
  fallingTemperatureCorrection : Real
  risingCorrectedShift : Real
  fallingCorrectedShift : Real
  inferredTwoWayShift : Real
  reportedUncertainty : Real

def reversalDataAvailable
    (readout : ReducedObservedShiftExtractionReadout) : Prop :=
  readout.risingRecordIndex ≠ readout.fallingRecordIndex /\
    readout.risingObservedShift ≠ readout.fallingObservedShift

def sensitivityCalibrationAvailable
    (readout : ReducedObservedShiftExtractionReadout) : Prop :=
  0 < readout.sensitivityScale /\ 0 < readout.calibrationPeriodCount

def temperatureControlsAvailable
    (readout : ReducedObservedShiftExtractionReadout) : Prop :=
  0 < readout.temperatureResolution /\
    readout.temperatureResolution ≤ (3 : Real) / 100 /\
      readout.risingCorrectedShift =
          readout.risingObservedShift + readout.risingTemperatureCorrection /\
        readout.fallingCorrectedShift =
          readout.fallingObservedShift + readout.fallingTemperatureCorrection

def calibratedObservedShiftAvailable
    (readout : ReducedObservedShiftExtractionReadout) : Prop :=
  sensitivityCalibrationAvailable readout /\
    temperatureControlsAvailable readout /\
      readout.inferredTwoWayShift =
          readout.risingCorrectedShift - readout.fallingCorrectedShift /\
        0 < readout.reportedUncertainty

noncomputable def rawReversalWithoutCalibrationOrControls :
    ReducedObservedShiftExtractionReadout where
  risingRecordIndex := 0
  fallingRecordIndex := 1
  risingObservedShift := -(115 / 10 : Real)
  fallingObservedShift := -(120 / 10 : Real)
  sensitivityScale := 0
  calibrationPeriodCount := 0
  temperatureResolution := 1
  risingTemperatureCorrection := -(92 / 10 : Real)
  fallingTemperatureCorrection := -(86 / 10 : Real)
  risingCorrectedShift := -(115 / 10 : Real)
  fallingCorrectedShift := -(120 / 10 : Real)
  inferredTwoWayShift := 0
  reportedUncertainty := 0

theorem
    reversal_records_without_calibration_and_controls_do_not_supply_observed_shift :
    reversalDataAvailable rawReversalWithoutCalibrationOrControls /\
      Not (sensitivityCalibrationAvailable
        rawReversalWithoutCalibrationOrControls) /\
        Not (temperatureControlsAvailable
          rawReversalWithoutCalibrationOrControls) /\
          Not (calibratedObservedShiftAvailable
            rawReversalWithoutCalibrationOrControls) := by
  norm_num [reversalDataAvailable, sensitivityCalibrationAvailable,
    temperatureControlsAvailable, calibratedObservedShiftAvailable,
    rawReversalWithoutCalibrationOrControls]

/--
Agreement between the short-baseline offset check and the main orientation
average remains weaker than the separate claim that inversion leaves the
inherent source-absorber offset unchanged.
-/
structure ReducedOffsetDiagnosticReadout where
  risingCorrectedShift : Real
  fallingCorrectedShift : Real
  orientationAverage : Real
  closeBaselineEstimate : Real
  diagnosticUncertainty : Real
  sampledAbsorberAreaNumerator : Nat
  absorberAreaDenominator : Nat
  offsetBeforeInversion : Real
  offsetAfterInversion : Real

def closeBaselineDiagnosticAgrees
    (readout : ReducedOffsetDiagnosticReadout) : Prop :=
  readout.orientationAverage =
      (readout.risingCorrectedShift + readout.fallingCorrectedShift) / 2 /\
    |readout.closeBaselineEstimate - readout.orientationAverage| ≤
        readout.diagnosticUncertainty /\
      0 < readout.diagnosticUncertainty /\
        0 < readout.absorberAreaDenominator /\
          2 * readout.sampledAbsorberAreaNumerator =
            readout.absorberAreaDenominator

def offsetStableAfterDiagnostic
    (readout : ReducedOffsetDiagnosticReadout) : Prop :=
  readout.offsetBeforeInversion = readout.offsetAfterInversion

noncomputable def qualifiedDiagnosticWithDriftingOffset :
    ReducedOffsetDiagnosticReadout where
  risingCorrectedShift := -(197 / 10 : Real)
  fallingCorrectedShift := -(155 / 10 : Real)
  orientationAverage := -(176 / 10 : Real)
  closeBaselineEstimate := -(175 / 10 : Real)
  diagnosticUncertainty := (2 : Real) / 10
  sampledAbsorberAreaNumerator := 1
  absorberAreaDenominator := 2
  offsetBeforeInversion := -(176 / 10 : Real)
  offsetAfterInversion := -(175 / 10 : Real)

theorem close_baseline_offset_agreement_does_not_supply_inversion_stability :
    closeBaselineDiagnosticAgrees qualifiedDiagnosticWithDriftingOffset /\
      Not (offsetStableAfterDiagnostic qualifiedDiagnosticWithDriftingOffset) := by
  norm_num [closeBaselineDiagnosticAgrees, offsetStableAfterDiagnostic,
    qualifiedDiagnosticWithDriftingOffset]

/--
Reported agreement within an uncertainty band is logically weaker than exact
equality of the measured and predicted shifts.
-/
structure ReducedShiftAgreementReadout where
  measuredShift : Real
  predictedShift : Real
  reportedUncertainty : Real

def agreesWithinReportedUncertainty
    (readout : ReducedShiftAgreementReadout) : Prop :=
  |readout.measuredShift - readout.predictedShift| ≤
      readout.reportedUncertainty /\
    0 < readout.reportedUncertainty

noncomputable def reportedShiftAgreement : ReducedShiftAgreementReadout where
  measuredShift := -(513 / 100 : Real)
  predictedShift := -(492 / 100 : Real)
  reportedUncertainty := (51 : Real) / 100

theorem finite_uncertainty_agreement_does_not_supply_exact_shift_equality :
    agreesWithinReportedUncertainty reportedShiftAgreement /\
      reportedShiftAgreement.measuredShift ≠
        reportedShiftAgreement.predictedShift := by
  norm_num [agreesWithinReportedUncertainty, reportedShiftAgreement]

structure ReducedEvidenceTransferReadout where
  selectedEvidenceIndex : Nat
  selectedModelIndex : Nat
  selectedTheoryIndex : Nat
  selectedRegimeIndex : Nat
  accessibilityResidualValue : Real
  acquisitionResidualValue : Real
  modelSupportResidualValue : Real
  modelTheoryResidualValue : Real
  theorySupportResidualValue : Real

def terrestrialEvidenceWithoutTheoryTransfer :
    ReducedEvidenceTransferReadout where
  selectedEvidenceIndex := 0
  selectedModelIndex := 0
  selectedTheoryIndex := 0
  selectedRegimeIndex := 0
  accessibilityResidualValue := 0
  acquisitionResidualValue := 0
  modelSupportResidualValue := 0
  modelTheoryResidualValue := 0
  theorySupportResidualValue := 1

/--
Accessible obtained evidence may support the terrestrial redshift model while
support for the containing gravity theory is still absent. This is the
paper-local finite witness for the explicit transfer requirement.
-/
def modelSupportWithoutTheoryTransfer :
    EvidenceSupportContext Nat Nat Nat Nat where
  modelEvidence :=
    { accessible := fun evidence regime =>
        evidence = terrestrialEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          regime = terrestrialEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
            terrestrialEvidenceWithoutTheoryTransfer.accessibilityResidualValue = 0
      obtains := fun evidence regime =>
        evidence = terrestrialEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          regime = terrestrialEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
            terrestrialEvidenceWithoutTheoryTransfer.acquisitionResidualValue = 0
      supportsModel := fun evidence model regime =>
        evidence = terrestrialEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          model = terrestrialEvidenceWithoutTheoryTransfer.selectedModelIndex /\
            regime = terrestrialEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
              terrestrialEvidenceWithoutTheoryTransfer.modelSupportResidualValue = 0 }
  modelOf := fun model theory =>
    model = terrestrialEvidenceWithoutTheoryTransfer.selectedModelIndex /\
      theory = terrestrialEvidenceWithoutTheoryTransfer.selectedTheoryIndex /\
        terrestrialEvidenceWithoutTheoryTransfer.modelTheoryResidualValue = 0
  supportsTheory := fun evidence theory regime =>
    evidence = terrestrialEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
      theory = terrestrialEvidenceWithoutTheoryTransfer.selectedTheoryIndex /\
        regime = terrestrialEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
          terrestrialEvidenceWithoutTheoryTransfer.theorySupportResidualValue = 0

theorem redshift_model_support_does_not_supply_gravity_theory_support_without_transfer :
    modelSupportWithoutTheoryTransfer.SupportsModel
        0 0 0 /\
      Not (modelSupportWithoutTheoryTransfer.SupportsTheory
        0 0 0) /\
        Not (modelSupportWithoutTheoryTransfer.ModelEvidenceTransfersToTheory
          0 0 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [EvidenceSupportContext.SupportsModel,
      ModelEvidenceContext.SupportsModel, modelSupportWithoutTheoryTransfer,
      terrestrialEvidenceWithoutTheoryTransfer]
  · intro support
    norm_num [EvidenceSupportContext.SupportsTheory,
      modelSupportWithoutTheoryTransfer,
      terrestrialEvidenceWithoutTheoryTransfer] at support
  · intro transfer
    have theorySupport :=
      transfer.2 0 (by
        norm_num [EvidenceSupportContext.SupportsModel,
          ModelEvidenceContext.SupportsModel,
          modelSupportWithoutTheoryTransfer,
          terrestrialEvidenceWithoutTheoryTransfer])
    norm_num [EvidenceSupportContext.SupportsTheory,
      modelSupportWithoutTheoryTransfer,
      terrestrialEvidenceWithoutTheoryTransfer] at theorySupport

namespace CountingDiagnostics

set_option backward.isDefEq.respectTransparency false

open ExperimentalInference MeasureTheory Set
open scoped BigOperators

noncomputable section

def unequalExposureCounts : GatedCounts := ⟨100, 200, 1, 2⟩

theorem unequal_live_exposures_make_raw_count_differences_misleading :
    unequalExposureCounts.ValidAt ∧ unequalExposureCounts.contrast = 0 ∧
      (unequalExposureCounts.towardCount : Real) - unequalExposureCounts.awayCount ≠ unequalExposureCounts.contrast := by
  norm_num [GatedCounts.ValidAt, GatedCounts.contrast, unequalExposureCounts]

def offsetCalibration : OppositeDopplerCalibration where
  appliedSpeed := 1
  lightSpeed := 10
  positive := ⟨60, 0, 1, 1⟩
  negative := ⟨40, 0, 1, 1⟩

theorem actual_opposite_counts_determine_sensitivity_but_not_an_unknown_zero_offset :
    offsetCalibration.PhysicalDopplerAt ∧ offsetCalibration.ValidAt ∧
      offsetCalibration.AffineResponseAt 100 (1 / 5) 30 0 0 ∧
      offsetCalibration.gain = 100 ∧ offsetCalibration.centralShiftEstimate = 1 / 2 ∧
      offsetCalibration.centralShiftEstimate ≠ 1 / 5 := by
  norm_num [OppositeDopplerCalibration.PhysicalDopplerAt, OppositeDopplerCalibration.ValidAt,
    OppositeDopplerCalibration.AffineResponseAt, OppositeDopplerCalibration.gain,
    OppositeDopplerCalibration.centralShiftEstimate, OppositeDopplerCalibration.centralContrast,
    OppositeDopplerCalibration.shift, GatedCounts.ValidAt, GatedCounts.contrast, offsetCalibration]

def degenerateCalibration : OppositeDopplerCalibration := { offsetCalibration with negative := offsetCalibration.positive }

theorem opposite_applied_velocities_do_not_guarantee_nonzero_measured_sensitivity :
    degenerateCalibration.PhysicalDopplerAt ∧ degenerateCalibration.positive.ValidAt ∧
      degenerateCalibration.negative.ValidAt ∧ degenerateCalibration.gain = 0 ∧ ¬degenerateCalibration.ValidAt := by
  norm_num [OppositeDopplerCalibration.PhysicalDopplerAt, OppositeDopplerCalibration.ValidAt,
    OppositeDopplerCalibration.gain, OppositeDopplerCalibration.shift,
    GatedCounts.ValidAt, GatedCounts.contrast, degenerateCalibration, offsetCalibration]

def cubicCalibration : OppositeDopplerCalibration where
  appliedSpeed := 1
  lightSpeed := 10
  positive := ⟨327, 0, 1000, 1000⟩
  negative := ⟨101, 0, 1000, 1000⟩

def cubicContrast (detuning : Real) : Real := detuning + detuning ^ 3

theorem two_point_calibration_does_not_eliminate_a_nonlinear_response_remainder :
    (cubicCalibration.PhysicalDopplerAt ∧ cubicCalibration.ValidAt ∧
      cubicCalibration.positive.contrast = cubicContrast (1 / 5 + cubicCalibration.shift) ∧
      cubicCalibration.negative.contrast = cubicContrast (1 / 5 - cubicCalibration.shift) ∧
      HasDerivAt cubicContrast 1 0) ∧
    cubicCalibration.centralShiftEstimate ≠ 1 / 5 := by
  have derivative : HasDerivAt cubicContrast 1 0 := by
    simpa [cubicContrast] using (hasDerivAt_id (0 : Real)).add ((hasDerivAt_id (0 : Real)).pow 3)
  refine ⟨⟨?_, ?_, ?_, ?_, derivative⟩, ?_⟩ <;>
    norm_num [OppositeDopplerCalibration.PhysicalDopplerAt, OppositeDopplerCalibration.ValidAt,
      OppositeDopplerCalibration.gain, OppositeDopplerCalibration.centralShiftEstimate,
      OppositeDopplerCalibration.centralContrast, OppositeDopplerCalibration.shift,
      GatedCounts.ValidAt, GatedCounts.contrast, cubicCalibration, cubicContrast]

def recoilFreeThermalTransition : RecoilFreeTransition where
  phononModes := 1
  phononsBefore := fun _ => 2
  phononsAfter := fun _ => 2
  barePhotonEnergy := 10
  emitterMass := 100
  lightSpeed := 10
  meanKineticEnergy := 2

theorem unchanged_phonon_occupations_do_not_remove_the_thermal_frequency_shift :
    recoilFreeThermalTransition.RecoilFreeAt ∧ recoilFreeThermalTransition.PhysicalAt ∧
      (recoilFreeThermalTransition.emittedEnergy - recoilFreeThermalTransition.barePhotonEnergy) /
        recoilFreeThermalTransition.barePhotonEnergy = -1 / 5000 ∧
      recoilFreeThermalTransition.emittedEnergy ≠ recoilFreeThermalTransition.barePhotonEnergy := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num [RecoilFreeTransition.PhysicalAt,
    RecoilFreeTransition.emittedEnergy, RecoilFreeTransition.firstOrderLatticeEnergyChange,
    RecoilFreeTransition.massChange, recoilFreeThermalTransition]

def quadraticLattice : LatticeThermalLaw where
  mass := 1
  lightSpeed := 100
  kineticEnergy := fun temperature => temperature ^ 2
  internalEnergy := fun temperature => 2 * temperature ^ 2
  latticeHeatCapacity := fun temperature => 4 * temperature

theorem the_quadratic_lattice_has_actual_harmonic_sharing_and_heat_capacity :
    quadraticLattice.PhysicalAt ∧ quadraticLattice.HarmonicEnergySharingAt ∧
      ∀ temperature, HasDerivAt quadraticLattice.internalEnergy (quadraticLattice.latticeHeatCapacity temperature) temperature := by
  refine ⟨⟨by norm_num [quadraticLattice], by norm_num [quadraticLattice], fun _ _ => sq_nonneg _⟩,
    fun _ => by dsimp [quadraticLattice]; ring, ?_⟩
  intro temperature
  convert ((hasDerivAt_id temperature).pow 2).const_mul 2 using 1
  dsimp [quadraticLattice]
  ring

def equalMeanThermalHistory : ThermalHistory where
  sampleCount := 2
  weight := fun _ => 1 / 2
  sourceLaw := quadraticLattice
  absorberLaw := quadraticLattice
  referenceTemperature := 2
  sourceTemperature := ![1, 3]
  absorberTemperature := ![2, 2]
  measuredMeanDifference := 0
  coefficient := -1 / 2500
  thermometerError := 0
  linearizationError := 1 / 10000

theorem equal_mean_temperatures_do_not_remove_a_nonlinear_thermal_shift :
    (equalMeanThermalHistory.PhysicalAt ∧ equalMeanThermalHistory.actualMeanDifference = 0 ∧
      equalMeanThermalHistory.measuredMeanDifference = 0 ∧
      equalMeanThermalHistory.actualShift = -1 / 10000) ∧
    equalMeanThermalHistory.residual ≠ 0 := by
  have physical : equalMeanThermalHistory.PhysicalAt := by
    refine ⟨fun _ => by change (0 : Real) ≤ 1 / 2; norm_num, ?_,
      the_quadratic_lattice_has_actual_harmonic_sharing_and_heat_capacity.1,
      the_quadratic_lattice_has_actual_harmonic_sharing_and_heat_capacity.1,
      by norm_num [equalMeanThermalHistory], ?_⟩
    · change (∑ _ : Fin 2, (1 : Real) / 2) = 1
      norm_num
    · intro sample
      dsimp only [equalMeanThermalHistory]
      fin_cases sample <;> norm_num
  refine ⟨⟨physical, ?_, rfl, ?_⟩, ?_⟩ <;>
    dsimp [ThermalHistory.actualMeanDifference, ThermalHistory.actualShift, ThermalHistory.instantaneousShift,
      ThermalHistory.residual, ThermalHistory.estimatedShift, equalMeanThermalHistory, quadraticLattice,
      LatticeThermalLaw.fractionalShift] <;> norm_num [Fin.sum_univ_two]

def partialAreaReweighting : AbsorberAreaSample where
  patchCount := 3
  patchArea := ![2, 1, 1]
  sampled := ![true, false, false]
  patchOffset := ![0, -4, 4]
  closeWeight := ![1, 0, 0]
  upwardWeight := ![1 / 2, 3 / 8, 1 / 8]
  downwardWeight := ![1 / 2, 1 / 8, 3 / 8]

theorem a_half_area_offset_check_can_agree_exactly_while_the_full_weighted_offset_changes :
    (partialAreaReweighting.PartialAreaAt ∧
      2 * partialAreaReweighting.sampledArea = partialAreaReweighting.totalArea ∧
      partialAreaReweighting.closeOffset =
        (partialAreaReweighting.upwardOffset + partialAreaReweighting.downwardOffset) / 2) ∧
    partialAreaReweighting.upwardOffset ≠ partialAreaReweighting.downwardOffset := by
  have partialArea : partialAreaReweighting.PartialAreaAt := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro patch
      dsimp only [partialAreaReweighting]
      fin_cases patch <;> norm_num
    · dsimp [AbsorberAreaSample.sampledArea, partialAreaReweighting]
      norm_num [Fin.sum_univ_succ]
    · dsimp [AbsorberAreaSample.sampledArea, AbsorberAreaSample.totalArea, partialAreaReweighting]
      norm_num [Fin.sum_univ_succ]
    · intro patch
      dsimp only [partialAreaReweighting]
      fin_cases patch <;> norm_num
    · dsimp only [partialAreaReweighting]
      norm_num [Fin.sum_univ_succ]
    · dsimp only [partialAreaReweighting]
      norm_num [Fin.sum_univ_succ]
    · dsimp only [partialAreaReweighting]
      norm_num [Fin.sum_univ_succ]
    · intro patch
      dsimp only [partialAreaReweighting]
      fin_cases patch <;> norm_num
  refine ⟨⟨partialArea, ?_, ?_⟩, ?_⟩ <;>
    dsimp [AbsorberAreaSample.sampledArea, AbsorberAreaSample.totalArea,
      AbsorberAreaSample.closeOffset, AbsorberAreaSample.upwardOffset, AbsorberAreaSample.downwardOffset,
      partialAreaReweighting] <;> norm_num [Fin.sum_univ_succ]

def referenceThermalHistory : ThermalHistory where
  sampleCount := 1
  weight := fun _ => 1
  sourceLaw := quadraticLattice
  absorberLaw := quadraticLattice
  referenceTemperature := 2
  sourceTemperature := fun _ => 2
  absorberTemperature := fun _ => 2
  measuredMeanDifference := 0
  coefficient := -1 / 2500
  thermometerError := 0
  linearizationError := 0

theorem the_reference_temperature_history_is_controlled : referenceThermalHistory.ControlledAt := by
  refine ⟨⟨fun _ => by change (0 : Real) ≤ 1; norm_num,
    by change (∑ _ : Fin 1, (1 : Real)) = 1; norm_num,
    the_quadratic_lattice_has_actual_harmonic_sharing_and_heat_capacity.1,
    the_quadratic_lattice_has_actual_harmonic_sharing_and_heat_capacity.1,
    by norm_num [referenceThermalHistory], fun _ => by change (0 : Real) < 2 ∧ 0 < 2; norm_num⟩,
    by norm_num [referenceThermalHistory], by norm_num [referenceThermalHistory], ?_, ?_⟩
  · dsimp [ThermalHistory.actualMeanDifference, referenceThermalHistory]
    norm_num
  · intro sample
    dsimp [ThermalHistory.instantaneousShift, referenceThermalHistory]
    norm_num

/-- A nonnegative transparent detector response. The counting-law diagnostics
below do not claim that this insensitive mean curve calibrates an experiment. -/
def transparentResponse : ResonantResponse where
  sourceDensity := fun frequency => if frequency ∈ Icc (-1 : Real) 1 then 1 / 2 else 0
  absorberTransmission := fun _ => 1
  incidentFlux := 10
  backgroundRate := 0
  modulationDopplerAmplitude := 1 / 10
  lineWidth := 1

def unitCalibration : OppositeDopplerCalibration where
  appliedSpeed := 1
  lightSpeed := 10
  positive := ⟨1, 0, 1, 1⟩
  negative := ⟨0, 1, 1, 1⟩

def toyPeriod (positive negative : Nat) (intrinsic detuning : Real) : CountingPeriod where
  calibration := unitCalibration
  measurement := ⟨positive, negative, 1, 1⟩
  response := transparentResponse
  calibrationDetuning := 0
  physicalDetuning := detuning
  intrinsicOffset := intrinsic
  thermal := referenceThermalHistory
  gainTransferBound := 10

def singlePeriod (period : CountingPeriod) : CountingSeries where
  periodCount := 1
  weight := fun _ => 1
  period := fun _ => period

theorem the_counting_diagnostic_period_has_nonzero_gain_and_valid_temperatures
    (positive negative : Nat) (intrinsic detuning : Real) :
    (toyPeriod positive negative intrinsic detuning).ValidAt := by
  refine ⟨?_, ?_, the_reference_temperature_history_is_controlled.1⟩
  · norm_num [CountingPeriod.ValidAt, toyPeriod, unitCalibration, OppositeDopplerCalibration.ValidAt,
      OppositeDopplerCalibration.gain, OppositeDopplerCalibration.shift, GatedCounts.contrast, GatedCounts.ValidAt]
  · norm_num [toyPeriod, GatedCounts.ValidAt]

theorem a_valid_single_period_has_a_normalized_series
    (period : CountingPeriod) (valid : period.ValidAt) : (singlePeriod period).ValidAt :=
  ⟨⟨fun _ => by change (0 : Real) ≤ 1; norm_num,
    by change (∑ _ : Fin 1, (1 : Real)) = 1; norm_num⟩, fun _ => valid⟩

def stableGravityExperiment : ReversalExperiment where
  upward := singlePeriod (toyPeriod 0 10 0 (-1))
  downward := singlePeriod (toyPeriod 10 0 0 1)
  oneWayGravityShift := -1

def driftingZeroGravityExperiment : ReversalExperiment where
  upward := singlePeriod (toyPeriod 0 10 (-1) (-1))
  downward := singlePeriod (toyPeriod 10 0 1 1)
  oneWayGravityShift := 0

theorem the_stable_and_drifting_experiments_have_the_actual_reversal_detunings :
    stableGravityExperiment.PhysicalAt ∧ driftingZeroGravityExperiment.PhysicalAt := by
  constructor <;> constructor <;>
    refine ⟨a_valid_single_period_has_a_normalized_series _
      (the_counting_diagnostic_period_has_nonzero_gain_and_valid_temperatures _ _ _ _), ?_⟩
  all_goals
    intro index
    dsimp [CountingPeriod.PhysicalDetuningAt, stableGravityExperiment, driftingZeroGravityExperiment,
      singlePeriod, toyPeriod, ThermalHistory.actualShift, ThermalHistory.instantaneousShift, referenceThermalHistory]
    norm_num

def reversalRecordAccess := ReversalExperiment.recordAccess

theorem the_same_calibrated_counting_records_do_not_determine_gravity_without_offset_control :
    stableGravityExperiment.PhysicalAt ∧ driftingZeroGravityExperiment.PhysicalAt ∧
      stableGravityExperiment.InversionStableAt ∧
      (reversalRecordAccess.recordAt false stableGravityExperiment =
        reversalRecordAccess.recordAt false driftingZeroGravityExperiment) ∧
      ¬∃ value, reversalRecordAccess.RecordDeterminesValueAt false
        (reversalRecordAccess.recordAt false stableGravityExperiment) value := by
  have physical := the_stable_and_drifting_experiments_have_the_actual_reversal_detunings
  have sameRecords : reversalRecordAccess.recordAt false stableGravityExperiment =
      reversalRecordAccess.recordAt false driftingZeroGravityExperiment := rfl
  refine ⟨physical.1, physical.2, ?_, sameRecords, ?_⟩
  · rfl
  exact reversalRecordAccess.ambiguous_record_does_not_determine_a_value false
    stableGravityExperiment driftingZeroGravityExperiment physical.1 physical.2 sameRecords (by
      norm_num [reversalRecordAccess, ReversalExperiment.recordAccess, stableGravityExperiment, driftingZeroGravityExperiment])

/-- A finite-support law on count outcomes, not an assumed confidence band. -/
def countingNoiseLaw : Measure Nat :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 8) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 8) • Measure.dirac 2

theorem the_counting_noise_law_is_a_probability_measure : IsProbabilityMeasure countingNoiseLaw := by
  constructor
  simp only [countingNoiseLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem every_real_count_statistic_is_integrable_for_the_finite_noise_law (statistic : Nat -> Real) :
    Integrable statistic countingNoiseLaw := by
  unfold countingNoiseLaw
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem the_counting_noise_expectation_is_the_actual_weighted_sum (statistic : Nat -> Real) :
    (∫ outcome, statistic outcome ∂countingNoiseLaw) =
      (3 / 4) * statistic 0 + (1 / 8) * statistic 1 + (1 / 8) * statistic 2 := by
  unfold countingNoiseLaw
  have atZero : Integrable statistic (ENNReal.ofReal (3 / 4) • Measure.dirac 0) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have atOne : Integrable statistic (ENNReal.ofReal (1 / 8) • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have atTwo : Integrable statistic (ENNReal.ofReal (1 / 8) • Measure.dirac 2) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (atZero.add_measure atOne) atTwo, integral_add_measure atZero atOne]
  simp only [integral_smul_measure, integral_dirac]
  norm_num

def countingNoiseExperiment (outcome : Nat) : ReversalExperiment where
  upward := singlePeriod (toyPeriod (if outcome = 1 then 20 else 0) (if outcome = 2 then 20 else 0) 0 0)
  downward := singlePeriod (toyPeriod 0 0 0 0)
  oneWayGravityShift := 0

def countingNoiseModel : ReversalSamplingModel where
  law := countingNoiseLaw
  experiment := countingNoiseExperiment
  observedOutcome := 1

theorem the_noisy_raw_counts_have_a_valid_sampling_domain : countingNoiseModel.MomentsAt := by
  refine ⟨the_counting_noise_law_is_a_probability_measure,
    every_real_count_statistic_is_integrable_for_the_finite_noise_law _,
    every_real_count_statistic_is_integrable_for_the_finite_noise_law _,
    every_real_count_statistic_is_integrable_for_the_finite_noise_law _,
    every_real_count_statistic_is_integrable_for_the_finite_noise_law _,
    every_real_count_statistic_is_integrable_for_the_finite_noise_law _, ?_⟩
  apply Filter.Eventually.of_forall
  intro outcome
  constructor <;> exact a_valid_single_period_has_a_normalized_series _
    (the_counting_diagnostic_period_has_nonzero_gain_and_valid_temperatures _ _ _ _)

theorem the_repeated_count_estimates_are_unbiased_but_have_nonzero_variance :
    countingNoiseModel.mean = 0 ∧ countingNoiseModel.variance = 1 ∧ countingNoiseModel.observedValue = 2 := by
  have meanValue : countingNoiseModel.mean = 0 := by
    rw [ReversalSamplingModel.mean, show countingNoiseModel.law = countingNoiseLaw from rfl,
      the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.estimator, ReversalExperiment.difference, countingNoiseModel,
      countingNoiseExperiment, CountingSeries.correctedMean, CountingPeriod.correctedShift, CountingPeriod.rawShift,
      singlePeriod, toyPeriod, ThermalHistory.estimatedShift, referenceThermalHistory,
      OppositeDopplerCalibration.gain, OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  refine ⟨meanValue, ?_, ?_⟩
  · rw [ReversalSamplingModel.variance, meanValue, show countingNoiseModel.law = countingNoiseLaw from rfl,
      the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.estimator, ReversalExperiment.difference, countingNoiseModel,
      countingNoiseExperiment, CountingSeries.correctedMean, CountingPeriod.correctedShift, CountingPeriod.rawShift,
      singlePeriod, toyPeriod, ThermalHistory.estimatedShift, referenceThermalHistory,
      OppositeDopplerCalibration.gain, OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  · dsimp [ReversalSamplingModel.observedValue, ReversalSamplingModel.estimator, ReversalExperiment.difference,
      countingNoiseModel, countingNoiseExperiment, CountingSeries.correctedMean,
      CountingPeriod.correctedShift, CountingPeriod.rawShift, singlePeriod, toyPeriod,
      ThermalHistory.estimatedShift, referenceThermalHistory, OppositeDopplerCalibration.gain,
      OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num

theorem a_nonzero_probability_count_outcome_can_lie_outside_one_rms :
    (countingNoiseModel.MomentsAt ∧ countingNoiseModel.mean = 0 ∧ countingNoiseModel.rms = 1 ∧
      countingNoiseModel.law {countingNoiseModel.observedOutcome} = ENNReal.ofReal (1 / 8)) ∧
    ¬|countingNoiseModel.observedValue - countingNoiseModel.mean| ≤ countingNoiseModel.rms := by
  have values := the_repeated_count_estimates_are_unbiased_but_have_nonzero_variance
  have rmsValue : countingNoiseModel.rms = 1 := by rw [ReversalSamplingModel.rms, values.2.1]; norm_num
  refine ⟨⟨the_noisy_raw_counts_have_a_valid_sampling_domain, values.1, rmsValue, ?_⟩, ?_⟩
  · norm_num [countingNoiseModel, countingNoiseLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]
  · rw [values.2.2, values.1, rmsValue]
    norm_num

def sharedNoiseExperiment (outcome : Nat) : ReversalExperiment :=
  { countingNoiseExperiment outcome with downward := (countingNoiseExperiment outcome).upward }

def sharedNoiseModel : ReversalSamplingModel where
  law := countingNoiseLaw
  experiment := sharedNoiseExperiment
  observedOutcome := 1

theorem shared_orientation_noise_has_nonzero_covariance_but_zero_reversal_variance :
    sharedNoiseModel.upwardVariance = 1 ∧ sharedNoiseModel.downwardVariance = 1 ∧
      sharedNoiseModel.covariance = 1 ∧ sharedNoiseModel.variance = 0 := by
  have upMean : sharedNoiseModel.upwardMean = 0 := by
    rw [ReversalSamplingModel.upwardMean, show sharedNoiseModel.law = countingNoiseLaw from rfl,
      the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.upwardValue, sharedNoiseModel, sharedNoiseExperiment, countingNoiseExperiment,
      CountingSeries.correctedMean, CountingPeriod.correctedShift, CountingPeriod.rawShift, singlePeriod, toyPeriod,
      ThermalHistory.estimatedShift, referenceThermalHistory, OppositeDopplerCalibration.gain,
      OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  have downMean : sharedNoiseModel.downwardMean = 0 := upMean
  have zeroEstimator (outcome : Nat) : sharedNoiseModel.estimator outcome = 0 := sub_self _
  have zeroMean : sharedNoiseModel.mean = 0 := by simp [ReversalSamplingModel.mean, zeroEstimator]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ReversalSamplingModel.upwardVariance]
    simp only [ReversalSamplingModel.centeredUpward, upMean, sub_zero]
    rw [show sharedNoiseModel.law = countingNoiseLaw from rfl, the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.upwardValue, sharedNoiseModel, sharedNoiseExperiment, countingNoiseExperiment,
      CountingSeries.correctedMean, CountingPeriod.correctedShift, CountingPeriod.rawShift, singlePeriod, toyPeriod,
      ThermalHistory.estimatedShift, referenceThermalHistory, OppositeDopplerCalibration.gain,
      OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  · rw [ReversalSamplingModel.downwardVariance]
    simp only [ReversalSamplingModel.centeredDownward, downMean, sub_zero]
    rw [show sharedNoiseModel.law = countingNoiseLaw from rfl, the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.downwardValue, sharedNoiseModel, sharedNoiseExperiment, countingNoiseExperiment,
      CountingSeries.correctedMean, CountingPeriod.correctedShift, CountingPeriod.rawShift, singlePeriod, toyPeriod,
      ThermalHistory.estimatedShift, referenceThermalHistory, OppositeDopplerCalibration.gain,
      OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  · rw [ReversalSamplingModel.covariance]
    simp only [ReversalSamplingModel.centeredUpward, ReversalSamplingModel.centeredDownward, upMean, downMean, sub_zero]
    rw [show sharedNoiseModel.law = countingNoiseLaw from rfl, the_counting_noise_expectation_is_the_actual_weighted_sum]
    dsimp [ReversalSamplingModel.upwardValue, ReversalSamplingModel.downwardValue, sharedNoiseModel,
      sharedNoiseExperiment, countingNoiseExperiment, CountingSeries.correctedMean,
      CountingPeriod.correctedShift, CountingPeriod.rawShift, singlePeriod, toyPeriod,
      ThermalHistory.estimatedShift, referenceThermalHistory, OppositeDopplerCalibration.gain,
      OppositeDopplerCalibration.shift, unitCalibration, GatedCounts.contrast]
    norm_num
  · simp [ReversalSamplingModel.variance, zeroEstimator, zeroMean]

theorem correlated_orientation_noise_does_not_allow_variances_to_be_added :
    (sharedNoiseModel.upwardVariance = 1 ∧ sharedNoiseModel.downwardVariance = 1 ∧
      sharedNoiseModel.covariance = 1) ∧
    ¬sharedNoiseModel.variance = sharedNoiseModel.upwardVariance + sharedNoiseModel.downwardVariance := by
  obtain ⟨upward, downward, covariance, reversal⟩ :=
    shared_orientation_noise_has_nonzero_covariance_but_zero_reversal_variance
  refine ⟨⟨upward, downward, covariance⟩, ?_⟩
  rw [reversal, upward, downward]
  norm_num

def noisyGainCalibration (larger : Bool) : OppositeDopplerCalibration where
  appliedSpeed := 1
  lightSpeed := 10
  positive := ⟨if larger then 5 else 3, 0, 10, 10⟩
  negative := ⟨0, if larger then 5 else 3, 10, 10⟩

def noiseDividedEstimate (larger : Bool) : Real := (4 : Real) / (noisyGainCalibration larger).gain

theorem unbiased_sensitivity_does_not_make_the_inverse_calibrated_estimator_unbiased :
    ((noisyGainCalibration false).ValidAt ∧ (noisyGainCalibration true).ValidAt ∧
      ((noisyGainCalibration false).gain + (noisyGainCalibration true).gain) / 2 = 4 ∧
      (noiseDividedEstimate false + noiseDividedEstimate true) / 2 = 16 / 15) ∧
    (noiseDividedEstimate false + noiseDividedEstimate true) / 2 ≠ 1 := by
  norm_num [noisyGainCalibration, noiseDividedEstimate, OppositeDopplerCalibration.ValidAt,
    OppositeDopplerCalibration.gain, OppositeDopplerCalibration.shift, GatedCounts.contrast, GatedCounts.ValidAt]

end


end CountingDiagnostics

end Countermodels

end PoundRebkaFramework

end PhysicsLogic.Papers.PoundRebka1960
