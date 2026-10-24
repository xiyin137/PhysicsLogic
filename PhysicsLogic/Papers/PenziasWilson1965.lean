import PhysicsLogic.Framework.CalibratedResidualBackgroundDetection
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.MathematicsAndNature
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.OperationalValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Penzias-Wilson 1965

This module parses A. A. Penzias and R. W. Wilson's *A Measurement of Excess
Antenna Temperature at 4080 Mc/s*. It separates the horn-radiometer setup,
reference calibration, atmospheric and antenna accounting, residual
detection, directional and temporal characterization, proof-stage spectral
exclusion, and tentative companion-letter explanation.

The numerical radiometer, secant-law, loss, back-lobe, and spectral-index
calculations remain explicit proposition-valued inputs. Lean checks their
logical composition and the paper's realization of calibrated residual-
background detection.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PenziasWilson1965

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.OperationalValue
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uInstrument uObservation uReference uRawSignal uBackground
  uContaminants uCheckSuite uUncertainty uTemperature uFrequency uInterval
  uSpectralIndex uRegime

inductive PenziasWilsonTheory where
  | calibratedRadioObservation
  | companionCosmologicalBackground
deriving DecidableEq

inductive PenziasWilsonWorld where
  | selectedZenithSky

/-!
Journal p. 420 reports a residual with a finite error interval. This additive
record model retains that interval without asserting a sampling distribution,
coverage probability, or membership of the actual sky in the interval.
-/
namespace ResidualRecord

structure Estimate where
  residualKelvin : Real
  errorKelvin : Real

def recordAccess (uncertaintyKelvin : Real) :
    PhysicsLogic.Philosophy.Measurement.RecordAccessContext Estimate Unit Real Real where
  admissible := fun estimate => abs estimate.errorKelvin <= uncertaintyKelvin
  recordAt := fun _ estimate => estimate.residualKelvin + estimate.errorKelvin
  valueAt := Estimate.residualKelvin

theorem record_retains_uncertainty_interval
    (center uncertaintyKelvin : Real) (nonnegative : 0 <= uncertaintyKelvin) :
    (recordAccess uncertaintyKelvin).RecordConstrainsValueAt () center
      (fun residual => abs (residual - center) <= uncertaintyKelvin) := by
  refine ⟨⟨⟨center, 0⟩, ?_, ?_⟩, ?_⟩
  · simpa [recordAccess] using nonnegative
  · simp [recordAccess]
  · intro estimate compatible
    have bounded : abs estimate.errorKelvin <= uncertaintyKelvin := compatible.1
    have reading : estimate.residualKelvin + estimate.errorKelvin = center := compatible.2
    change abs (estimate.residualKelvin - center) <= uncertaintyKelvin
    have difference : estimate.residualKelvin - center = -estimate.errorKelvin := by
      linarith
    simpa [difference] using bounded

/-- Exact read-back of the bounded-error record model; no probability or
claim that the actual sky satisfies the error budget is supplied here. -/
theorem record_constraint_iff_interval
    (center uncertaintyKelvin : Real) (property : Real -> Prop) :
    (recordAccess uncertaintyKelvin).RecordConstrainsValueAt () center property ↔
      0 <= uncertaintyKelvin ∧
        ∀ residual, abs (residual - center) <= uncertaintyKelvin -> property residual := by
  constructor
  · rintro ⟨⟨estimate, admissible, _reading⟩, constrained⟩
    refine ⟨le_trans (abs_nonneg estimate.errorKelvin) admissible, ?_⟩
    intro residual bounded
    apply constrained ⟨residual, center - residual⟩
    constructor
    · change abs (center - residual) <= uncertaintyKelvin
      simpa only [abs_sub_comm] using bounded
    · change residual + (center - residual) = center
      ring
  · rintro ⟨nonnegative, constrained⟩
    exact (recordAccess uncertaintyKelvin).record_constraint_mono () center
      (fun residual => abs (residual - center) <= uncertaintyKelvin) property
      (record_retains_uncertainty_interval center uncertaintyKelvin nonnegative) constrained

theorem a_resolved_record_constrains_positive_residual
    (center uncertaintyKelvin : Real) (nonnegative : 0 <= uncertaintyKelvin)
    (resolved : uncertaintyKelvin < center) :
    (recordAccess uncertaintyKelvin).RecordConstrainsValueAt () center
      (fun residual => 0 < residual) := by
  apply (recordAccess uncertaintyKelvin).record_constraint_mono () center
    (fun residual => abs (residual - center) <= uncertaintyKelvin) _
    (record_retains_uncertainty_interval center uncertaintyKelvin nonnegative)
  intro residual bounded
  have lower := (abs_le.mp bounded).1
  linarith

/-- Diagnostic alternatives inside the source's reported interval, not extra observations. -/
theorem the_reported_positive_interval_does_not_determine_exact_temperature :
    (recordAccess 1).RecordConstrainsValueAt () (7 / 2) (fun residual => 0 < residual) /\
      Not (exists temperature, (recordAccess 1).RecordDeterminesValueAt () (7 / 2) temperature) := by
  constructor
  · exact a_resolved_record_constrains_positive_residual (7 / 2) 1 (by norm_num) (by norm_num)
  · have ambiguity := (recordAccess 1).ambiguous_record_does_not_determine_a_value
      () ⟨3, 1 / 2⟩ ⟨4, -1 / 2⟩
      (by norm_num [recordAccess]) (by norm_num [recordAccess])
      (by norm_num [recordAccess]) (by norm_num [recordAccess])
    norm_num [recordAccess] at ambiguity ⊢
    exact ambiguity

end ResidualRecord

/-!
The p. 420 single-frequency residual does not specify its origin. These
additive components are diagnostic alternatives for that scalar record only,
not full cosmological models or claims that either satisfies the separate
spectral route. `otherKelvin` is an unassigned residual contribution, not the
already subtracted atmosphere, antenna loss, or a known radio-source type.
-/
namespace ResidualOrigin

structure Components where
  cosmologicalKelvin : Real
  otherKelvin : Real

def Components.totalKelvin (components : Components) : Real :=
  components.cosmologicalKelvin + components.otherKelvin

def originRecordAccess :
    PhysicsLogic.Philosophy.Measurement.RecordAccessContext Components Unit Real Real where
  admissible := fun components =>
    0 <= components.cosmologicalKelvin ∧ 0 <= components.otherKelvin
  recordAt := fun _ components => components.totalKelvin
  valueAt := Components.cosmologicalKelvin

noncomputable def cosmologicalOnly : Components := ⟨7 / 2, 0⟩

noncomputable def otherOnly : Components := ⟨0, 7 / 2⟩

theorem the_reported_scalar_residual_allows_both_component_attributions :
    originRecordAccess.RecordFiberAt () (7 / 2) cosmologicalOnly ∧
      originRecordAccess.RecordFiberAt () (7 / 2) otherOnly := by
  norm_num [PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordFiberAt,
    originRecordAccess, cosmologicalOnly, otherOnly, Components.totalKelvin]

theorem a_positive_reported_residual_does_not_require_cosmological_origin :
    originRecordAccess.RecordFiberAt () (7 / 2) otherOnly ∧
      ¬0 < otherOnly.cosmologicalKelvin := by
  exact ⟨the_reported_scalar_residual_allows_both_component_attributions.2,
    by norm_num [otherOnly]⟩

theorem the_same_reported_residual_does_not_exclude_cosmological_origin :
    originRecordAccess.RecordFiberAt () (7 / 2) cosmologicalOnly ∧
      ¬cosmologicalOnly.cosmologicalKelvin = 0 := by
  exact ⟨the_reported_scalar_residual_allows_both_component_attributions.1,
    by norm_num [cosmologicalOnly]⟩

theorem the_reported_record_constrains_neither_presence_nor_absence_of_cosmology :
    ¬originRecordAccess.RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) ∧
      ¬originRecordAccess.RecordConstrainsValueAt () (7 / 2) (fun value => value = 0) := by
  constructor
  · intro constrained
    have positive := constrained.2 otherOnly
      the_reported_scalar_residual_allows_both_component_attributions.2
    norm_num [originRecordAccess, otherOnly] at positive
  · intro constrained
    have zero := constrained.2 cosmologicalOnly
      the_reported_scalar_residual_allows_both_component_attributions.1
    norm_num [originRecordAccess, cosmologicalOnly] at zero

theorem the_reported_record_does_not_determine_a_cosmological_temperature :
    ¬exists temperature, originRecordAccess.RecordDeterminesValueAt () (7 / 2) temperature := by
  have ambiguity := originRecordAccess.ambiguous_record_does_not_determine_a_value
    () cosmologicalOnly otherOnly
    the_reported_scalar_residual_allows_both_component_attributions.1.1
    the_reported_scalar_residual_allows_both_component_attributions.2.1
    (by norm_num [originRecordAccess, Components.totalKelvin, cosmologicalOnly, otherOnly])
    (by norm_num [originRecordAccess, cosmologicalOnly, otherOnly])
  simpa [originRecordAccess, Components.totalKelvin, cosmologicalOnly] using ambiguity

/-- An additional bound on every noncosmological residual contribution would
change the inference. Such a bound is not supplied by the possibility statement. -/
theorem a_separate_bound_on_other_contributions_forces_a_positive_cosmological_remainder
    (components : Components) (record otherBound : Real)
    (compatible : originRecordAccess.RecordFiberAt () record components)
    (bounded : components.otherKelvin <= otherBound)
    (strict : otherBound < record) :
    0 < components.cosmologicalKelvin := by
  have total : components.cosmologicalKelvin + components.otherKelvin = record := compatible.2
  linarith

end ResidualOrigin

structure PenziasWilsonTypes where
  Description : Type uDescription
  Instrument : Type uInstrument
  Observation : Type uObservation
  Reference : Type uReference
  RawSignal : Type uRawSignal
  Background : Type uBackground
  Contaminants : Type uContaminants
  CheckSuite : Type uCheckSuite
  Uncertainty : Type uUncertainty
  Temperature : Type uTemperature
  Frequency : Type uFrequency
  Interval : Type uInterval
  SpectralIndex : Type uSpectralIndex
  Regime : Type uRegime

/--
Paper-local value readout for the note added in proof on journal p. 421.
The source compares the 404 Mc/s minimum temperature with the 4080 Mc/s
residual and reports that the average spectrum is no steeper than
`lambda^0.7`. Since wavelength is inverse frequency, the retained
dimensionless wavelength ratio is the high-frequency to low-frequency ratio.
The radio-source comparison remains a separate physical relation.
-/
structure ProofStageSpectrumFormulaReadout where
  highFrequencyMegacyclesPerSecondValue : Real
  highFrequencyResidualKelvinValue : Real
  lowFrequencyMegacyclesPerSecondValue : Real
  lowFrequencyMinimumKelvinValue : Real
  maximumWavelengthPowerValue : Real

namespace ProofStageSpectrumFormulaReadout

/-- The two-frequency comparison uses ordered positive frequencies, positive
temperatures, and a nonnegative maximum wavelength power. -/
def FormulaDomainAt
    (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  readout.lowFrequencyMegacyclesPerSecondValue < readout.highFrequencyMegacyclesPerSecondValue /\
    0 < readout.highFrequencyResidualKelvinValue /\
      0 < readout.lowFrequencyMegacyclesPerSecondValue /\
        0 < readout.lowFrequencyMinimumKelvinValue /\
          0 <= readout.maximumWavelengthPowerValue

/-- The literal numerical values reported on pp. 420-421 and in the note
added in proof. -/
def ReportedValuesAt
    (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  readout.highFrequencyMegacyclesPerSecondValue = (4080 : Real) /\
    readout.highFrequencyResidualKelvinValue = (35 / 10 : Real) /\
      readout.lowFrequencyMegacyclesPerSecondValue = (404 : Real) /\
        readout.lowFrequencyMinimumKelvinValue = (16 : Real) /\
          readout.maximumWavelengthPowerValue = (7 / 10 : Real)

/--
The note's `no steeper than lambda^0.7` statement, written with the
frequency ratio corresponding to the low-to-high wavelength ratio. This is
the sourced two-frequency bound, not an internally derived spectral fit.
-/
noncomputable def NoSteeperThanWavelengthPowerAt
    (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  readout.lowFrequencyMinimumKelvinValue /
      readout.highFrequencyResidualKelvinValue <=
    Real.rpow
      (readout.highFrequencyMegacyclesPerSecondValue /
        readout.lowFrequencyMegacyclesPerSecondValue)
      readout.maximumWavelengthPowerValue

/-- The complete selected proof-note source formula package. -/
noncomputable def SourceFormulaAt
    (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ReportedValuesAt /\
      readout.NoSteeperThanWavelengthPowerAt

end ProofStageSpectrumFormulaReadout

/-- Candidate antenna temperatures at the same two frequencies used in the
p. 421 comparison. No power law between those frequencies is assumed. -/
structure RadioSourceSpectrum where
  highFrequencyKelvin : Real
  lowFrequencyKelvin : Real

namespace RadioSourceSpectrum

/-- A whole explanation supplies the high-frequency residual without exceeding
the low-frequency sky temperature. Other low-frequency emission is nonnegative. -/
def AccountsForWholeResidual
    (spectrum : RadioSourceSpectrum) (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  spectrum.highFrequencyKelvin = readout.highFrequencyResidualKelvinValue ∧
    0 <= spectrum.lowFrequencyKelvin ∧
      spectrum.lowFrequencyKelvin <= readout.lowFrequencyMinimumKelvinValue

/-- The source's separately supplied radio-population spectral comparison,
expressed as an actual two-frequency temperature ratio, not an exclusion. -/
noncomputable def SteeperThanReadoutBound
    (spectrum : RadioSourceSpectrum) (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  0 < spectrum.highFrequencyKelvin ∧
    Real.rpow (readout.highFrequencyMegacyclesPerSecondValue /
      readout.lowFrequencyMegacyclesPerSecondValue) readout.maximumWavelengthPowerValue <
        spectrum.lowFrequencyKelvin / spectrum.highFrequencyKelvin

/-- Journal p. 421: the two-frequency bound and a strictly steeper candidate
spectrum contradict a whole explanation. They do not exclude a small contribution. -/
theorem a_steeper_spectrum_cannot_account_for_the_whole_residual
    (spectrum : RadioSourceSpectrum) (readout : ProofStageSpectrumFormulaReadout)
    (domain : readout.FormulaDomainAt) (bound : readout.NoSteeperThanWavelengthPowerAt)
    (steeper : spectrum.SteeperThanReadoutBound readout) :
    ¬spectrum.AccountsForWholeResidual readout := by
  intro fits
  have ratioBound := div_le_div_of_nonneg_right fits.2.2 (le_of_lt domain.2.1)
  have strict := steeper.2
  rw [fits.1] at strict
  exact (not_lt_of_ge (le_trans ratioBound bound)) strict

end RadioSourceSpectrum

/-- Finite, selected horn-antenna controls behind the paper's explicitly
observationally scoped directional, polarization, and seasonal statements. -/
structure ObservedSkyUniformityReadout where
  directionalResidualKelvinValueAt : Nat -> Real
  observedDirectionAt : Nat -> Prop
  firstObservedDirection : Nat
  secondObservedDirection : Nat
  polarizationResidualKelvinValueAt : Nat -> Real
  observedPolarizationAt : Nat -> Prop
  firstObservedPolarization : Nat
  secondObservedPolarization : Nat
  temporalResidualKelvinValueAt : Nat -> Real
  observedMonthAt : Nat -> Prop
  firstObservedMonth : Nat
  lastObservedMonth : Nat
  directionToleranceKelvinValue : Real
  polarizationToleranceKelvinValue : Real
  seasonalToleranceKelvinValue : Real

namespace ObservedSkyUniformityReadout

/-- Isotropy is bounded equality on a nontrivial selected sample, not a
statement about every possible sky direction. -/
def IsotropicWithinObservedDirectionsAt
    (readout : ObservedSkyUniformityReadout) : Prop :=
  0 < readout.directionToleranceKelvinValue ∧
    readout.observedDirectionAt readout.firstObservedDirection ∧
      readout.observedDirectionAt readout.secondObservedDirection ∧
        readout.firstObservedDirection ≠ readout.secondObservedDirection ∧
          ∀ first second : Nat,
            readout.observedDirectionAt first ->
              readout.observedDirectionAt second ->
                abs
                  (readout.directionalResidualKelvinValueAt first -
                    readout.directionalResidualKelvinValueAt second) ≤
                  readout.directionToleranceKelvinValue

/-- Absence of polarization is bounded equality between actually sampled
distinct polarization orientations. -/
def UnpolarizedWithinObservedOrientationsAt
    (readout : ObservedSkyUniformityReadout) : Prop :=
  0 < readout.polarizationToleranceKelvinValue ∧
    readout.observedPolarizationAt readout.firstObservedPolarization ∧
      readout.observedPolarizationAt readout.secondObservedPolarization ∧
        readout.firstObservedPolarization ≠
          readout.secondObservedPolarization ∧
          ∀ first second : Nat,
            readout.observedPolarizationAt first ->
              readout.observedPolarizationAt second ->
                abs
                  (readout.polarizationResidualKelvinValueAt first -
                    readout.polarizationResidualKelvinValueAt second) ≤
                  readout.polarizationToleranceKelvinValue

/-- Seasonal stability is confined to the explicitly sampled ten-month
July 1964-April 1965 interval and is not a future-time claim. -/
def StableWithinObservedTenMonthIntervalAt
    (readout : ObservedSkyUniformityReadout) : Prop :=
  0 < readout.seasonalToleranceKelvinValue ∧
    readout.observedMonthAt readout.firstObservedMonth ∧
      readout.observedMonthAt readout.lastObservedMonth ∧
        readout.lastObservedMonth = readout.firstObservedMonth + 9 ∧
          (∀ month : Nat, readout.observedMonthAt month ->
            readout.firstObservedMonth ≤ month ∧
              month ≤ readout.lastObservedMonth) ∧
            ∀ first second : Nat,
              readout.observedMonthAt first ->
                readout.observedMonthAt second ->
                  abs
                    (readout.temporalResidualKelvinValueAt first -
                      readout.temporalResidualKelvinValueAt second) ≤
                    readout.seasonalToleranceKelvinValue

end ObservedSkyUniformityReadout

/-- Separate source-reported horn foregrounds and component uncertainties. -/
structure SourceForegroundComponentReadout where
  ohmicLossTemperatureKelvinValue : Real
  actualGroundBacklobeTemperatureKelvinValue : Real
  groundBacklobeUpperBoundKelvinValue : Real
  totalCalibrationUncertaintyKelvinValue : Real
  atmosphericUncertaintyKelvinValue : Real
  ohmicLossUncertaintyKelvinValue : Real

namespace SourceForegroundComponentReadout

def ReportedOhmicLossAt
    (readout : SourceForegroundComponentReadout) : Prop :=
  readout.ohmicLossTemperatureKelvinValue = (8 / 10 : Real)

/-- The article bounds an actual nonnegative back-lobe contribution strictly. -/
def GroundBacklobeBelowSourceUpperBoundAt
    (readout : SourceForegroundComponentReadout) : Prop :=
  0 ≤ readout.actualGroundBacklobeTemperatureKelvinValue ∧
    readout.actualGroundBacklobeTemperatureKelvinValue <
        readout.groundBacklobeUpperBoundKelvinValue ∧
      readout.groundBacklobeUpperBoundKelvinValue = (1 / 10 : Real)

def ReportedComponentUncertaintiesAt
    (readout : SourceForegroundComponentReadout) : Prop :=
  readout.totalCalibrationUncertaintyKelvinValue = (3 / 10 : Real) ∧
    readout.atmosphericUncertaintyKelvinValue = (3 / 10 : Real) ∧
      readout.ohmicLossUncertaintyKelvinValue = (4 / 10 : Real)

end SourceForegroundComponentReadout

/-!
Journal p. 420 reports estimates and their errors, not exact physical component
temperatures. The following additive error model separates the reported
central values from candidate actual values. Interpreting the quoted errors
as simultaneous hard bounds is an additional conditional model, not a claim
about confidence levels, independence, or the historical error prescription.
-/
namespace ForegroundErrors

structure Readout where
  totalCenter : Real
  atmosphereCenter : Real
  ohmicCenter : Real
  backlobe : Real
  totalBound : Real
  atmosphereBound : Real
  ohmicBound : Real

structure Offsets where
  total : Real
  atmosphere : Real
  ohmic : Real

def Readout.centralSubtraction (readout : Readout) : Real :=
  readout.totalCenter - readout.atmosphereCenter - readout.ohmicCenter - readout.backlobe

def Readout.actualOhmic (readout : Readout) (errors : Offsets) : Real :=
  readout.ohmicCenter + errors.ohmic

def Readout.actualAntenna (readout : Readout) (errors : Offsets) : Real :=
  readout.actualOhmic errors + readout.backlobe

def Readout.actualSubtraction (readout : Readout) (errors : Offsets) : Real :=
  (readout.totalCenter + errors.total) - (readout.atmosphereCenter + errors.atmosphere) -
    readout.actualAntenna errors

def Readout.ComponentErrorsBounded (readout : Readout) (errors : Offsets) : Prop :=
  abs errors.total <= readout.totalBound ∧
    abs errors.atmosphere <= readout.atmosphereBound ∧
      abs errors.ohmic <= readout.ohmicBound

theorem actual_subtraction_error_is_bounded
    (readout : Readout) (errors : Offsets)
    (bounded : readout.ComponentErrorsBounded errors) :
    abs (readout.actualSubtraction errors - readout.centralSubtraction) <=
      readout.totalBound + readout.atmosphereBound + readout.ohmicBound := by
  rcases bounded with ⟨total, atmosphere, ohmic⟩
  rcases abs_le.mp total with ⟨totalLower, totalUpper⟩
  rcases abs_le.mp atmosphere with ⟨atmosphereLower, atmosphereUpper⟩
  rcases abs_le.mp ohmic with ⟨ohmicLower, ohmicUpper⟩
  apply abs_le.mpr
  dsimp [Readout.actualSubtraction, Readout.actualAntenna, Readout.actualOhmic,
    Readout.centralSubtraction]
  constructor <;> linarith

theorem zero_component_errors_recover_only_central_subtraction (readout : Readout) :
    readout.actualSubtraction ⟨0, 0, 0⟩ = readout.centralSubtraction := by
  dsimp [Readout.actualSubtraction, Readout.actualAntenna, Readout.actualOhmic,
    Readout.centralSubtraction]
  ring

/-- The same candidate physical subtraction expressed in the residual-record
model. The record error includes a change from the component center. -/
def Readout.toResidualEstimate (readout : Readout) (center : Real) (errors : Offsets) :
    ResidualRecord.Estimate where
  residualKelvin := readout.actualSubtraction errors
  errorKelvin := center - readout.actualSubtraction errors

theorem residual_record_compatibility_iff
    (readout : Readout) (center width : Real) (errors : Offsets) :
    (ResidualRecord.recordAccess width).RecordFiberAt () center
      (readout.toResidualEstimate center errors) ↔
        abs (readout.actualSubtraction errors - center) <= width := by
  simp [PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordFiberAt,
    ResidualRecord.recordAccess, Readout.toResidualEstimate, abs_sub_comm]

theorem bounded_components_give_a_recentered_residual_record
    (readout : Readout) (center width : Real) (errors : Offsets)
    (bounded : readout.ComponentErrorsBounded errors)
    (budget : readout.totalBound + readout.atmosphereBound + readout.ohmicBound +
      abs (readout.centralSubtraction - center) <= width) :
    (ResidualRecord.recordAccess width).RecordFiberAt () center
      (readout.toResidualEstimate center errors) := by
  apply (residual_record_compatibility_iff readout center width errors).mpr
  have componentBound := actual_subtraction_error_is_bounded readout errors bounded
  have triangle := abs_add_le (readout.actualSubtraction errors - readout.centralSubtraction)
    (readout.centralSubtraction - center)
  have cancellation : readout.actualSubtraction errors - readout.centralSubtraction +
      (readout.centralSubtraction - center) = readout.actualSubtraction errors - center := by ring
  rw [cancellation] at triangle
  linarith

/-- Exact specification of the entire simultaneous hard-error box. The two
opposed corners make the budget sharp; no probabilistic independence or
historical confidence prescription is assumed or derived. Journal p. 420's
reported interval remains a separate source input. -/
theorem component_box_fits_residual_record_iff
    (readout : Readout) (center width : Real)
    (totalNonnegative : 0 <= readout.totalBound)
    (atmosphereNonnegative : 0 <= readout.atmosphereBound)
    (ohmicNonnegative : 0 <= readout.ohmicBound) :
    (∀ errors, readout.ComponentErrorsBounded errors ->
      (ResidualRecord.recordAccess width).RecordFiberAt () center
        (readout.toResidualEstimate center errors)) ↔
      readout.totalBound + readout.atmosphereBound + readout.ohmicBound +
        abs (readout.centralSubtraction - center) <= width := by
  constructor
  · intro allErrors
    have upperAdmissible : readout.ComponentErrorsBounded
        ⟨readout.totalBound, -readout.atmosphereBound, -readout.ohmicBound⟩ := by
      simp [Readout.ComponentErrorsBounded, abs_of_nonneg totalNonnegative,
        abs_of_nonneg atmosphereNonnegative, abs_of_nonneg ohmicNonnegative]
    have lowerAdmissible : readout.ComponentErrorsBounded
        ⟨-readout.totalBound, readout.atmosphereBound, readout.ohmicBound⟩ := by
      simp [Readout.ComponentErrorsBounded, abs_of_nonneg totalNonnegative,
        abs_of_nonneg atmosphereNonnegative, abs_of_nonneg ohmicNonnegative]
    have upper := (abs_le.mp ((residual_record_compatibility_iff readout center width _).mp
      (allErrors _ upperAdmissible))).2
    have lower := (abs_le.mp ((residual_record_compatibility_iff readout center width _).mp
      (allErrors _ lowerAdmissible))).1
    have biasBound : abs (readout.centralSubtraction - center) <=
        width - (readout.totalBound + readout.atmosphereBound + readout.ohmicBound) := by
      dsimp [Readout.actualSubtraction, Readout.actualAntenna, Readout.actualOhmic,
        Readout.centralSubtraction] at upper lower ⊢
      apply abs_le.mpr
      constructor <;> linarith
    linarith
  · intro budget errors bounded
    exact bounded_components_give_a_recentered_residual_record readout center width errors bounded budget

/-- The 0.05K backlobe and offsets are logical controls, not historical data. -/
noncomputable def sourceCentralReadout : Readout :=
  ⟨67 / 10, 23 / 10, 8 / 10, 1 / 20, 3 / 10, 3 / 10, 4 / 10⟩

noncomputable def largerOhmicLoss : Offsets := ⟨0, 0, 4 / 10⟩

noncomputable def opposedComponentErrors : Offsets := ⟨3 / 10, -3 / 10, -4 / 10⟩

theorem source_central_values_allow_a_different_physical_ohmic_loss :
    (sourceCentralReadout.ComponentErrorsBounded largerOhmicLoss ∧
      sourceCentralReadout.ohmicCenter = 8 / 10) ∧
      ¬sourceCentralReadout.actualOhmic largerOhmicLoss = 8 / 10 := by
  norm_num [Readout.ComponentErrorsBounded, Readout.actualOhmic,
    sourceCentralReadout, largerOhmicLoss]

theorem a_central_antenna_allowance_need_not_bound_actual_antenna_loss :
    (sourceCentralReadout.ComponentErrorsBounded largerOhmicLoss ∧
      sourceCentralReadout.ohmicCenter + sourceCentralReadout.backlobe < 9 / 10) ∧
      ¬sourceCentralReadout.actualAntenna largerOhmicLoss < 9 / 10 := by
  norm_num [Readout.ComponentErrorsBounded, Readout.actualAntenna, Readout.actualOhmic,
    sourceCentralReadout, largerOhmicLoss]

theorem bounded_component_errors_do_not_preserve_the_central_residual_interval :
    sourceCentralReadout.ComponentErrorsBounded largerOhmicLoss ∧
      ¬(7 / 2 < sourceCentralReadout.actualSubtraction largerOhmicLoss ∧
        sourceCentralReadout.actualSubtraction largerOhmicLoss <= 18 / 5) := by
  norm_num [Readout.ComponentErrorsBounded, Readout.actualSubtraction,
    Readout.actualAntenna, Readout.actualOhmic, sourceCentralReadout, largerOhmicLoss]

theorem a_component_error_box_does_not_supply_the_reported_aggregate_interval :
    sourceCentralReadout.ComponentErrorsBounded opposedComponentErrors ∧
      ¬abs (sourceCentralReadout.actualSubtraction opposedComponentErrors - 7 / 2) <= 1 := by
  have actual : sourceCentralReadout.actualSubtraction opposedComponentErrors = 91 / 20 := by
    dsimp only [Readout.actualSubtraction, Readout.actualAntenna, Readout.actualOhmic,
      sourceCentralReadout, opposedComponentErrors]
    ring
  rw [actual]
  norm_num [Readout.ComponentErrorsBounded, sourceCentralReadout, opposedComponentErrors]

end ForegroundErrors

structure HornRadiometerFramework (T : PenziasWilsonTypes) where
  selectedDescription : T.Description
  hornRadiometer : T.Instrument
  zenithObservation : T.Observation
  heliumReference : T.Reference
  totalAntennaSignal : T.RawSignal
  excessAntennaTemperature : T.Background
  atmosphericAndAntennaContributions : T.Contaminants
  instrumentalAndSkyChecks : T.CheckSuite
  residualUncertainty : T.Uncertainty
  totalTemperature : T.Temperature
  atmosphericTemperature : T.Temperature
  antennaLossTemperature : T.Temperature
  residualTemperature : T.Temperature
  observingFrequency : T.Frequency
  proofStageComparisonFrequency : T.Frequency
  proofStageLowFrequencyMinimumTemperature : T.Temperature
  proofStageMaximumSpectralIndex : T.SpectralIndex
  observingInterval : T.Interval
  measurementRegime : T.Regime
  temperatureKelvinValueAt : T.Temperature -> Real
  uncertaintyKelvinValueAt : T.Uncertainty -> Real
  frequencyMegacyclesPerSecondValueAt : T.Frequency -> Real
  spectralIndexPowerValueAt : T.SpectralIndex -> Real
  observedSkyUniformityReadout : ObservedSkyUniformityReadout
  sourceForegroundComponentReadout : SourceForegroundComponentReadout
  validity : ValidityContext T.Description T.Regime
  instrumentObservesAt : T.Instrument -> T.Observation -> T.Regime -> Prop
  calibrationReferenceUsedAt : T.Reference -> T.Instrument -> T.Regime -> Prop
  rawSignalRecordedAt : T.Observation -> T.RawSignal -> T.Regime -> Prop
  contaminantsSelectedAt :
    T.Contaminants -> T.Observation -> T.Regime -> Prop
  checkSuiteSelectedAt : T.CheckSuite -> T.Observation -> T.Regime -> Prop
  calibrationCalculatedAt :
    T.Instrument -> T.Reference -> T.RawSignal -> T.Uncertainty ->
      T.Regime -> Prop
  backgroundSeparatedAt :
    T.RawSignal -> T.Contaminants -> T.Background -> T.Regime -> Prop
  uncertaintyAssignedAt : T.Background -> T.Uncertainty -> T.Regime -> Prop
  checksAppliedAt :
    T.CheckSuite -> T.Instrument -> T.Observation -> T.Regime -> Prop
  residualStableAcrossChecksAt :
    T.Background -> T.CheckSuite -> T.Uncertainty -> T.Regime -> Prop
  selectedContaminantsInsufficientAt :
    T.Contaminants -> T.Background -> T.Uncertainty -> T.Regime -> Prop
  detectionInterpretationAdmissibleAt :
    T.Background -> T.Observation -> T.Regime -> Prop
  backgroundDetectedAt : T.Background -> T.Regime -> Prop
  /-- Actual temperature possession, independent of the reported estimator
  and its uncertainty. The 1965 measurement does not supply exact equality. -/
  physicallyHasTemperatureAt : T.Background -> T.Temperature -> T.Regime -> Prop
  hornReflectorMeasuresZenithAt :
    T.Instrument -> T.Observation -> T.Frequency -> T.Regime -> Prop
  maserSwitchesAgainstHeliumReferenceAt :
    T.Instrument -> T.Reference -> T.Regime -> Prop
  impedanceMismatchNegligibleAt : T.Instrument -> T.Regime -> Prop
  totalAntennaTemperatureMeasuredAt :
    T.RawSignal -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  atmosphericSecantLawCalculatedAt :
    T.Contaminants -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  ohmicAndBacklobeCalculatedAt :
    T.Contaminants -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  seamLeakageAndRotaryJointTestsNegativeAt :
    T.CheckSuite -> T.Instrument -> T.Regime -> Prop
  groundBacklobeBoundedAt : T.CheckSuite -> T.Instrument -> T.Regime -> Prop
  residualTemperatureCalculatedAt :
    T.RawSignal -> T.Contaminants -> T.Background -> T.Temperature ->
      T.Uncertainty -> T.Regime -> Prop
  otherFrequencyBoundsConsistentAt :
    T.Background -> T.Frequency -> T.Regime -> Prop
  proofStageLowFrequencyMinimumMeasuredAt :
    T.Frequency -> T.Temperature -> T.Regime -> Prop
  proofStageAverageSpectrumBoundCalculatedAt :
    T.Background -> T.Frequency -> T.Temperature -> T.Frequency ->
      T.Temperature -> T.SpectralIndex -> T.Regime -> Prop
  /-- Membership identifies the known-source candidate populations covered by
  the independent empirical spectral comparison, not every conceivable origin. -/
  knownRadioSourceCandidateAt : T.Background -> T.Regime -> Prop
  radioSourceSpectrumAt : T.Background -> T.Regime -> RadioSourceSpectrum
  companionCosmologicalExplanationPossibleAt :
    T.Background -> T.Regime -> Prop
  /-- An independent evidence assessment, not supplied or negated by p. 420's
  possibility statement. No observational route assumes this relation. -/
  companionSupportAssessmentAt :
    T.Observation -> T.Background -> T.Regime -> Prop
  theoryUsesBackgroundModel :
    PenziasWilsonTheory ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        Prop
  backgroundModelRepresentsWorld :
    CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
      PenziasWilsonWorld -> Prop
  theoryClaim :
    PenziasWilsonTheory ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        CalibratedResidualBackgroundClaim -> Prop
  physicalClaim :
    PenziasWilsonWorld ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        CalibratedResidualBackgroundClaim -> Prop

namespace HornRadiometerFramework

variable {T : PenziasWilsonTypes}

/-- The article claims directional uniformity only for the selected
background, performed observation, regime, and actually sampled directions. -/
def residualIsotropicWithinObservationsAt
    (framework : HornRadiometerFramework T)
    (background : T.Background) (observation : T.Observation)
    (regime : T.Regime) : Prop :=
  background = framework.excessAntennaTemperature ∧
    observation = framework.zenithObservation ∧
      regime = framework.measurementRegime ∧
        framework.observedSkyUniformityReadout.IsotropicWithinObservedDirectionsAt

/-- The paper's unpolarized claim is a bounded comparison across distinct
observed polarization orientations, not unrestricted polarization absence. -/
def residualUnpolarizedWithinObservationsAt
    (framework : HornRadiometerFramework T)
    (background : T.Background) (observation : T.Observation)
    (regime : T.Regime) : Prop :=
  background = framework.excessAntennaTemperature ∧
    observation = framework.zenithObservation ∧
      regime = framework.measurementRegime ∧
        ObservedSkyUniformityReadout.UnpolarizedWithinObservedOrientationsAt
          framework.observedSkyUniformityReadout

/-- Seasonal stability is limited to the selected observation interval and
its ten-month July-to-April sample. -/
def residualSeasonallyStableAt
    (framework : HornRadiometerFramework T)
    (background : T.Background) (interval : T.Interval)
    (regime : T.Regime) : Prop :=
  background = framework.excessAntennaTemperature ∧
    interval = framework.observingInterval ∧
      regime = framework.measurementRegime ∧
        ObservedSkyUniformityReadout.StableWithinObservedTenMonthIntervalAt
          framework.observedSkyUniformityReadout

def toCalibratedResidualBackgroundContext
    (framework : HornRadiometerFramework T) :
    CalibratedResidualBackgroundContext
      T.Description T.Instrument T.Observation T.Reference T.RawSignal
        T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime where
  selectedDescription := framework.selectedDescription
  selectedInstrument := framework.hornRadiometer
  selectedObservation := framework.zenithObservation
  selectedCalibrationReference := framework.heliumReference
  selectedRawSignal := framework.totalAntennaSignal
  selectedBackgroundSignal := framework.excessAntennaTemperature
  selectedContaminants := framework.atmosphericAndAntennaContributions
  selectedCheckSuite := framework.instrumentalAndSkyChecks
  selectedUncertainty := framework.residualUncertainty
  selectedRegime := framework.measurementRegime
  validity := framework.validity
  instrumentObservesAt := framework.instrumentObservesAt
  calibrationReferenceUsedAt := framework.calibrationReferenceUsedAt
  rawSignalRecordedAt := framework.rawSignalRecordedAt
  contaminantsSelectedAt := framework.contaminantsSelectedAt
  checkSuiteSelectedAt := framework.checkSuiteSelectedAt
  calibrationCalculatedAt := framework.calibrationCalculatedAt
  backgroundSeparatedAt := framework.backgroundSeparatedAt
  uncertaintyAssignedAt := framework.uncertaintyAssignedAt
  checksAppliedAt := framework.checksAppliedAt
  residualStableAcrossChecksAt := framework.residualStableAcrossChecksAt
  selectedContaminantsInsufficientAt :=
    framework.selectedContaminantsInsufficientAt
  detectionInterpretationAdmissibleAt :=
    framework.detectionInterpretationAdmissibleAt
  backgroundDetectedAt := framework.backgroundDetectedAt

def sharedBackgroundModel
    (framework : HornRadiometerFramework T) :
    CalibratedResidualBackgroundModel
      T.Description T.Instrument T.Observation T.Reference T.RawSignal
        T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime :=
  framework.toCalibratedResidualBackgroundContext.selectedModel

theorem background_model_retains_paper_semantics
    (framework : HornRadiometerFramework T) :
    framework.toCalibratedResidualBackgroundContext
      |>.SelectedCalibratedResidualBackgroundSemanticsAt
        framework.sharedBackgroundModel :=
  rfl

/-!
## Mathematical residual and physical background value

Source anchor: Penzias and Wilson 1965, pp. 419-420. The recorded total
antenna temperature is reduced by the separately estimated atmospheric and
antenna contributions before the residual is interpreted as a detected
background.

The calibrated residual-temperature functional is a mathematical quantity.
Its numerical output becomes a physical value of the detected background only
after foreground separation and the paper's detection interpretation bridge.
-/

structure ResidualTemperatureFunctional (Description : Type uDescription) where
  description : Description

def selectedResidualTemperatureFunctional
    (framework : HornRadiometerFramework T) :
    ResidualTemperatureFunctional T.Description where
  description := framework.selectedDescription

def toResidualTemperatureRepresentationContext
    (framework : HornRadiometerFramework T) :
    QuantityRepresentationContext
      T.Observation T.Background T.RawSignal T.Background
        (ResidualTemperatureFunctional T.Description)
          T.Temperature T.Temperature T.Regime where
  physicallyHasValueAt :=
    fun physicalQuantity background observation temperature regime =>
      physicalQuantity = background ∧
        observation = framework.zenithObservation ∧
          framework.physicallyHasTemperatureAt background temperature regime
  mathematicalStateAdmissibleAt := fun rawSignal regime =>
    framework.rawSignalRecordedAt
      framework.zenithObservation rawSignal regime
  mathematicalQuantityAdmissibleAt := fun functional regime =>
    framework.validity.validAt functional.description regime
  representsStateAt := fun rawSignal background observation regime =>
    background = framework.excessAntennaTemperature ∧
      observation = framework.zenithObservation ∧
        rawSignal = framework.totalAntennaSignal ∧
          framework.backgroundSeparatedAt
              rawSignal framework.atmosphericAndAntennaContributions
                background regime ∧
            framework.detectionInterpretationAdmissibleAt
              background observation regime
  representsQuantityAt := fun functional background observation regime =>
    functional.description = framework.selectedDescription ∧
      background = framework.excessAntennaTemperature ∧
        observation = framework.zenithObservation ∧
          framework.validity.validAt framework.selectedDescription regime
  assignsValueAt := fun functional rawSignal temperature regime =>
    functional.description = framework.selectedDescription ∧
      rawSignal = framework.totalAntennaSignal ∧
        framework.residualTemperatureCalculatedAt
          rawSignal framework.atmosphericAndAntennaContributions
            framework.excessAntennaTemperature temperature
              framework.residualUncertainty regime
  representsValueAt :=
    fun mathematicalValue physicalValue _functional _background _regime =>
      mathematicalValue = physicalValue

theorem detected_residual_temperature_functional_is_value_bearing
    (framework : HornRadiometerFramework T)
    (valid : framework.validity.validAt
      framework.selectedDescription framework.measurementRegime)
    (rawRecorded : framework.rawSignalRecordedAt
      framework.zenithObservation framework.totalAntennaSignal
        framework.measurementRegime)
    (separated : framework.backgroundSeparatedAt
      framework.totalAntennaSignal
        framework.atmosphericAndAntennaContributions
          framework.excessAntennaTemperature framework.measurementRegime)
    (interpretation : framework.detectionInterpretationAdmissibleAt
      framework.excessAntennaTemperature framework.zenithObservation
        framework.measurementRegime)
    (residual : framework.residualTemperatureCalculatedAt
      framework.totalAntennaSignal
        framework.atmosphericAndAntennaContributions
          framework.excessAntennaTemperature framework.residualTemperature
            framework.residualUncertainty framework.measurementRegime)
    :
    framework.toResidualTemperatureRepresentationContext
      |>.ValueBearingRepresentationAt
        framework.selectedResidualTemperatureFunctional
          framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime := by
  exact
    ⟨framework.totalAntennaSignal, framework.excessAntennaTemperature,
      framework.residualTemperature, framework.residualTemperature,
      ⟨⟨rawRecorded, valid,
          ⟨rfl, rfl, rfl, separated, interpretation⟩,
            ⟨rfl, rfl, rfl, valid⟩⟩,
        ⟨rfl, rfl, residual⟩, rfl⟩⟩

/-!
## Operational-access realization

Penzias and Wilson 1965, pp. 419-420, identify the selected zenith
observation, horn-reflector antenna, switching radiometer, helium reference,
and recorded antenna signal before interpreting the residual as a physical
background. The adapter keeps three propositions separate: an available
measurement procedure, its actual performance, and the later physical-
existence conclusion supplied by calibrated foreground accounting.
-/

abbrev HornObservationProcedure (Observation : Type uObservation) :=
  CalibratedResidualObservationProcedure Observation

def toOperationalAccessContext
    (framework : HornRadiometerFramework T) :
    PhysicsLogic.Philosophy.Observability.OperationalAccessContext
      T.Observation T.Background (HornObservationProcedure T.Observation)
        T.Instrument Unit T.Regime :=
  framework.sharedBackgroundModel.toOperationalAccessContext

def toMeasurementPerformanceContext
    (framework : HornRadiometerFramework T) :
    PhysicsLogic.Philosophy.Observability.MeasurementPerformanceContext
      T.Observation T.Background (HornObservationProcedure T.Observation)
        Unit T.Regime :=
  framework.sharedBackgroundModel.toMeasurementPerformanceContext

def toPhysicalExistenceContext
    (framework : HornRadiometerFramework T) :
    PhysicsLogic.Philosophy.Observability.PhysicalExistenceContext
      T.Observation T.Background T.Regime where
  physicallyExistsFor := fun background observation regime =>
    background = framework.excessAntennaTemperature ∧
      observation = framework.zenithObservation ∧
        framework.backgroundDetectedAt background regime

def toOperationalValueContext
    (framework : HornRadiometerFramework T) :
    OperationalValueContext
      T.Observation T.Background T.RawSignal T.Background
        (ResidualTemperatureFunctional T.Description) T.Temperature
          T.Temperature (HornObservationProcedure T.Observation)
            T.Instrument Unit T.Regime :=
  framework.sharedBackgroundModel.toOperationalValueContext
    framework.toResidualTemperatureRepresentationContext

def RecordedResidualTemperatureEstimate
    (framework : HornRadiometerFramework T) : Prop :=
  framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
    () framework.totalAntennaSignal framework.excessAntennaTemperature
      framework.selectedResidualTemperatureFunctional
        framework.excessAntennaTemperature framework.residualTemperature
          framework.residualTemperature framework.zenithObservation
            framework.measurementRegime

theorem recorded_residual_temperature_iff_shared_assignment
    (framework : HornRadiometerFramework T) :
    framework.RecordedResidualTemperatureEstimate ↔
      framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
        () framework.totalAntennaSignal framework.excessAntennaTemperature
          framework.selectedResidualTemperatureFunctional
            framework.excessAntennaTemperature framework.residualTemperature
              framework.residualTemperature framework.zenithObservation
                framework.measurementRegime :=
  Iff.rfl

/-- Exact physical value requires an independent soundness premise. It is
not an output of the source's uncertain foreground-accounting route. -/
theorem recorded_estimate_and_faithfulness_establish_exact_residual_value
    (framework : HornRadiometerFramework T)
    (recorded : framework.RecordedResidualTemperatureEstimate)
    (faithful : framework.toResidualTemperatureRepresentationContext.FaithfullyRepresentsAt
      framework.selectedResidualTemperatureFunctional framework.excessAntennaTemperature
        framework.zenithObservation framework.measurementRegime) :
    framework.toOperationalValueContext.OperationallyEstablishedValueAt
      () framework.totalAntennaSignal framework.excessAntennaTemperature
        framework.selectedResidualTemperatureFunctional framework.excessAntennaTemperature
          framework.residualTemperature framework.residualTemperature
            framework.zenithObservation framework.measurementRegime :=
  faithful_recorded_measurement_establishes_operational_value
    framework.toOperationalValueContext () framework.totalAntennaSignal
      framework.excessAntennaTemperature framework.selectedResidualTemperatureFunctional
        framework.excessAntennaTemperature framework.residualTemperature
          framework.residualTemperature framework.zenithObservation
            framework.measurementRegime recorded faithful

def toEvidenceSupportContext
    (framework : HornRadiometerFramework T) :
    EvidenceSupportContext
      PenziasWilsonTheory T.Background T.Observation T.Regime where
  modelEvidence :=
    { accessible := fun observation regime =>
        framework.toOperationalAccessContext.OperationallyAccessible
          () framework.excessAntennaTemperature observation regime
      obtains := fun observation regime =>
        framework.toMeasurementPerformanceContext.MeasurementPerformedAt
          () framework.excessAntennaTemperature observation regime
      supportsModel := fun observation background regime =>
        observation = framework.zenithObservation /\
          background = framework.excessAntennaTemperature /\
            framework.backgroundDetectedAt background regime }
  modelOf := fun background theory =>
    background = framework.excessAntennaTemperature ∧
      (theory = .calibratedRadioObservation ∨
        framework.theoryUsesBackgroundModel theory framework.sharedBackgroundModel)
  supportsTheory := fun observation theory regime =>
    observation = framework.zenithObservation ∧
      match theory with
      | .calibratedRadioObservation =>
          framework.backgroundDetectedAt
            framework.excessAntennaTemperature regime
      | .companionCosmologicalBackground =>
          framework.companionSupportAssessmentAt observation
            framework.excessAntennaTemperature regime

/-!
Penzias and Wilson, p. 420, call the companion-letter cosmological account a
possible explanation. This neither supplies nor negates an assessment of its
evidential support. The observational transfer establishes calibrated radio
observation; the companion assessment remains an independent relation.
-/

def toCompanionPossibilityStatusContext
    (framework : HornRadiometerFramework T) :
    PossibilityStatusContext PenziasWilsonTheory T.Regime where
  consideredPossibleAt := fun theory regime =>
    theory = .companionCosmologicalBackground ∧
      framework.companionCosmologicalExplanationPossibleAt
        framework.excessAntennaTemperature regime

def toCompanionEvidentialStatusContext
    (framework : HornRadiometerFramework T) :
    EvidentialStatusContext
      T.Observation PenziasWilsonTheory T.Regime where
  supportsAt :=
    framework.toEvidenceSupportContext.SupportsTheory

def ResidualModelEvidence
    (framework : HornRadiometerFramework T) : Prop :=
  framework.toEvidenceSupportContext.SupportsModel
    framework.zenithObservation framework.excessAntennaTemperature
      framework.measurementRegime

def CalibratedObservationTheoryEvidence
    (framework : HornRadiometerFramework T) : Prop :=
  framework.toEvidenceSupportContext.SupportsTheory
    framework.zenithObservation .calibratedRadioObservation
      framework.measurementRegime

def EstablishedResidualEvidenceTransfer
    (framework : HornRadiometerFramework T) : Prop :=
  framework.ResidualModelEvidence ∧
    framework.CalibratedObservationTheoryEvidence

/-- The instrument, reference, observation, and selected accounting setup. -/
def HornRadiometerSetup
    (framework : HornRadiometerFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.measurementRegime ∧
    framework.instrumentObservesAt
        framework.hornRadiometer framework.zenithObservation
          framework.measurementRegime ∧
      framework.hornReflectorMeasuresZenithAt
          framework.hornRadiometer framework.zenithObservation
            framework.observingFrequency framework.measurementRegime ∧
        framework.calibrationReferenceUsedAt
            framework.heliumReference framework.hornRadiometer
              framework.measurementRegime ∧
          framework.maserSwitchesAgainstHeliumReferenceAt
              framework.hornRadiometer framework.heliumReference
                framework.measurementRegime ∧
            framework.impedanceMismatchNegligibleAt
                framework.hornRadiometer framework.measurementRegime ∧
              framework.rawSignalRecordedAt
                  framework.zenithObservation framework.totalAntennaSignal
                    framework.measurementRegime ∧
                framework.contaminantsSelectedAt
                    framework.atmosphericAndAntennaContributions
                      framework.zenithObservation framework.measurementRegime ∧
                  framework.checkSuiteSelectedAt
                    framework.instrumentalAndSkyChecks
                      framework.zenithObservation framework.measurementRegime

theorem horn_setup_realizes_shared_setup
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup) :
    framework.sharedBackgroundModel.SelectedSetup := by
  rcases setup with
    ⟨valid, observes, _horn, reference, _switch, _matched, raw,
      contaminants, checks⟩
  exact ⟨valid, observes, reference, raw, contaminants, checks⟩

theorem horn_setup_realizes_shared_selected_setup
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup) :
    framework.toCalibratedResidualBackgroundContext
      |>.SelectedCalibratedResidualBackgroundSetupAt
        framework.sharedBackgroundModel :=
  ⟨framework.background_model_retains_paper_semantics,
    framework.horn_setup_realizes_shared_setup setup⟩

theorem horn_setup_realizes_operational_access_and_performance
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup) :
    framework.toOperationalAccessContext.OperationallyAccessible
          () framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime ∧
      framework.toMeasurementPerformanceContext.MeasurementPerformedAt
          () framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime := by
  rcases setup with
    ⟨_valid, observes, _horn, _reference, _switch, _matched, recorded,
      _contaminants, _checks⟩
  constructor
  · exact
      ⟨⟨framework.zenithObservation⟩, framework.hornRadiometer,
        ⟨rfl, rfl, rfl, rfl⟩, observes, ⟨rfl, rfl⟩⟩
  · exact
      ⟨⟨framework.zenithObservation⟩, ⟨rfl, rfl, rfl, rfl⟩,
        rfl, recorded⟩

def ReferenceCalibrationCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.HornRadiometerSetup ->
    framework.totalAntennaTemperatureMeasuredAt
        framework.totalAntennaSignal framework.totalTemperature
          framework.residualUncertainty framework.measurementRegime ∧
      framework.calibrationCalculatedAt
        framework.hornRadiometer framework.heliumReference
          framework.totalAntennaSignal framework.residualUncertainty
            framework.measurementRegime

def EstablishedCalibratedMeasurement
    (framework : HornRadiometerFramework T) : Prop :=
  framework.totalAntennaTemperatureMeasuredAt
      framework.totalAntennaSignal framework.totalTemperature
        framework.residualUncertainty framework.measurementRegime ∧
    framework.calibrationCalculatedAt
      framework.hornRadiometer framework.heliumReference
      framework.totalAntennaSignal framework.residualUncertainty
          framework.measurementRegime

/-- The separate `0.8 K` ohmic loss and strict below-`0.1 K` back-lobe bound. -/
def ReportedForegroundComponentValuesAt
    (framework : HornRadiometerFramework T) : Prop :=
  framework.sourceForegroundComponentReadout.ReportedOhmicLossAt ∧
    framework.sourceForegroundComponentReadout.GroundBacklobeBelowSourceUpperBoundAt

/-- The independently reported calibration, atmospheric, and ohmic errors. -/
def ReportedComponentUncertaintyValuesAt
    (framework : HornRadiometerFramework T) : Prop :=
  framework.sourceForegroundComponentReadout.ReportedComponentUncertaintiesAt

/-- Astrophysical Journal p. 420: at 4080 Mc/s the measured total antenna
temperature is 6.7 K, the atmospheric contribution is 2.3 K, the combined
ohmic-loss and back-lobe contribution is 0.9 K, and the remaining unaccounted
temperature is 3.5 plus or minus 1.0 K. The central `0.8 K` ohmic estimate,
strictly sub-`0.1 K` ground back-lobe, and three source-reported uncertainty
components remain separate from the rounded allowance. The bundle records
reported values; it does not reperform radiometer calibration or accounting. -/
def ReportedAccountingValuesAt
    (framework : HornRadiometerFramework T) : Prop :=
  framework.frequencyMegacyclesPerSecondValueAt framework.observingFrequency =
      (4080 : Real) ∧
    framework.temperatureKelvinValueAt framework.totalTemperature =
      (67 / 10 : Real) ∧
      framework.temperatureKelvinValueAt framework.atmosphericTemperature =
        (23 / 10 : Real) ∧
        framework.temperatureKelvinValueAt framework.antennaLossTemperature =
          (9 / 10 : Real) ∧
          framework.temperatureKelvinValueAt framework.residualTemperature =
            (35 / 10 : Real) ∧
            framework.uncertaintyKelvinValueAt framework.residualUncertainty =
              (1 : Real) ∧
              framework.ReportedForegroundComponentValuesAt ∧
                framework.ReportedComponentUncertaintyValuesAt

def centralForegroundReadout (framework : HornRadiometerFramework T) : ForegroundErrors.Readout where
  totalCenter := framework.temperatureKelvinValueAt framework.totalTemperature
  atmosphereCenter := framework.temperatureKelvinValueAt framework.atmosphericTemperature
  ohmicCenter := framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue
  backlobe := framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue
  totalBound := framework.sourceForegroundComponentReadout.totalCalibrationUncertaintyKelvinValue
  atmosphereBound := framework.sourceForegroundComponentReadout.atmosphericUncertaintyKelvinValue
  ohmicBound := framework.sourceForegroundComponentReadout.ohmicLossUncertaintyKelvinValue

theorem reported_component_bounds_control_actual_subtraction_error
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt)
    (errors : ForegroundErrors.Offsets)
    (bounded : framework.centralForegroundReadout.ComponentErrorsBounded errors) :
    abs (framework.centralForegroundReadout.actualSubtraction errors -
      framework.centralForegroundReadout.centralSubtraction) <= 1 := by
  have bound := ForegroundErrors.actual_subtraction_error_is_bounded
    framework.centralForegroundReadout errors bounded
  have components := reported.2.2.2.2.2.2.2
  rcases components with ⟨total, atmosphere, ohmic⟩
  change abs (_ - _) <=
    framework.sourceForegroundComponentReadout.totalCalibrationUncertaintyKelvinValue +
    framework.sourceForegroundComponentReadout.atmosphericUncertaintyKelvinValue +
    framework.sourceForegroundComponentReadout.ohmicLossUncertaintyKelvinValue at bound
  rw [total, atmosphere, ohmic] at bound
  norm_num at bound
  exact bound

/-- Central ohmic estimate plus the bounded backlobe, not exact physical loss. -/
theorem reported_allowance_bounds_central_ohmic_plus_backlobe
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue +
        framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue <
      framework.temperatureKelvinValueAt framework.antennaLossTemperature := by
  rcases reported with
    ⟨_frequency, _total, _atmosphere, allowance, _residual,
      _uncertainty, foreground, _componentUncertainties⟩
  rcases foreground with ⟨ohmic, _nonnegative, below, upperBound⟩
  change
    framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue =
      (8 / 10 : Real) at ohmic
  rw [ohmic, allowance]
  rw [upperBound] at below
  linarith

/-- Strict backlobe control rules out equality for the central-value sum. -/
theorem reported_allowance_is_not_exact_central_foreground_sum
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    framework.temperatureKelvinValueAt framework.antennaLossTemperature ≠
      framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue +
        framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue := by
  have bounded :=
    framework.reported_allowance_bounds_central_ohmic_plus_backlobe
      reported
  linarith

/-- Subtraction of central estimates lies above `3.5 K`; offsets are not zeroed
in the separate physical-error model. -/
theorem reported_components_bound_central_subtraction
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    framework.temperatureKelvinValueAt framework.residualTemperature <
        framework.temperatureKelvinValueAt framework.totalTemperature -
          framework.temperatureKelvinValueAt framework.atmosphericTemperature -
            framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue -
              framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue ∧
      framework.temperatureKelvinValueAt framework.totalTemperature -
          framework.temperatureKelvinValueAt framework.atmosphericTemperature -
            framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue -
              framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue ≤
        framework.temperatureKelvinValueAt framework.residualTemperature +
          (1 / 10 : Real) := by
  rcases reported with
    ⟨_frequency, total, atmosphere, _allowance, residual,
      _uncertainty, foreground, _componentUncertainties⟩
  rcases foreground with ⟨ohmic, nonnegative, below, upperBound⟩
  change
    framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue =
      (8 / 10 : Real) at ohmic
  rw [upperBound] at below
  rw [total, atmosphere, residual, ohmic]
  constructor <;> norm_num at * <;> linarith

theorem reported_component_bounds_give_a_conditional_actual_residual_interval
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt)
    (errors : ForegroundErrors.Offsets)
    (bounded : framework.centralForegroundReadout.ComponentErrorsBounded errors) :
    5 / 2 < framework.centralForegroundReadout.actualSubtraction errors ∧
      framework.centralForegroundReadout.actualSubtraction errors <= 23 / 5 := by
  have central := framework.reported_components_bound_central_subtraction reported
  change framework.temperatureKelvinValueAt framework.residualTemperature <
      framework.centralForegroundReadout.centralSubtraction ∧
    framework.centralForegroundReadout.centralSubtraction <=
      framework.temperatureKelvinValueAt framework.residualTemperature + (1 / 10 : Real) at central
  rw [reported.2.2.2.2.1] at central
  have bounds := abs_le.mp
    (framework.reported_component_bounds_control_actual_subtraction_error reported errors bounded)
  constructor <;> linarith

/-- The reported `1.0 K` budget equals the conservative sum `0.3+0.3+0.4`. -/
theorem reported_component_uncertainties_sum_to_residual_budget
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    framework.uncertaintyKelvinValueAt framework.residualUncertainty =
      framework.sourceForegroundComponentReadout.totalCalibrationUncertaintyKelvinValue +
        framework.sourceForegroundComponentReadout.atmosphericUncertaintyKelvinValue +
          framework.sourceForegroundComponentReadout.ohmicLossUncertaintyKelvinValue := by
  rcases reported with
    ⟨_frequency, _total, _atmosphere, _allowance, _residual,
      residualUncertainty, _foreground, componentUncertainties⟩
  rcases componentUncertainties with ⟨calibration, atmosphere, ohmic⟩
  rw [residualUncertainty, calibration, atmosphere, ohmic]
  norm_num

/-- The observed excess is positive throughout the paper's stated symmetric
residual-uncertainty interval. This asserts only the reported measurement
range, not a confidence level, statistical coverage, or cosmological cause. -/
def PositiveResidualThroughoutReportedUncertaintyAt
    (framework : HornRadiometerFramework T) : Prop :=
  0 < framework.uncertaintyKelvinValueAt framework.residualUncertainty ∧
    ∀ residualValue : Real,
      abs
          (residualValue -
            framework.temperatureKelvinValueAt framework.residualTemperature) ≤
          framework.uncertaintyKelvinValueAt framework.residualUncertainty →
        0 < residualValue

/-- The original `3.5 plus or minus 1.0 K` report has a strictly positive lower
endpoint: every retained interval value is at least `2.5 K`. -/
theorem reported_residual_uncertainty_interval_is_strictly_positive
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    framework.PositiveResidualThroughoutReportedUncertaintyAt := by
  rcases reported with ⟨_frequency, _total, _atmosphere, _antenna,
    centralResidual, residualUncertainty, _foreground, _componentUncertainties⟩
  constructor
  · rw [residualUncertainty]
    norm_num
  · intro residualValue withinUncertainty
    rw [centralResidual, residualUncertainty] at withinUncertainty
    have lowerBound := (abs_le.mp withinUncertainty).1
    linarith

/-- The reported interval constrains the residual-record model. Applying this
to a component subtraction additionally requires record compatibility. -/
theorem reported_residual_record_constrains_positive_temperature
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    (ResidualRecord.recordAccess
      (framework.uncertaintyKelvinValueAt framework.residualUncertainty)).RecordConstrainsValueAt
        () (framework.temperatureKelvinValueAt framework.residualTemperature)
        (fun residual => 0 < residual) := by
  have positive := framework.reported_residual_uncertainty_interval_is_strictly_positive reported
  apply (ResidualRecord.recordAccess _).record_constraint_mono () _
    (fun residual => abs (residual - framework.temperatureKelvinValueAt framework.residualTemperature) <=
      framework.uncertaintyKelvinValueAt framework.residualUncertainty) _
    (ResidualRecord.record_retains_uncertainty_interval _ _ (le_of_lt positive.1))
  exact positive.2

theorem reported_residual_record_does_not_determine_exact_temperature
    (framework : HornRadiometerFramework T)
    (reported : framework.ReportedAccountingValuesAt) :
    Not (exists temperature,
      (ResidualRecord.recordAccess
        (framework.uncertaintyKelvinValueAt framework.residualUncertainty)).RecordDeterminesValueAt
          () (framework.temperatureKelvinValueAt framework.residualTemperature) temperature) := by
  rcases reported with ⟨_frequency, _total, _atmosphere, _antenna,
    centralResidual, residualUncertainty, _foreground, _componentUncertainties⟩
  rw [centralResidual, residualUncertainty]
  convert ResidualRecord.the_reported_positive_interval_does_not_determine_exact_temperature.2 using 1
  norm_num

/-- The proof-note readout is definitionally tied to the paper's selected
404 Mc/s comparison, 4080 Mc/s residual, and maximum spectral index. -/
noncomputable def proofStageSpectrumFormulaReadout
    (framework : HornRadiometerFramework T) :
    ProofStageSpectrumFormulaReadout where
  highFrequencyMegacyclesPerSecondValue :=
    framework.frequencyMegacyclesPerSecondValueAt framework.observingFrequency
  highFrequencyResidualKelvinValue :=
    framework.temperatureKelvinValueAt framework.residualTemperature
  lowFrequencyMegacyclesPerSecondValue :=
    framework.frequencyMegacyclesPerSecondValueAt
      framework.proofStageComparisonFrequency
  lowFrequencyMinimumKelvinValue :=
    framework.temperatureKelvinValueAt
      framework.proofStageLowFrequencyMinimumTemperature
  maximumWavelengthPowerValue :=
    framework.spectralIndexPowerValueAt framework.proofStageMaximumSpectralIndex

/-- Journal p. 421's literal two-frequency proof-note formula package,
scoped to the selected background comparison. -/
noncomputable def ProofStageSpectrumFormulaAt
    (framework : HornRadiometerFramework T) : Prop :=
  framework.proofStageSpectrumFormulaReadout.SourceFormulaAt

/-- The known-source comparison is inhabited and concerns actual ratios at
the selected frequencies. Classification and spectral values are supplied
independently; neither is inferred from the residual measurement. -/
noncomputable def knownRadioSourceSpectraSteeperThanBoundAt
    (framework : HornRadiometerFramework T) (index : T.SpectralIndex)
    (regime : T.Regime) : Prop :=
  (∃ candidate, framework.knownRadioSourceCandidateAt candidate regime) ∧
    ∀ candidate, framework.knownRadioSourceCandidateAt candidate regime ->
      (framework.radioSourceSpectrumAt candidate regime).SteeperThanReadoutBound
        { framework.proofStageSpectrumFormulaReadout with
          maximumWavelengthPowerValue := framework.spectralIndexPowerValueAt index }

/-- Selected known-source populations cannot supply the whole residual while
remaining within the observed low-frequency sky budget. No cosmological origin
or absence of every partial radio contribution follows from this statement. -/
noncomputable def knownRadioSourceSpectrumExcludedAt
    (framework : HornRadiometerFramework T) (background : T.Background)
    (regime : T.Regime) : Prop :=
  background = framework.excessAntennaTemperature ∧ regime = framework.measurementRegime ∧
    ∀ candidate, framework.knownRadioSourceCandidateAt candidate regime ->
      ¬(framework.radioSourceSpectrumAt candidate regime).AccountsForWholeResidual
        framework.proofStageSpectrumFormulaReadout

/-- The paper's reported component values satisfy the displayed antenna-
temperature balance. This checks the arithmetic relation without pretending
to prove the experimental calibration or subtraction model. -/
theorem reported_accounting_values_balance_total_temperature
    (framework : HornRadiometerFramework T)
    (values : framework.ReportedAccountingValuesAt) :
    framework.temperatureKelvinValueAt framework.totalTemperature =
      framework.temperatureKelvinValueAt framework.atmosphericTemperature +
        framework.temperatureKelvinValueAt framework.antennaLossTemperature +
          framework.temperatureKelvinValueAt framework.residualTemperature := by
  rcases values with ⟨_frequency, total, atmosphere, antenna, residual,
    _uncertainty, _foreground, _componentUncertainties⟩
  rw [total, atmosphere, antenna, residual]
  norm_num [div_eq_mul_inv]

theorem reference_calibration_establishes_calibrated_measurement
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calculation : framework.ReferenceCalibrationCalculation) :
    framework.EstablishedCalibratedMeasurement :=
  calculation setup

def ForegroundAccountingCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.HornRadiometerSetup ->
    framework.calibrationCalculatedAt
        framework.hornRadiometer framework.heliumReference
          framework.totalAntennaSignal framework.residualUncertainty
            framework.measurementRegime ->
      framework.atmosphericSecantLawCalculatedAt
          framework.atmosphericAndAntennaContributions
            framework.atmosphericTemperature framework.residualUncertainty
              framework.measurementRegime ∧
        framework.ohmicAndBacklobeCalculatedAt
            framework.atmosphericAndAntennaContributions
              framework.antennaLossTemperature framework.residualUncertainty
                framework.measurementRegime ∧
          framework.residualTemperatureCalculatedAt
              framework.totalAntennaSignal
                framework.atmosphericAndAntennaContributions
                  framework.excessAntennaTemperature
                    framework.residualTemperature framework.residualUncertainty
                      framework.measurementRegime ∧
            framework.backgroundSeparatedAt
              framework.totalAntennaSignal
                framework.atmosphericAndAntennaContributions
                  framework.excessAntennaTemperature
                    framework.measurementRegime ∧
              framework.ReportedAccountingValuesAt

def ResidualUncertaintyCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.HornRadiometerSetup ->
    framework.backgroundSeparatedAt
        framework.totalAntennaSignal
          framework.atmosphericAndAntennaContributions
            framework.excessAntennaTemperature framework.measurementRegime ->
      framework.uncertaintyAssignedAt
        framework.excessAntennaTemperature framework.residualUncertainty
          framework.measurementRegime

def InstrumentAndSkyRobustnessCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.HornRadiometerSetup ->
    framework.backgroundSeparatedAt
        framework.totalAntennaSignal
          framework.atmosphericAndAntennaContributions
            framework.excessAntennaTemperature framework.measurementRegime ->
      framework.uncertaintyAssignedAt
          framework.excessAntennaTemperature framework.residualUncertainty
            framework.measurementRegime ->
        framework.seamLeakageAndRotaryJointTestsNegativeAt
            framework.instrumentalAndSkyChecks framework.hornRadiometer
              framework.measurementRegime ∧
          framework.groundBacklobeBoundedAt
              framework.instrumentalAndSkyChecks framework.hornRadiometer
                framework.measurementRegime ∧
            framework.checksAppliedAt
                framework.instrumentalAndSkyChecks framework.hornRadiometer
                  framework.zenithObservation framework.measurementRegime ∧
              framework.residualStableAcrossChecksAt
                  framework.excessAntennaTemperature
                    framework.instrumentalAndSkyChecks
                      framework.residualUncertainty framework.measurementRegime ∧
                framework.selectedContaminantsInsufficientAt
                  framework.atmosphericAndAntennaContributions
                    framework.excessAntennaTemperature
                      framework.residualUncertainty framework.measurementRegime

def ResidualDetectionInterpretationCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundSeparatedAt
      framework.totalAntennaSignal
        framework.atmosphericAndAntennaContributions
          framework.excessAntennaTemperature framework.measurementRegime ->
    framework.uncertaintyAssignedAt
        framework.excessAntennaTemperature framework.residualUncertainty
          framework.measurementRegime ->
      framework.residualStableAcrossChecksAt
          framework.excessAntennaTemperature
            framework.instrumentalAndSkyChecks framework.residualUncertainty
              framework.measurementRegime ->
        framework.selectedContaminantsInsufficientAt
            framework.atmosphericAndAntennaContributions
              framework.excessAntennaTemperature framework.residualUncertainty
                framework.measurementRegime ->
          framework.detectionInterpretationAdmissibleAt
            framework.excessAntennaTemperature framework.zenithObservation
              framework.measurementRegime

def ResidualDetectionBridgeCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.detectionInterpretationAdmissibleAt
      framework.excessAntennaTemperature framework.zenithObservation
        framework.measurementRegime ->
    framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime

/-- Typed identity of the original horn-radiometer residual route. -/
inductive PenziasWilsonResidualDetectionDerivation where
  | hornReferenceSwitchingAndForegroundAccounting
deriving DecidableEq, Repr

/-!
Journal pp. 419-421: the derivation retains the horn setup, manual switching
against the helium reference, atmospheric and antenna accounting, uncertainty,
instrument and sky checks, and the separate interpretation and detection
bridges. It stores no established shared endpoint or structural explanation.
-/
def penziasWilsonResidualDetectionDerivationObtains
    (framework : HornRadiometerFramework T) :
    PenziasWilsonResidualDetectionDerivation -> Prop
  | .hornReferenceSwitchingAndForegroundAccounting =>
      framework.HornRadiometerSetup ∧
        framework.ReferenceCalibrationCalculation ∧
          framework.ForegroundAccountingCalculation ∧
            framework.ResidualUncertaintyCalculation ∧
              framework.InstrumentAndSkyRobustnessCalculation ∧
                framework.ResidualDetectionInterpretationCalculation ∧
                  framework.ResidualDetectionBridgeCalculation

theorem paper_inputs_make_shared_detection_route_applicable
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext.RouteApplicableAt
      framework.sharedBackgroundModel := by
  have selectedSetup :=
    framework.horn_setup_realizes_shared_selected_setup setup
  have replaySetup :
      framework.sharedBackgroundModel.SelectedSetup →
        framework.HornRadiometerSetup := by
    intro sharedSetup
    rcases sharedSetup with
      ⟨valid, observes, reference, raw, contaminants, checks⟩
    rcases setup with
      ⟨_cachedValid, _cachedObserves, horn, _cachedReference, switches,
        matched, _cachedRaw, _cachedContaminants, _cachedChecks⟩
    exact
      ⟨valid, observes, horn, reference, switches, matched, raw,
        contaminants, checks⟩
  apply
    framework.toCalibratedResidualBackgroundContext.inputs_make_route_applicable
      selectedSetup.1 selectedSetup.2
  · intro sharedSetup
    have localSetup := replaySetup sharedSetup
    exact (calibration localSetup).2
  · intro sharedSetup calibrated
    have localSetup := replaySetup sharedSetup
    exact (accounting localSetup calibrated).2.2.2.1
  · intro sharedSetup separated
    have localSetup := replaySetup sharedSetup
    exact uncertainty localSetup separated
  · intro sharedSetup separated assigned
    have localSetup := replaySetup sharedSetup
    rcases robustness localSetup separated assigned with
      ⟨_seams, _backlobe, checks, stable, insufficient⟩
    exact ⟨checks, stable, insufficient⟩
  · exact interpretation
  · exact bridge

theorem
    horn_accounting_inputs_realize_structural_residual_detection_explanation
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.DirectStructuralCalibratedResidualBackgroundExplanationAt
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.applicable_route_realizes_structural_calibrated_residual_background_explanation
      (framework.paper_inputs_make_shared_detection_route_applicable
        setup calibration accounting uncertainty robustness interpretation
          bridge)

theorem
    horn_accounting_inputs_realize_source_structural_residual_detection_explanation
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
        framework.sharedBackgroundModel
          .hornReferenceSwitchingAndForegroundAccounting
            framework.penziasWilsonResidualDetectionDerivationObtains :=
  framework.toCalibratedResidualBackgroundContext
    |>.source_derivation_and_applicable_route_realize_source_structural_calibrated_residual_background_explanation
      .hornReferenceSwitchingAndForegroundAccounting
        framework.penziasWilsonResidualDetectionDerivationObtains
          ⟨setup, calibration, accounting, uncertainty, robustness,
            interpretation, bridge⟩
          (framework.paper_inputs_make_shared_detection_route_applicable
            setup calibration accounting uncertainty robustness interpretation
              bridge)

theorem calibrated_accounting_establishes_excess_background_detection
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.EstablishedCalibratedResidualBackgroundDetectionAt
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.applicable_route_establishes_background_detection
      (framework.paper_inputs_make_shared_detection_route_applicable
        setup calibration accounting uncertainty robustness interpretation
          bridge)

theorem
    calibrated_accounting_exhibits_nonvacuous_shared_background_detection
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.sharedBackgroundModel
      |>.NonvacuousCalibratedResidualBackgroundDetectionAt :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
      (framework.calibrated_accounting_establishes_excess_background_detection
        setup calibration accounting uncertainty robustness interpretation
          bridge)

/-- The horn-radiometer route includes its actual helium-reference calibration. -/
theorem horn_measurement_realizes_selected_reference_calibration
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.sharedBackgroundModel.toReferenceCalibrationContext.CalibratedBy
      framework.sharedBackgroundModel.observation
        framework.sharedBackgroundModel.calibrationReference
          framework.sharedBackgroundModel.calibrationReference
            framework.sharedBackgroundModel.rawSignal
              framework.sharedBackgroundModel.instrument
                framework.sharedBackgroundModel.regime :=
  framework.sharedBackgroundModel
    |>.nonvacuous_detection_realizes_selected_reference_calibration
      (framework
        |>.calibrated_accounting_exhibits_nonvacuous_shared_background_detection
          setup calibration accounting uncertainty robustness interpretation
            bridge)

theorem calibrated_excess_realizes_controlled_experimental_detection
    (framework : HornRadiometerFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) :
    framework.sharedBackgroundModel.toExperimentalInferenceContext
      |>.EstablishedControlledDetectionAt
        framework.sharedBackgroundModel.selectedExperimentalAlternative
          framework.sharedBackgroundModel.selectedExperimentalRun
            framework.sharedBackgroundModel.calibrationReference
              framework.sharedBackgroundModel.rawSignal
                framework.sharedBackgroundModel.backgroundSignal
                  framework.sharedBackgroundModel.backgroundSignal
                    framework.sharedBackgroundModel.regime :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_background_detection_realizes_controlled_experimental_detection
      framework.sharedBackgroundModel established

theorem calibrated_route_realizes_operational_measurement_and_physical_background
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toOperationalAccessContext.OperationallyAccessible
          () framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime ∧
      framework.toMeasurementPerformanceContext.MeasurementPerformedAt
          () framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime ∧
      framework.toPhysicalExistenceContext.ObserverIndependentExistence
        framework.excessAntennaTemperature framework.zenithObservation
          framework.measurementRegime := by
  have operational :=
    framework.horn_setup_realizes_operational_access_and_performance setup
  have established :=
    framework.calibrated_accounting_establishes_excess_background_detection
      setup calibration accounting uncertainty robustness interpretation
        bridge
  have detected :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_background_detection established
  change
    framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime
    at detected
  exact ⟨operational.1, operational.2, rfl, rfl, detected⟩

theorem calibrated_route_assigns_residual_temperature_estimate
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation) :
    framework.toResidualTemperatureRepresentationContext
      |>.AssignedRepresentedValueAt
        framework.totalAntennaSignal framework.excessAntennaTemperature
          framework.selectedResidualTemperatureFunctional
            framework.excessAntennaTemperature framework.residualTemperature
              framework.residualTemperature framework.zenithObservation
                framework.measurementRegime := by
  have calibrated := (calibration setup).2
  rcases accounting setup calibrated with
    ⟨_atmosphere, _antenna, residual, separated, _values⟩
  have assigned := uncertainty setup separated
  rcases robustness setup separated assigned with
    ⟨_seams, _backlobe, _checks, stable, insufficient⟩
  have interpreted := interpretation separated assigned stable insufficient
  have representationSetup :
      framework.toResidualTemperatureRepresentationContext
        |>.RepresentationalSetupAt
          framework.totalAntennaSignal framework.excessAntennaTemperature
            framework.selectedResidualTemperatureFunctional
              framework.excessAntennaTemperature framework.zenithObservation
                framework.measurementRegime :=
    ⟨setup.2.2.2.2.2.2.1, setup.1,
      ⟨rfl, rfl, rfl, separated, interpreted⟩,
      ⟨rfl, rfl, rfl, setup.1⟩⟩
  have assignment :
      framework.toResidualTemperatureRepresentationContext.assignsValueAt
        framework.selectedResidualTemperatureFunctional
          framework.totalAntennaSignal framework.residualTemperature
            framework.measurementRegime :=
    ⟨rfl, rfl, residual⟩
  exact ⟨representationSetup, assignment, rfl⟩

theorem calibrated_record_and_representation_record_residual_estimate
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.RecordedResidualTemperatureEstimate := by
  have assigned :=
    framework.calibrated_route_assigns_residual_temperature_estimate
      setup calibration accounting uncertainty robustness interpretation
  have detection :=
    framework
      |>.calibrated_accounting_exhibits_nonvacuous_shared_background_detection
        setup calibration accounting uncertainty robustness interpretation
          bridge
  exact
    framework.sharedBackgroundModel
      |>.nonvacuous_detection_realizes_selected_recorded_measurement_assignment
        framework.toResidualTemperatureRepresentationContext
          framework.selectedResidualTemperatureFunctional
            framework.residualTemperature framework.residualTemperature
              detection assigned

theorem residual_model_support_transfers_to_calibrated_observation_theory
    (framework : HornRadiometerFramework T) :
    framework.toEvidenceSupportContext.ModelEvidenceTransfersToTheory
      framework.excessAntennaTemperature .calibratedRadioObservation
        framework.measurementRegime := by
  refine ⟨⟨rfl, Or.inl rfl⟩, ?_⟩
  intro observation modelSupport
  rcases modelSupport with
    ⟨accessible, obtains, observationEquality, _backgroundEquality,
      detected⟩
  exact
    ⟨accessible, obtains, observationEquality, detected⟩

theorem calibrated_detection_realizes_residual_evidence_transfer
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) :
    framework.EstablishedResidualEvidenceTransfer := by
  have operational :=
    framework.horn_setup_realizes_operational_access_and_performance setup
  have detected :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_background_detection established
  change
    framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime
    at detected
  have modelEvidence : framework.ResidualModelEvidence :=
    ⟨operational.1, operational.2, rfl, rfl, detected⟩
  have theoryEvidence :=
    support_for_model_reaches_theory_only_through_explicit_transfer
      framework.toEvidenceSupportContext
      framework.excessAntennaTemperature .calibratedRadioObservation
      framework.zenithObservation framework.measurementRegime
      modelEvidence
      framework.residual_model_support_transfers_to_calibrated_observation_theory
  exact ⟨modelEvidence, theoryEvidence⟩

theorem established_excess_realizes_every_shared_claim
    (framework : HornRadiometerFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) :
    ∀ claim,
      framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
        framework.sharedBackgroundModel claim :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_detection_realizes_every_shared_claim established

def toCalibratedResidualBackgroundInterpretation
    (framework : HornRadiometerFramework T) :
    CalibratedResidualBackgroundInterpretation
      PenziasWilsonTheory PenziasWilsonWorld T.Description T.Instrument
        T.Observation T.Reference T.RawSignal T.Background T.Contaminants
          T.CheckSuite T.Uncertainty T.Regime where
  theoryUsesCalibratedResidualBackgroundModel :=
    framework.theoryUsesBackgroundModel
  calibratedResidualBackgroundModelRepresentsWorld :=
    framework.backgroundModelRepresentsWorld
  theoryClaim := framework.theoryClaim
  physicalClaim := framework.physicalClaim

theorem background_model_inputs_establish_theory_model_grounding
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (theoryUse : framework.theoryUsesBackgroundModel
      .calibratedRadioObservation framework.sharedBackgroundModel)
    (worldRepresentation : framework.backgroundModelRepresentsWorld
      framework.sharedBackgroundModel .selectedZenithSky)
    (theoryTransfer :
      ∀ claim,
        framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
            framework.sharedBackgroundModel claim ->
          framework.theoryClaim .calibratedRadioObservation
            framework.sharedBackgroundModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
            framework.sharedBackgroundModel claim ->
          framework.physicalClaim .selectedZenithSky
            framework.sharedBackgroundModel claim) :
    framework.toCalibratedResidualBackgroundContext
      |>.TheoryModelGroundingAt
        framework.toCalibratedResidualBackgroundInterpretation
        .calibratedRadioObservation .selectedZenithSky
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.theory_model_inputs_establish_grounding
      framework.toCalibratedResidualBackgroundInterpretation
      (framework.horn_setup_realizes_shared_selected_setup setup)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem paper_routes_establish_grounded_excess_detection
    (framework : HornRadiometerFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (grounding :
      framework.toCalibratedResidualBackgroundContext
        |>.TheoryModelGroundingAt
          framework.toCalibratedResidualBackgroundInterpretation
          .calibratedRadioObservation .selectedZenithSky
          framework.sharedBackgroundModel) :
    framework.toCalibratedResidualBackgroundContext
      |>.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
        framework.toCalibratedResidualBackgroundInterpretation
        .calibratedRadioObservation .selectedZenithSky
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_and_grounding_establish_grounded_detection
      framework.toCalibratedResidualBackgroundInterpretation
      established grounding

theorem grounded_excess_detection_transfers_every_shared_claim
    (framework : HornRadiometerFramework T)
    (grounded :
      framework.toCalibratedResidualBackgroundContext
        |>.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
          framework.toCalibratedResidualBackgroundInterpretation
          .calibratedRadioObservation .selectedZenithSky
          framework.sharedBackgroundModel) :
    ∀ claim,
      (framework.toCalibratedResidualBackgroundContext
        |>.toTheoryModelContext
          framework.toCalibratedResidualBackgroundInterpretation
        |>.theoryEntails
          (CalibratedResidualBackgroundContext.calibratedResidualBackgroundTheoryAt
              PenziasWilsonTheory.calibratedRadioObservation
              framework.sharedBackgroundModel) claim ()) ∧
      (framework.toCalibratedResidualBackgroundContext
        |>.toTheoryModelContext
          framework.toCalibratedResidualBackgroundInterpretation
        |>.trueIn
          (CalibratedResidualBackgroundContext.calibratedResidualBackgroundWorldAt
              PenziasWilsonWorld.selectedZenithSky
              framework.sharedBackgroundModel) claim ()) :=
  framework.toCalibratedResidualBackgroundContext
    |>.grounded_detection_transfers_all_claims_to_theory_and_world
      framework.toCalibratedResidualBackgroundInterpretation grounded

def EstablishedCalibrationAndAccounting
    (framework : HornRadiometerFramework T) : Prop :=
  framework.HornRadiometerSetup ∧
    framework.calibrationCalculatedAt
        framework.hornRadiometer framework.heliumReference
          framework.totalAntennaSignal framework.residualUncertainty
            framework.measurementRegime ∧
      framework.atmosphericSecantLawCalculatedAt
          framework.atmosphericAndAntennaContributions
            framework.atmosphericTemperature framework.residualUncertainty
              framework.measurementRegime ∧
        framework.ohmicAndBacklobeCalculatedAt
            framework.atmosphericAndAntennaContributions
              framework.antennaLossTemperature framework.residualUncertainty
                framework.measurementRegime ∧
          framework.residualTemperatureCalculatedAt
            framework.totalAntennaSignal
              framework.atmosphericAndAntennaContributions
                framework.excessAntennaTemperature
                  framework.residualTemperature framework.residualUncertainty
                    framework.measurementRegime ∧
            framework.backgroundSeparatedAt
              framework.totalAntennaSignal
                framework.atmosphericAndAntennaContributions
                  framework.excessAntennaTemperature
                    framework.measurementRegime ∧
              framework.ReportedAccountingValuesAt

theorem instrument_and_foreground_calculations_establish_accounting
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup)
    (calibration : framework.ReferenceCalibrationCalculation)
    (accounting : framework.ForegroundAccountingCalculation) :
    framework.EstablishedCalibrationAndAccounting := by
  have calibrated := (calibration setup).2
  rcases accounting setup calibrated with
    ⟨atmosphere, antenna, residual, separated, values⟩
  exact ⟨setup, calibrated, atmosphere, antenna, residual, separated, values⟩

/-- The retained accounting conclusion exposes the paper's literal p. 420
temperature and frequency values instead of only named calculation
predicates. -/
theorem established_accounting_retains_reported_temperature_values
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    framework.ReportedAccountingValuesAt :=
  retained.2.2.2.2.2.2

/-- Only the scalar residual is exported to these attribution alternatives;
the complete paper's independent spectral and interpretive inputs are not. -/
theorem established_accounting_residual_does_not_identify_its_origin
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    ResidualOrigin.originRecordAccess.RecordFiberAt ()
        (framework.temperatureKelvinValueAt framework.residualTemperature)
        ResidualOrigin.cosmologicalOnly ∧
      ResidualOrigin.originRecordAccess.RecordFiberAt ()
        (framework.temperatureKelvinValueAt framework.residualTemperature)
        ResidualOrigin.otherOnly ∧
      ¬exists temperature, ResidualOrigin.originRecordAccess.RecordDeterminesValueAt ()
        (framework.temperatureKelvinValueAt framework.residualTemperature) temperature := by
  have reported := framework.established_accounting_retains_reported_temperature_values retained
  have residual := reported.2.2.2.2.1
  rw [residual]
  norm_num only [show (35 / 10 : Real) = 7 / 2 by norm_num]
  exact ⟨ResidualOrigin.the_reported_scalar_residual_allows_both_component_attributions.1,
    ResidualOrigin.the_reported_scalar_residual_allows_both_component_attributions.2,
    ResidualOrigin.the_reported_record_does_not_determine_a_cosmological_temperature⟩

/-- Established accounting retains the actual separate antenna foregrounds. -/
theorem established_accounting_retains_source_foreground_components
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    framework.ReportedForegroundComponentValuesAt :=
  (framework.established_accounting_retains_reported_temperature_values
    retained).2.2.2.2.2.2.1

/-- Established accounting retains all three distinct source error estimates. -/
theorem established_accounting_retains_source_component_uncertainties
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    framework.ReportedComponentUncertaintyValuesAt :=
  (framework.established_accounting_retains_reported_temperature_values
    retained).2.2.2.2.2.2.2

/-- The retained source result distinguishes rounded allowance from central loss. -/
theorem established_accounting_retains_conservative_foreground_allowance
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue +
        framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue <
      framework.temperatureKelvinValueAt framework.antennaLossTemperature :=
  framework.reported_allowance_bounds_central_ohmic_plus_backlobe
    (framework.established_accounting_retains_reported_temperature_values
      retained)

/-- The established foreground accounting certifies that even the lowest
temperature in the original quoted uncertainty interval is a genuine excess. -/
theorem established_accounting_retains_uncertainty_robust_positive_excess
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    framework.PositiveResidualThroughoutReportedUncertaintyAt :=
  framework.reported_residual_uncertainty_interval_is_strictly_positive
    (framework.established_accounting_retains_reported_temperature_values
      retained)

theorem established_accounting_constrains_residual_without_exact_temperature
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting) :
    (ResidualRecord.recordAccess
      (framework.uncertaintyKelvinValueAt framework.residualUncertainty)).RecordConstrainsValueAt
        () (framework.temperatureKelvinValueAt framework.residualTemperature)
        (fun residual => 0 < residual) /\
      Not (exists temperature,
        (ResidualRecord.recordAccess
          (framework.uncertaintyKelvinValueAt framework.residualUncertainty)).RecordDeterminesValueAt
            () (framework.temperatureKelvinValueAt framework.residualTemperature) temperature) := by
  have reported := framework.established_accounting_retains_reported_temperature_values retained
  exact ⟨framework.reported_residual_record_constrains_positive_temperature reported,
    framework.reported_residual_record_does_not_determine_exact_temperature reported⟩

theorem
    retained_accounting_and_detection_contracts_establish_excess_background_detection
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.EstablishedCalibratedResidualBackgroundDetectionAt
        framework.sharedBackgroundModel := by
  rcases retained with
    ⟨setup, calibrated, _atmosphere, _antenna, _residual, separated,
      _values⟩
  have selectedSetup :=
    framework.horn_setup_realizes_shared_selected_setup setup
  have routeApplicable :
      framework.toCalibratedResidualBackgroundContext.RouteApplicableAt
        framework.sharedBackgroundModel := by
    apply
      framework.toCalibratedResidualBackgroundContext
        |>.inputs_make_route_applicable
          selectedSetup.1 selectedSetup.2
    · intro _sharedSetup
      exact calibrated
    · intro _sharedSetup _calibrated
      exact separated
    · intro _sharedSetup separatedFromRoute
      exact uncertainty setup separatedFromRoute
    · intro _sharedSetup separatedFromRoute assigned
      rcases robustness setup separatedFromRoute assigned with
        ⟨_seams, _backlobe, checks, stable, insufficient⟩
      exact ⟨checks, stable, insufficient⟩
    · exact interpretation
    · exact bridge
  exact
    framework.toCalibratedResidualBackgroundContext
      |>.applicable_route_establishes_background_detection routeApplicable

theorem
    retained_accounting_and_detection_contracts_record_residual_estimate
    (framework : HornRadiometerFramework T)
    (retained : framework.EstablishedCalibrationAndAccounting)
    (uncertainty : framework.ResidualUncertaintyCalculation)
    (robustness : framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation : framework.ResidualDetectionInterpretationCalculation)
    (bridge : framework.ResidualDetectionBridgeCalculation) :
    framework.RecordedResidualTemperatureEstimate := by
  have detection :=
    framework
      |>.retained_accounting_and_detection_contracts_establish_excess_background_detection
        retained uncertainty robustness interpretation bridge
  rcases retained with
    ⟨setup, _calibrated, _atmosphere, _antenna, residual, separated,
      _values⟩
  have assigned := uncertainty setup separated
  rcases robustness setup separated assigned with
    ⟨_seams, _backlobe, _checks, stable, insufficient⟩
  have interpreted := interpretation separated assigned stable insufficient
  have representationSetup :
      framework.toResidualTemperatureRepresentationContext
        |>.RepresentationalSetupAt
          framework.totalAntennaSignal framework.excessAntennaTemperature
            framework.selectedResidualTemperatureFunctional
              framework.excessAntennaTemperature framework.zenithObservation
                framework.measurementRegime :=
    ⟨setup.2.2.2.2.2.2.1, setup.1,
      ⟨rfl, rfl, rfl, separated, interpreted⟩,
      ⟨rfl, rfl, rfl, setup.1⟩⟩
  have assignment :
      framework.toResidualTemperatureRepresentationContext
        |>.assignsValueAt
          framework.selectedResidualTemperatureFunctional
            framework.totalAntennaSignal framework.residualTemperature
              framework.measurementRegime :=
    ⟨rfl, rfl, residual⟩
  have assigned :
      framework.toResidualTemperatureRepresentationContext
        |>.AssignedRepresentedValueAt
          framework.totalAntennaSignal framework.excessAntennaTemperature
            framework.selectedResidualTemperatureFunctional
              framework.excessAntennaTemperature framework.residualTemperature
                framework.residualTemperature framework.zenithObservation
                  framework.measurementRegime :=
    ⟨representationSetup, assignment, rfl⟩
  have nonvacuous :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
        detection
  exact
    framework.sharedBackgroundModel
      |>.nonvacuous_detection_realizes_selected_recorded_measurement_assignment
        framework.toResidualTemperatureRepresentationContext
          framework.selectedResidualTemperatureFunctional
            framework.residualTemperature framework.residualTemperature
              nonvacuous assigned

def SkyCharacterizationCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime ->
    framework.residualIsotropicWithinObservationsAt
        framework.excessAntennaTemperature framework.zenithObservation
          framework.measurementRegime ∧
      framework.residualUnpolarizedWithinObservationsAt
          framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime ∧
        framework.residualSeasonallyStableAt
          framework.excessAntennaTemperature framework.observingInterval
            framework.measurementRegime

def EstablishedSkyCharacterization
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime ∧
    framework.residualIsotropicWithinObservationsAt
        framework.excessAntennaTemperature framework.zenithObservation
          framework.measurementRegime ∧
      framework.residualUnpolarizedWithinObservationsAt
          framework.excessAntennaTemperature framework.zenithObservation
            framework.measurementRegime ∧
        framework.residualSeasonallyStableAt
          framework.excessAntennaTemperature framework.observingInterval
            framework.measurementRegime

theorem detected_excess_and_checks_establish_sky_characterization
    (framework : HornRadiometerFramework T)
    (detected : framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime)
    (calculation : framework.SkyCharacterizationCalculation) :
    framework.EstablishedSkyCharacterization :=
  ⟨detected, calculation detected⟩

/-- The completed sky claim contains all three actual finite-sample bounds,
without extrapolating them to unseen directions, orientations, or times. -/
theorem established_sky_characterization_retains_bounded_observed_samples
    (framework : HornRadiometerFramework T)
    (characterization : framework.EstablishedSkyCharacterization) :
    framework.observedSkyUniformityReadout.IsotropicWithinObservedDirectionsAt ∧
      ObservedSkyUniformityReadout.UnpolarizedWithinObservedOrientationsAt
          framework.observedSkyUniformityReadout ∧
        ObservedSkyUniformityReadout.StableWithinObservedTenMonthIntervalAt
          framework.observedSkyUniformityReadout := by
  rcases characterization with ⟨_detected, directional, polarization, temporal⟩
  exact ⟨directional.2.2.2, polarization.2.2.2, temporal.2.2.2⟩

/-- The paper really compares distinct sampled sky directions and distinct
sampled polarization orientations; singleton samples cannot certify either. -/
theorem established_sky_characterization_requires_distinct_observed_controls
    (framework : HornRadiometerFramework T)
    (characterization : framework.EstablishedSkyCharacterization) :
    framework.observedSkyUniformityReadout.firstObservedDirection ≠
        framework.observedSkyUniformityReadout.secondObservedDirection ∧
      framework.observedSkyUniformityReadout.firstObservedPolarization ≠
        framework.observedSkyUniformityReadout.secondObservedPolarization := by
  obtain ⟨directional, polarization, _temporal⟩ :=
    framework.established_sky_characterization_retains_bounded_observed_samples
      characterization
  exact ⟨directional.2.2.2.1, polarization.2.2.2.1⟩

/-- The actual source-qualified temporal statement spans ten sampled months
and makes no claim about an observation outside that interval. -/
theorem established_sky_characterization_retains_ten_month_temporal_scope
    (framework : HornRadiometerFramework T)
    (characterization : framework.EstablishedSkyCharacterization) :
    framework.observedSkyUniformityReadout.lastObservedMonth =
      framework.observedSkyUniformityReadout.firstObservedMonth + 9 := by
  obtain ⟨_directional, _polarization, temporal⟩ :=
    framework.established_sky_characterization_retains_bounded_observed_samples
      characterization
  exact temporal.2.2.2.1

def ProofStageSpectralExclusionCalculation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime ->
    framework.otherFrequencyBoundsConsistentAt
        framework.excessAntennaTemperature framework.observingFrequency
          framework.measurementRegime ∧
      framework.proofStageLowFrequencyMinimumMeasuredAt
          framework.proofStageComparisonFrequency
            framework.proofStageLowFrequencyMinimumTemperature
            framework.measurementRegime ∧
        framework.ProofStageSpectrumFormulaAt ∧
          framework.proofStageAverageSpectrumBoundCalculatedAt
              framework.excessAntennaTemperature framework.observingFrequency
                framework.residualTemperature
                  framework.proofStageComparisonFrequency
                    framework.proofStageLowFrequencyMinimumTemperature
                      framework.proofStageMaximumSpectralIndex
                        framework.measurementRegime ∧
            framework.knownRadioSourceSpectraSteeperThanBoundAt
                framework.proofStageMaximumSpectralIndex
                  framework.measurementRegime

def EstablishedProofStageSpectralExclusion
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime ∧
    framework.otherFrequencyBoundsConsistentAt
        framework.excessAntennaTemperature framework.observingFrequency
          framework.measurementRegime ∧
      framework.proofStageLowFrequencyMinimumMeasuredAt
          framework.proofStageComparisonFrequency
            framework.proofStageLowFrequencyMinimumTemperature
            framework.measurementRegime ∧
        framework.ProofStageSpectrumFormulaAt ∧
          framework.proofStageAverageSpectrumBoundCalculatedAt
              framework.excessAntennaTemperature framework.observingFrequency
                framework.residualTemperature
                  framework.proofStageComparisonFrequency
                    framework.proofStageLowFrequencyMinimumTemperature
                      framework.proofStageMaximumSpectralIndex
                        framework.measurementRegime ∧
            framework.knownRadioSourceSpectraSteeperThanBoundAt
                framework.proofStageMaximumSpectralIndex
                  framework.measurementRegime ∧
              framework.knownRadioSourceSpectrumExcludedAt
                framework.excessAntennaTemperature framework.measurementRegime

theorem proof_note_spectrum_excludes_known_radio_sources
    (framework : HornRadiometerFramework T)
    (detected : framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime)
    (calculation : framework.ProofStageSpectralExclusionCalculation) :
    framework.EstablishedProofStageSpectralExclusion := by
  obtain ⟨otherFrequencies, lowFrequency, formula, averageBound, knownSpectra⟩ := calculation detected
  refine ⟨detected, otherFrequencies, lowFrequency, formula, averageBound, knownSpectra,
    rfl, rfl, ?_⟩
  intro candidate known
  apply RadioSourceSpectrum.a_steeper_spectrum_cannot_account_for_the_whole_residual
    (framework.radioSourceSpectrumAt candidate framework.measurementRegime)
    framework.proofStageSpectrumFormulaReadout formula.1 formula.2.2
  exact knownSpectra.2 candidate known

/-- The completed proof-note exclusion retains the literal 404 Mc/s,
16 K, 4080 Mc/s, 3.5 K, and `lambda^0.7` two-frequency source package. -/
theorem proof_stage_exclusion_retains_reported_spectrum_formula
    (framework : HornRadiometerFramework T)
    (spectrum : framework.EstablishedProofStageSpectralExclusion) :
    framework.ProofStageSpectrumFormulaAt :=
  spectrum.2.2.2.1

theorem companion_model_assignment_iff_separate_model_use
    (framework : HornRadiometerFramework T) :
    framework.toEvidenceSupportContext.modelOf
      framework.excessAntennaTemperature .companionCosmologicalBackground ↔
      framework.theoryUsesBackgroundModel .companionCosmologicalBackground
        framework.sharedBackgroundModel := by
  change (_ = _ ∧
    (PenziasWilsonTheory.companionCosmologicalBackground = .calibratedRadioObservation ∨ _)) ↔ _
  simp

theorem companion_support_iff_separate_assessment
    (framework : HornRadiometerFramework T)
    (setup : framework.HornRadiometerSetup) :
    framework.toCompanionEvidentialStatusContext.supportsAt
      framework.zenithObservation .companionCosmologicalBackground
        framework.measurementRegime ↔
      framework.companionSupportAssessmentAt framework.zenithObservation
        framework.excessAntennaTemperature framework.measurementRegime := by
  have operational :=
    framework.horn_setup_realizes_operational_access_and_performance setup
  exact ⟨fun support => support.2.2.2,
    fun assessment => ⟨operational.1, operational.2, rfl, assessment⟩⟩

def TentativeCompanionExplanation
    (framework : HornRadiometerFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime ∧
    framework.companionCosmologicalExplanationPossibleAt
        framework.excessAntennaTemperature framework.measurementRegime

theorem detected_residual_retains_tentative_companion_explanation
    (framework : HornRadiometerFramework T)
    (detected : framework.backgroundDetectedAt
      framework.excessAntennaTemperature framework.measurementRegime)
    (possible : framework.companionCosmologicalExplanationPossibleAt
      framework.excessAntennaTemperature framework.measurementRegime) :
    framework.TentativeCompanionExplanation :=
  ⟨detected, possible⟩

theorem tentative_companion_explanation_retains_possibility_status
    (framework : HornRadiometerFramework T)
    (explanation : framework.TentativeCompanionExplanation) :
    framework.toCompanionPossibilityStatusContext.consideredPossibleAt
      .companionCosmologicalBackground framework.measurementRegime :=
  ⟨rfl, explanation.2⟩

def withCompanionSupportAssessment
    (framework : HornRadiometerFramework T)
    (assessment : T.Observation -> T.Background -> T.Regime -> Prop) :
    HornRadiometerFramework T :=
  { framework with companionSupportAssessmentAt := assessment }

theorem detection_context_does_not_depend_on_companion_support_assessment
    (framework : HornRadiometerFramework T)
    (assessment : T.Observation -> T.Background -> T.Regime -> Prop) :
    (framework.withCompanionSupportAssessment assessment).toCalibratedResidualBackgroundContext =
      framework.toCalibratedResidualBackgroundContext :=
  rfl

def CompletePaperResult
    (framework : HornRadiometerFramework T) : Prop :=
  framework.EstablishedCalibratedMeasurement ∧
    framework.EstablishedCalibrationAndAccounting ∧
      (framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) ∧
        framework.RecordedResidualTemperatureEstimate ∧
          framework.EstablishedResidualEvidenceTransfer ∧
            framework.EstablishedSkyCharacterization ∧
              framework.EstablishedProofStageSpectralExclusion ∧
                framework.TentativeCompanionExplanation

def withPhysicalTemperatureRelation
    (framework : HornRadiometerFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    HornRadiometerFramework T :=
  { framework with physicallyHasTemperatureAt := relation }

theorem recorded_estimate_does_not_depend_on_exact_physical_temperature
    (framework : HornRadiometerFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    (framework.withPhysicalTemperatureRelation relation).RecordedResidualTemperatureEstimate ↔
      framework.RecordedResidualTemperatureEstimate :=
  Iff.rfl

theorem complete_result_does_not_depend_on_exact_physical_temperature
    (framework : HornRadiometerFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    (framework.withPhysicalTemperatureRelation relation).CompletePaperResult ↔
      framework.CompletePaperResult :=
  Iff.rfl

/-- Changing only the actual temperature preserves the same performed
estimate. The alternative has a real physical-value witness, not an empty
physical relation. Compatibility with an error model remains a separate issue. -/
theorem recorded_estimate_allows_a_distinct_physical_temperature
    (framework : HornRadiometerFramework T)
    (recorded : framework.RecordedResidualTemperatureEstimate)
    (other : T.Temperature) (distinct : other ≠ framework.residualTemperature) :
    let alternative := framework.withPhysicalTemperatureRelation
      (fun background value regime => background = framework.excessAntennaTemperature ∧
        value = other ∧ regime = framework.measurementRegime)
    alternative.RecordedResidualTemperatureEstimate ∧
      alternative.physicallyHasTemperatureAt framework.excessAntennaTemperature
        other framework.measurementRegime ∧
      ¬alternative.toOperationalValueContext.OperationallyEstablishedValueAt
        () framework.totalAntennaSignal framework.excessAntennaTemperature
          framework.selectedResidualTemperatureFunctional framework.excessAntennaTemperature
            framework.residualTemperature framework.residualTemperature
              framework.zenithObservation framework.measurementRegime := by
  refine ⟨recorded, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro established
  rcases established.2 with ⟨_quantity, _observation, _background, equals, _regime⟩
  exact distinct equals.symm

theorem complete_result_does_not_depend_on_companion_support_assessment
    (framework : HornRadiometerFramework T)
    (assessment : T.Observation -> T.Background -> T.Regime -> Prop) :
    (framework.withCompanionSupportAssessment assessment).CompletePaperResult ↔
      framework.CompletePaperResult :=
  Iff.rfl

theorem independent_routes_establish_complete_penzias_wilson_result
    (framework : HornRadiometerFramework T)
    (calibrated : framework.EstablishedCalibratedMeasurement)
    (accounting : framework.EstablishedCalibrationAndAccounting)
    (detection :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (operationalValue :
      framework.RecordedResidualTemperatureEstimate)
    (evidence : framework.EstablishedResidualEvidenceTransfer)
    (sky : framework.EstablishedSkyCharacterization)
    (spectrum : framework.EstablishedProofStageSpectralExclusion)
    (explanation : framework.TentativeCompanionExplanation) :
    framework.CompletePaperResult :=
  ⟨calibrated, accounting, detection, operationalValue, evidence, sky,
    spectrum, explanation⟩

namespace Countermodels

/-- Two observed sky directions agree within the declared tolerance while
an unobserved direction and a post-April month have a larger excess. -/
noncomputable def observedUniformityWithUnseenDirectionalAndFutureVariation :
    ObservedSkyUniformityReadout where
  directionalResidualKelvinValueAt := fun direction =>
    if direction = 2 then 10 else 35 / 10
  observedDirectionAt := fun direction => direction = 0 ∨ direction = 1
  firstObservedDirection := 0
  secondObservedDirection := 1
  polarizationResidualKelvinValueAt := fun _orientation => 35 / 10
  observedPolarizationAt := fun orientation =>
    orientation = 0 ∨ orientation = 1
  firstObservedPolarization := 0
  secondObservedPolarization := 1
  temporalResidualKelvinValueAt := fun month =>
    if month = 10 then 10 else 35 / 10
  observedMonthAt := fun month => month ≤ 9
  firstObservedMonth := 0
  lastObservedMonth := 9
  directionToleranceKelvinValue := 1
  polarizationToleranceKelvinValue := 1
  seasonalToleranceKelvinValue := 1

theorem observed_directional_agreement_does_not_establish_global_isotropy :
    ObservedSkyUniformityReadout.IsotropicWithinObservedDirectionsAt
        observedUniformityWithUnseenDirectionalAndFutureVariation ∧
      ¬(ObservedSkyUniformityReadout.observedDirectionAt
          observedUniformityWithUnseenDirectionalAndFutureVariation 2) ∧
        ObservedSkyUniformityReadout.directionToleranceKelvinValue
              observedUniformityWithUnseenDirectionalAndFutureVariation <
          abs
            (ObservedSkyUniformityReadout.directionalResidualKelvinValueAt
                observedUniformityWithUnseenDirectionalAndFutureVariation 0 -
              ObservedSkyUniformityReadout.directionalResidualKelvinValueAt
                observedUniformityWithUnseenDirectionalAndFutureVariation 2) := by
  dsimp [observedUniformityWithUnseenDirectionalAndFutureVariation,
    ObservedSkyUniformityReadout.IsotropicWithinObservedDirectionsAt]
  constructor
  · refine ⟨by norm_num, Or.inl rfl, Or.inr rfl, by decide, ?_⟩
    intro first second firstObserved secondObserved
    rcases firstObserved with rfl | rfl <;>
      rcases secondObserved with rfl | rfl <;>
        norm_num
  constructor
  · norm_num
  · norm_num

theorem observed_ten_month_stability_does_not_establish_future_stability :
    ObservedSkyUniformityReadout.StableWithinObservedTenMonthIntervalAt
        observedUniformityWithUnseenDirectionalAndFutureVariation ∧
      ¬(ObservedSkyUniformityReadout.observedMonthAt
          observedUniformityWithUnseenDirectionalAndFutureVariation 10) ∧
        ObservedSkyUniformityReadout.seasonalToleranceKelvinValue
              observedUniformityWithUnseenDirectionalAndFutureVariation <
          abs
            (ObservedSkyUniformityReadout.temporalResidualKelvinValueAt
                observedUniformityWithUnseenDirectionalAndFutureVariation 0 -
              ObservedSkyUniformityReadout.temporalResidualKelvinValueAt
                observedUniformityWithUnseenDirectionalAndFutureVariation 10) := by
  dsimp [observedUniformityWithUnseenDirectionalAndFutureVariation,
    ObservedSkyUniformityReadout.StableWithinObservedTenMonthIntervalAt]
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro month observed
      exact ⟨Nat.zero_le month, observed⟩
    · intro first second firstObserved secondObserved
      have firstNotTen : first ≠ 10 := by omega
      have secondNotTen : second ≠ 10 := by omega
      simp [firstNotTen, secondNotTen]
  constructor
  · norm_num
  · norm_num

/- The finite readout keeps the separate source-reported calibration and
   foreground uncertainties instead of replacing measured accounting by a
   Boolean token. -/
structure ReducedAntennaTemperatureAccountingReadout where
  observingFrequencyMegacyclesPerSecondValue : Real
  totalAntennaTemperatureKelvinValue : Real
  totalCalibrationUncertaintyKelvinValue : Real
  atmosphericTemperatureKelvinValue : Real
  atmosphericUncertaintyKelvinValue : Real
  ohmicLossTemperatureKelvinValue : Real
  ohmicLossUncertaintyKelvinValue : Real
  actualGroundBacklobeTemperatureKelvinValue : Real
  groundBacklobeUpperBoundKelvinValue : Real
  combinedAntennaContributionKelvinValue : Real
  residualTemperatureKelvinValue : Real
  residualUncertaintyKelvinValue : Real

def ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  0 ≤ readout.actualGroundBacklobeTemperatureKelvinValue ∧
    readout.actualGroundBacklobeTemperatureKelvinValue <
      readout.groundBacklobeUpperBoundKelvinValue

def ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.ohmicLossTemperatureKelvinValue = (8 / 10 : Real)

def ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.groundBacklobeUpperBoundKelvinValue = (1 / 10 : Real) ∧
    readout.combinedAntennaContributionKelvinValue = (9 / 10 : Real)

def ReducedAntennaTemperatureAccountingReadout.HasConservativeRoundedAntennaAllowanceAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.ohmicLossTemperatureKelvinValue +
      readout.actualGroundBacklobeTemperatureKelvinValue <
    readout.combinedAntennaContributionKelvinValue

def ReducedAntennaTemperatureAccountingReadout.HasExactCentralAntennaForegroundSumAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.combinedAntennaContributionKelvinValue =
    readout.ohmicLossTemperatureKelvinValue +
      readout.actualGroundBacklobeTemperatureKelvinValue

def ReducedAntennaTemperatureAccountingReadout.HasReportedSourceComponentUncertaintiesAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.totalCalibrationUncertaintyKelvinValue = (3 / 10 : Real) ∧
    readout.atmosphericUncertaintyKelvinValue = (3 / 10 : Real) ∧
      readout.ohmicLossUncertaintyKelvinValue = (4 / 10 : Real)

def ReducedAntennaTemperatureAccountingReadout.HasAdditiveResidualUncertaintyBudgetAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.residualUncertaintyKelvinValue =
    readout.totalCalibrationUncertaintyKelvinValue +
      readout.atmosphericUncertaintyKelvinValue +
        readout.ohmicLossUncertaintyKelvinValue

def ReducedAntennaTemperatureAccountingReadout.HasExactCentralForegroundSubtractionAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.residualTemperatureKelvinValue =
    readout.totalAntennaTemperatureKelvinValue -
      readout.atmosphericTemperatureKelvinValue -
        readout.ohmicLossTemperatureKelvinValue -
          readout.actualGroundBacklobeTemperatureKelvinValue

def HasReportedCalibrationAndForegroundInputsAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.observingFrequencyMegacyclesPerSecondValue = (4080 : Real) ∧
    readout.totalAntennaTemperatureKelvinValue = (67 / 10 : Real) ∧
      readout.totalCalibrationUncertaintyKelvinValue = (3 / 10 : Real) ∧
        readout.atmosphericTemperatureKelvinValue = (23 / 10 : Real) ∧
          readout.atmosphericUncertaintyKelvinValue = (3 / 10 : Real) ∧
            readout.ohmicLossTemperatureKelvinValue = (8 / 10 : Real) ∧
              readout.ohmicLossUncertaintyKelvinValue = (4 / 10 : Real) ∧
                readout.groundBacklobeUpperBoundKelvinValue =
                    (1 / 10 : Real) ∧
                  readout.combinedAntennaContributionKelvinValue =
                      (9 / 10 : Real) ∧
                    readout.residualUncertaintyKelvinValue = (1 : Real) ∧
                      readout.HasActualGroundBacklobeBelowReportedBoundAt

def RealizesReportedResidualAccountingAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  readout.residualTemperatureKelvinValue =
      readout.totalAntennaTemperatureKelvinValue -
        readout.atmosphericTemperatureKelvinValue -
          readout.combinedAntennaContributionKelvinValue ∧
    readout.residualTemperatureKelvinValue = (35 / 10 : Real)

def ReducedAntennaTemperatureAccountingReadout.HasPositiveCentralResidualAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  0 < readout.residualTemperatureKelvinValue ∧
    0 < readout.residualUncertaintyKelvinValue

def ReducedAntennaTemperatureAccountingReadout.HasPositiveResidualIntervalAt
    (readout : ReducedAntennaTemperatureAccountingReadout) : Prop :=
  ∀ residualValue : Real,
    abs (residualValue - readout.residualTemperatureKelvinValue) ≤
        readout.residualUncertaintyKelvinValue →
      0 < residualValue

noncomputable def positiveCentralResidualWithOverlappingZeroUncertainty :
    ReducedAntennaTemperatureAccountingReadout where
  observingFrequencyMegacyclesPerSecondValue := 4080
  totalAntennaTemperatureKelvinValue := 67 / 10
  totalCalibrationUncertaintyKelvinValue := 3 / 10
  atmosphericTemperatureKelvinValue := 23 / 10
  atmosphericUncertaintyKelvinValue := 3 / 10
  ohmicLossTemperatureKelvinValue := 8 / 10
  ohmicLossUncertaintyKelvinValue := 4 / 10
  actualGroundBacklobeTemperatureKelvinValue := 1 / 20
  groundBacklobeUpperBoundKelvinValue := 1 / 10
  combinedAntennaContributionKelvinValue := 9 / 10
  residualTemperatureKelvinValue := 1
  residualUncertaintyKelvinValue := 2

/-- A positive central residual by itself does not establish a positive
excess if its actual uncertainty interval still includes zero. -/
theorem positive_central_residual_without_uncertainty_control_can_include_zero :
    ReducedAntennaTemperatureAccountingReadout.HasPositiveCentralResidualAt
        positiveCentralResidualWithOverlappingZeroUncertainty ∧
      ¬ReducedAntennaTemperatureAccountingReadout.HasPositiveResidualIntervalAt
        positiveCentralResidualWithOverlappingZeroUncertainty := by
  constructor
  · norm_num
      [ReducedAntennaTemperatureAccountingReadout.HasPositiveCentralResidualAt,
        positiveCentralResidualWithOverlappingZeroUncertainty]
  · intro robust
    have positiveZero := robust 0 (by
      norm_num [positiveCentralResidualWithOverlappingZeroUncertainty])
    norm_num at positiveZero

noncomputable def namedAccountingWithoutReportedResidual :
    ReducedAntennaTemperatureAccountingReadout where
  observingFrequencyMegacyclesPerSecondValue := 4080
  totalAntennaTemperatureKelvinValue := 67 / 10
  totalCalibrationUncertaintyKelvinValue := 3 / 10
  atmosphericTemperatureKelvinValue := 23 / 10
  atmosphericUncertaintyKelvinValue := 3 / 10
  ohmicLossTemperatureKelvinValue := 8 / 10
  ohmicLossUncertaintyKelvinValue := 4 / 10
  actualGroundBacklobeTemperatureKelvinValue := 1 / 20
  groundBacklobeUpperBoundKelvinValue := 1 / 10
  combinedAntennaContributionKelvinValue := 9 / 10
  residualTemperatureKelvinValue := 0
  residualUncertaintyKelvinValue := 1

noncomputable def reportedAntennaTemperatureAccounting :
    ReducedAntennaTemperatureAccountingReadout where
  observingFrequencyMegacyclesPerSecondValue := 4080
  totalAntennaTemperatureKelvinValue := 67 / 10
  totalCalibrationUncertaintyKelvinValue := 3 / 10
  atmosphericTemperatureKelvinValue := 23 / 10
  atmosphericUncertaintyKelvinValue := 3 / 10
  ohmicLossTemperatureKelvinValue := 8 / 10
  ohmicLossUncertaintyKelvinValue := 4 / 10
  actualGroundBacklobeTemperatureKelvinValue := 1 / 20
  groundBacklobeUpperBoundKelvinValue := 1 / 10
  combinedAntennaContributionKelvinValue := 9 / 10
  residualTemperatureKelvinValue := 35 / 10
  residualUncertaintyKelvinValue := 1

theorem reported_calibration_and_foregrounds_realize_measured_residual :
    HasReportedCalibrationAndForegroundInputsAt
        reportedAntennaTemperatureAccounting ∧
      RealizesReportedResidualAccountingAt
        reportedAntennaTemperatureAccounting := by
  norm_num [HasReportedCalibrationAndForegroundInputsAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    RealizesReportedResidualAccountingAt,
    reportedAntennaTemperatureAccounting]

theorem named_accounting_does_not_supply_reported_residual_value :
    HasReportedCalibrationAndForegroundInputsAt
        namedAccountingWithoutReportedResidual ∧
      ¬RealizesReportedResidualAccountingAt
        namedAccountingWithoutReportedResidual := by
  norm_num [HasReportedCalibrationAndForegroundInputsAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    RealizesReportedResidualAccountingAt,
    namedAccountingWithoutReportedResidual]

/-- A concrete `0.05 K` back-lobe realizes every strict source distinction. -/
theorem source_foreground_components_are_nonvacuously_realized :
    HasReportedCalibrationAndForegroundInputsAt
        reportedAntennaTemperatureAccounting ∧
      RealizesReportedResidualAccountingAt
          reportedAntennaTemperatureAccounting ∧
        reportedAntennaTemperatureAccounting.HasActualGroundBacklobeBelowReportedBoundAt ∧
          reportedAntennaTemperatureAccounting.HasReportedOhmicLossAt ∧
            reportedAntennaTemperatureAccounting.HasReportedRoundedAntennaAllowanceAt ∧
              reportedAntennaTemperatureAccounting.HasConservativeRoundedAntennaAllowanceAt ∧
                reportedAntennaTemperatureAccounting.HasReportedSourceComponentUncertaintiesAt ∧
                  reportedAntennaTemperatureAccounting.HasAdditiveResidualUncertaintyBudgetAt ∧
                    reportedAntennaTemperatureAccounting.actualGroundBacklobeTemperatureKelvinValue =
                      (1 / 20 : Real) := by
  norm_num [HasReportedCalibrationAndForegroundInputsAt,
    RealizesReportedResidualAccountingAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasConservativeRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedSourceComponentUncertaintiesAt,
    ReducedAntennaTemperatureAccountingReadout.HasAdditiveResidualUncertaintyBudgetAt,
    reportedAntennaTemperatureAccounting]
  rfl

noncomputable def roundedAllowanceWithSaturatedBacklobe :
    ReducedAntennaTemperatureAccountingReadout :=
  { reportedAntennaTemperatureAccounting with
    actualGroundBacklobeTemperatureKelvinValue := 1 / 10 }

/-- Treating the rounded allowance as an exact loss violates the strict bound. -/
theorem exact_rounded_foreground_sum_does_not_supply_strict_backlobe_bound :
    (roundedAllowanceWithSaturatedBacklobe.HasReportedOhmicLossAt ∧
      roundedAllowanceWithSaturatedBacklobe.HasReportedRoundedAntennaAllowanceAt ∧
        roundedAllowanceWithSaturatedBacklobe.HasExactCentralAntennaForegroundSumAt) ∧
      ¬roundedAllowanceWithSaturatedBacklobe.HasActualGroundBacklobeBelowReportedBoundAt := by
  norm_num [ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasExactCentralAntennaForegroundSumAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    roundedAllowanceWithSaturatedBacklobe,
    reportedAntennaTemperatureAccounting]

/-- The strict backlobe bound distinguishes the rounded allowance from the central sum. -/
theorem strict_backlobe_bound_does_not_make_rounded_allowance_exact :
    (reportedAntennaTemperatureAccounting.HasReportedOhmicLossAt ∧
      reportedAntennaTemperatureAccounting.HasReportedRoundedAntennaAllowanceAt ∧
        reportedAntennaTemperatureAccounting.HasActualGroundBacklobeBelowReportedBoundAt ∧
          reportedAntennaTemperatureAccounting.HasConservativeRoundedAntennaAllowanceAt) ∧
      ¬reportedAntennaTemperatureAccounting.HasExactCentralAntennaForegroundSumAt := by
  norm_num [ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    ReducedAntennaTemperatureAccountingReadout.HasConservativeRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasExactCentralAntennaForegroundSumAt,
    reportedAntennaTemperatureAccounting]

noncomputable def roundedAllowanceWithIncorrectOhmicLoss :
    ReducedAntennaTemperatureAccountingReadout :=
  { reportedAntennaTemperatureAccounting with
    ohmicLossTemperatureKelvinValue := 7 / 10 }

/-- A reported rounded allowance and valid back-lobe do not fix ohmic loss. -/
theorem rounded_allowance_does_not_supply_reported_ohmic_loss :
    (roundedAllowanceWithIncorrectOhmicLoss.HasReportedRoundedAntennaAllowanceAt ∧
      roundedAllowanceWithIncorrectOhmicLoss.HasActualGroundBacklobeBelowReportedBoundAt ∧
        roundedAllowanceWithIncorrectOhmicLoss.HasConservativeRoundedAntennaAllowanceAt) ∧
      ¬roundedAllowanceWithIncorrectOhmicLoss.HasReportedOhmicLossAt := by
  norm_num [ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    ReducedAntennaTemperatureAccountingReadout.HasConservativeRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt,
    roundedAllowanceWithIncorrectOhmicLoss,
    reportedAntennaTemperatureAccounting]

noncomputable def aggregateUncertaintyWithIncorrectComponentBreakdown :
    ReducedAntennaTemperatureAccountingReadout :=
  { reportedAntennaTemperatureAccounting with
    totalCalibrationUncertaintyKelvinValue := 2 / 10
    ohmicLossUncertaintyKelvinValue := 5 / 10 }

/-- The correct aggregate `1.0 K` does not determine the source error split. -/
theorem aggregate_uncertainty_does_not_supply_source_component_breakdown :
    (aggregateUncertaintyWithIncorrectComponentBreakdown.residualUncertaintyKelvinValue =
        (1 : Real) ∧
      aggregateUncertaintyWithIncorrectComponentBreakdown.HasAdditiveResidualUncertaintyBudgetAt) ∧
      ¬aggregateUncertaintyWithIncorrectComponentBreakdown.HasReportedSourceComponentUncertaintiesAt := by
  norm_num [ReducedAntennaTemperatureAccountingReadout.HasAdditiveResidualUncertaintyBudgetAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedSourceComponentUncertaintiesAt,
    aggregateUncertaintyWithIncorrectComponentBreakdown,
    reportedAntennaTemperatureAccounting]

noncomputable def sourceComponentUncertaintiesWithIncorrectResidualBudget :
    ReducedAntennaTemperatureAccountingReadout :=
  { reportedAntennaTemperatureAccounting with
    residualUncertaintyKelvinValue := 8 / 10 }

/-- Correct source component errors do not force an incorrectly reported budget. -/
theorem source_component_uncertainties_do_not_supply_residual_budget :
    (sourceComponentUncertaintiesWithIncorrectResidualBudget.HasReportedSourceComponentUncertaintiesAt ∧
      sourceComponentUncertaintiesWithIncorrectResidualBudget.HasReportedRoundedAntennaAllowanceAt ∧
        sourceComponentUncertaintiesWithIncorrectResidualBudget.HasActualGroundBacklobeBelowReportedBoundAt) ∧
      ¬sourceComponentUncertaintiesWithIncorrectResidualBudget.HasAdditiveResidualUncertaintyBudgetAt := by
  constructor
  · norm_num [ReducedAntennaTemperatureAccountingReadout.HasReportedSourceComponentUncertaintiesAt,
      ReducedAntennaTemperatureAccountingReadout.HasReportedRoundedAntennaAllowanceAt,
      ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
      sourceComponentUncertaintiesWithIncorrectResidualBudget,
      reportedAntennaTemperatureAccounting]
  · intro budget
    change (8 / 10 : Real) =
      (3 / 10 : Real) + (3 / 10 : Real) + (4 / 10 : Real) at budget
    norm_num at budget

/-- The reported rounded residual differs from the central-component subtraction. -/
theorem rounded_residual_is_not_exact_central_foreground_subtraction :
    (RealizesReportedResidualAccountingAt reportedAntennaTemperatureAccounting ∧
      reportedAntennaTemperatureAccounting.HasReportedOhmicLossAt ∧
        reportedAntennaTemperatureAccounting.HasActualGroundBacklobeBelowReportedBoundAt ∧
          reportedAntennaTemperatureAccounting.HasConservativeRoundedAntennaAllowanceAt) ∧
      ¬reportedAntennaTemperatureAccounting.HasExactCentralForegroundSubtractionAt := by
  norm_num [RealizesReportedResidualAccountingAt,
    ReducedAntennaTemperatureAccountingReadout.HasReportedOhmicLossAt,
    ReducedAntennaTemperatureAccountingReadout.HasActualGroundBacklobeBelowReportedBoundAt,
    ReducedAntennaTemperatureAccountingReadout.HasConservativeRoundedAntennaAllowanceAt,
    ReducedAntennaTemperatureAccountingReadout.HasExactCentralForegroundSubtractionAt,
    reportedAntennaTemperatureAccounting]

def HasReportedProofStageComparisonInputsAt
    (readout : ProofStageSpectrumFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.highFrequencyMegacyclesPerSecondValue = (4080 : Real) ∧
      readout.highFrequencyResidualKelvinValue = (35 / 10 : Real) ∧
        readout.lowFrequencyMegacyclesPerSecondValue = (404 : Real) ∧
          readout.lowFrequencyMinimumKelvinValue = (16 : Real)

noncomputable def wrongProofStageSpectrumReadout :
    ProofStageSpectrumFormulaReadout where
  highFrequencyMegacyclesPerSecondValue := 4080
  highFrequencyResidualKelvinValue := 35 / 10
  lowFrequencyMegacyclesPerSecondValue := 404
  lowFrequencyMinimumKelvinValue := 16
  maximumWavelengthPowerValue := 0

theorem named_proof_stage_spectrum_does_not_supply_reported_formula :
    HasReportedProofStageComparisonInputsAt wrongProofStageSpectrumReadout ∧
      ¬wrongProofStageSpectrumReadout.SourceFormulaAt := by
  constructor
  · norm_num [HasReportedProofStageComparisonInputsAt,
      ProofStageSpectrumFormulaReadout.FormulaDomainAt,
      wrongProofStageSpectrumReadout]
  · intro formula
    rcases formula with ⟨_domain, reported, _bound⟩
    norm_num [ProofStageSpectrumFormulaReadout.ReportedValuesAt,
      wrongProofStageSpectrumReadout] at reported

theorem total_temperature_does_not_supply_atmospheric_accounting
    (framework : HornRadiometerFramework T)
    (_total : framework.totalAntennaTemperatureMeasuredAt
      framework.totalAntennaSignal framework.totalTemperature
        framework.residualUncertainty framework.measurementRegime)
    (missing : ¬framework.atmosphericSecantLawCalculatedAt
      framework.atmosphericAndAntennaContributions
        framework.atmosphericTemperature framework.residualUncertainty
          framework.measurementRegime) :
    ¬framework.EstablishedCalibrationAndAccounting := by
  intro established
  exact missing established.2.2.1

theorem missing_companion_possibility_excludes_tentative_result
    (framework : HornRadiometerFramework T)
    (notPossible : ¬framework.companionCosmologicalExplanationPossibleAt
      framework.excessAntennaTemperature framework.measurementRegime) :
    ¬framework.TentativeCompanionExplanation := by
  intro explanation
  exact notPossible explanation.2

theorem isotropy_does_not_supply_instrumental_accounting
    (framework : HornRadiometerFramework T)
    (_isotropic : framework.residualIsotropicWithinObservationsAt
      framework.excessAntennaTemperature framework.zenithObservation
        framework.measurementRegime)
    (missing : ¬framework.backgroundSeparatedAt
      framework.totalAntennaSignal
        framework.atmosphericAndAntennaContributions
          framework.excessAntennaTemperature framework.measurementRegime) :
    ¬framework.toCalibratedResidualBackgroundContext.RouteApplicableAt
      framework.sharedBackgroundModel := by
  intro route
  have calibrated := route.2.2.1 route.2.1
  exact missing (route.2.2.2.1 route.2.1 calibrated)

theorem other_frequency_consistency_does_not_supply_proof_note_exclusion
    (framework : HornRadiometerFramework T)
    (_consistent : framework.otherFrequencyBoundsConsistentAt
      framework.excessAntennaTemperature framework.observingFrequency
        framework.measurementRegime)
    (missing : ¬framework.proofStageLowFrequencyMinimumMeasuredAt
      framework.proofStageComparisonFrequency
        framework.proofStageLowFrequencyMinimumTemperature
          framework.measurementRegime) :
    ¬framework.EstablishedProofStageSpectralExclusion := by
  intro established
  exact missing established.2.2.1

end Countermodels

end HornRadiometerFramework

end PhysicsLogic.Papers.PenziasWilson1965
