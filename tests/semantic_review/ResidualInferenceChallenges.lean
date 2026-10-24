import PhysicsLogic.Papers.PenziasWilson1965

/-! Diagnostic controls of record inference, not additional observations or
cosmological models. Penzias-Wilson 1965 p. 420 reports the residual interval
and offers a possible explanation; p. 421 adds a separate spectral argument.
The bounded-error interpretation below supplies no probability or confidence
level. Its error budget and bounds on unassigned contributions are explicit. -/

set_option autoImplicit false

noncomputable section
namespace ResidualInferenceChallenges

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Papers.PenziasWilson1965

theorem zero_error_width_determines_the_recorded_value (center : Real) :
    (ResidualRecord.recordAccess 0).RecordDeterminesValueAt () center center := by
  apply ((ResidualRecord.recordAccess 0).record_determination_iff_equality_constraint () center center).mpr
  apply (ResidualRecord.record_constraint_iff_interval center 0 _).mpr
  refine ⟨le_refl 0, ?_⟩
  intro residual bounded
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bounded (abs_nonneg _)))

theorem a_matching_readout_does_not_supply_its_error_budget :
    (ResidualRecord.recordAccess 1).RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) ∧
      (ResidualRecord.recordAccess 1).recordAt () ⟨-1, 9 / 2⟩ = 7 / 2 ∧
        ¬(ResidualRecord.recordAccess 1).RecordFiberAt () (7 / 2) ⟨-1, 9 / 2⟩ ∧
          ¬0 < (ResidualRecord.Estimate.mk (-1) (9 / 2)).residualKelvin := by
  refine ⟨ResidualRecord.a_resolved_record_constrains_positive_residual (7 / 2) 1
    (by norm_num) (by norm_num), ?_⟩
  norm_num [ResidualRecord.recordAccess, RecordAccessContext.RecordFiberAt]

structure UncertainComponents where
  cosmologicalKelvin : Real
  otherKelvin : Real
  errorKelvin : Real

def UncertainComponents.toResidualEstimate (components : UncertainComponents) : ResidualRecord.Estimate :=
  ⟨components.cosmologicalKelvin + components.otherKelvin, components.errorKelvin⟩

/-- This is a conditional origin model, not a bound established by the paper.
The unknown contribution is not the already-subtracted atmosphere or antenna. -/
def boundedOrigin (uncertainty otherBound : Real) : RecordAccessContext UncertainComponents Unit Real Real where
  admissible := fun components =>
    (ResidualRecord.recordAccess uncertainty).admissible components.toResidualEstimate ∧
      0 <= components.cosmologicalKelvin ∧ 0 <= components.otherKelvin ∧
        components.otherKelvin <= otherBound
  recordAt := fun observer components =>
    (ResidualRecord.recordAccess uncertainty).recordAt observer components.toResidualEstimate
  valueAt := UncertainComponents.cosmologicalKelvin

theorem an_other_contribution_bound_and_error_budget_force_a_positive_remainder
    (center uncertainty otherBound : Real)
    (nonnegativeError : 0 <= uncertainty) (nonnegativeOther : 0 <= otherBound)
    (resolved : otherBound + uncertainty < center) :
    (boundedOrigin uncertainty otherBound).RecordConstrainsValueAt () center (fun value => 0 < value) := by
  have centerPositive : 0 < center := by linarith
  constructor
  · refine ⟨⟨center, 0, 0⟩, ?_, ?_⟩
    · change abs (0 : Real) <= uncertainty ∧ 0 <= center ∧ 0 <= (0 : Real) ∧ 0 <= otherBound
      exact ⟨by simpa using nonnegativeError, le_of_lt centerPositive, le_refl 0, nonnegativeOther⟩
    · change center + 0 + 0 = center
      ring
  · intro components compatible
    have errorBound : abs components.errorKelvin <= uncertainty := compatible.1.1
    have otherBounded : components.otherKelvin <= otherBound := compatible.1.2.2.2
    have reading : components.cosmologicalKelvin + components.otherKelvin + components.errorKelvin = center := compatible.2
    change 0 < components.cosmologicalKelvin
    have upper := (abs_le.mp errorBound).2
    linarith

theorem the_sum_bound_must_be_strict_even_when_the_other_bound_is_below_the_readout :
    (5 / 2 : Real) < 7 / 2 ∧
      (boundedOrigin 1 (5 / 2)).RecordFiberAt () (7 / 2) ⟨0, 5 / 2, 1⟩ ∧
        ¬(boundedOrigin 1 (5 / 2)).RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) := by
  have compatible : (boundedOrigin 1 (5 / 2)).RecordFiberAt () (7 / 2) ⟨0, 5 / 2, 1⟩ := by
    norm_num [RecordAccessContext.RecordFiberAt, boundedOrigin,
      UncertainComponents.toResidualEstimate, ResidualRecord.recordAccess]
  refine ⟨by norm_num, compatible, ?_⟩
  intro constrained
  have positive := (boundedOrigin 1 (5 / 2)).record_constraint_holds_on_compatible_configuration
    () (7 / 2) (fun value => 0 < value) constrained ⟨0, 5 / 2, 1⟩ compatible
  norm_num [boundedOrigin] at positive

/-- The 0.05K backlobe is a diagnostic choice, not a measured value from the
paper. With that choice the component center is 3.55K, not the reported 3.5K.
The result concerns the full simultaneous error box, not confidence coverage. -/
theorem source_component_box_at_reported_center_has_exact_budget (width : Real) :
    (∀ errors, ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded errors ->
      (ResidualRecord.recordAccess width).RecordFiberAt () (7 / 2)
        (ForegroundErrors.sourceCentralReadout.toResidualEstimate (7 / 2) errors)) ↔
      21 / 20 <= width := by
  have exactBudget := ForegroundErrors.component_box_fits_residual_record_iff
    ForegroundErrors.sourceCentralReadout (7 / 2) width
    (by norm_num [ForegroundErrors.sourceCentralReadout])
    (by norm_num [ForegroundErrors.sourceCentralReadout])
    (by norm_num [ForegroundErrors.sourceCentralReadout])
  norm_num [ForegroundErrors.sourceCentralReadout, ForegroundErrors.Readout.centralSubtraction] at exactBudget
  change _ ↔ (1 : Real) + 1 / 20 <= width at exactBudget
  norm_num at exactBudget
  convert exactBudget using 1 <;> norm_num [ForegroundErrors.sourceCentralReadout]

theorem bounded_source_components_still_give_positive_actual_subtraction
    (errors : ForegroundErrors.Offsets)
    (bounded : ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded errors) :
    0 < ForegroundErrors.sourceCentralReadout.actualSubtraction errors := by
  have compatible := ForegroundErrors.bounded_components_give_a_recentered_residual_record
    ForegroundErrors.sourceCentralReadout (7 / 2) (21 / 20) errors bounded
    (by
      norm_num [ForegroundErrors.sourceCentralReadout, ForegroundErrors.Readout.centralSubtraction]
      change (1 : Real) + 1 / 20 <= 21 / 20
      norm_num)
  have constrained := ResidualRecord.a_resolved_record_constrains_positive_residual
    (7 / 2) (21 / 20) (by norm_num) (by norm_num)
  exact (ResidualRecord.recordAccess (21 / 20)).record_constraint_holds_on_compatible_configuration
    () (7 / 2) (fun value => 0 < value) constrained
    (ForegroundErrors.sourceCentralReadout.toResidualEstimate (7 / 2) errors) compatible

/-- Exact diagnostic endpoints, not the paper's observed values or a fitted spectrum. -/
def spectralReadout : ProofStageSpectrumFormulaReadout := ⟨2, 2, 1, 2, 0⟩

def boundarySpectrum : RadioSourceSpectrum := ⟨2, 2⟩

def partialSpectrum : RadioSourceSpectrum := ⟨1 / 4, 1⟩

theorem equality_at_the_spectral_bound_does_not_exclude_a_whole_explanation :
    spectralReadout.FormulaDomainAt ∧ spectralReadout.NoSteeperThanWavelengthPowerAt ∧
      Real.rpow (spectralReadout.highFrequencyMegacyclesPerSecondValue /
        spectralReadout.lowFrequencyMegacyclesPerSecondValue) spectralReadout.maximumWavelengthPowerValue =
          boundarySpectrum.lowFrequencyKelvin / boundarySpectrum.highFrequencyKelvin ∧
      boundarySpectrum.AccountsForWholeResidual spectralReadout ∧
        ¬boundarySpectrum.SteeperThanReadoutBound spectralReadout := by
  norm_num [spectralReadout, boundarySpectrum, ProofStageSpectrumFormulaReadout.FormulaDomainAt,
    ProofStageSpectrumFormulaReadout.NoSteeperThanWavelengthPowerAt,
    RadioSourceSpectrum.AccountsForWholeResidual, RadioSourceSpectrum.SteeperThanReadoutBound]

theorem a_steep_partial_contribution_survives_the_whole_explanation_test :
    spectralReadout.FormulaDomainAt ∧ spectralReadout.NoSteeperThanWavelengthPowerAt ∧
      partialSpectrum.SteeperThanReadoutBound spectralReadout ∧
      partialSpectrum.highFrequencyKelvin < spectralReadout.highFrequencyResidualKelvinValue ∧
      0 <= partialSpectrum.lowFrequencyKelvin ∧
      partialSpectrum.lowFrequencyKelvin <= spectralReadout.lowFrequencyMinimumKelvinValue ∧
        ¬partialSpectrum.AccountsForWholeResidual spectralReadout := by
  have domain : spectralReadout.FormulaDomainAt := by
    norm_num [spectralReadout, ProofStageSpectrumFormulaReadout.FormulaDomainAt]
  have bound : spectralReadout.NoSteeperThanWavelengthPowerAt := by
    norm_num [spectralReadout, ProofStageSpectrumFormulaReadout.NoSteeperThanWavelengthPowerAt]
  have steeper : partialSpectrum.SteeperThanReadoutBound spectralReadout := by
    norm_num [spectralReadout, partialSpectrum, RadioSourceSpectrum.SteeperThanReadoutBound]
  refine ⟨domain, bound, steeper, ?_, ?_, ?_,
    RadioSourceSpectrum.a_steeper_spectrum_cannot_account_for_the_whole_residual
      partialSpectrum spectralReadout domain bound steeper⟩ <;>
    norm_num [spectralReadout, partialSpectrum]

end ResidualInferenceChallenges
end
