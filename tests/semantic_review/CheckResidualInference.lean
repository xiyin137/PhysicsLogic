import ResidualInferenceChallenges

/- Independent signatures and explicit specifications, not human approval. -/
set_option autoImplicit false

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Papers.PenziasWilson1965
open ResidualInferenceChallenges

universe u v w x

example {Configuration : Type u} {Observer : Type v} {Readout : Type w} {Value : Type x}
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (configuration : Configuration) :
    context.RecordFiberAt observer record configuration ↔
      context.admissible configuration ∧ context.recordAt observer configuration = record := Iff.rfl

example {Configuration : Type u} {Observer : Type v} {Readout : Type w} {Value : Type x}
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (property : Value -> Prop) :
    context.RecordConstrainsValueAt observer record property ↔
      (∃ configuration, context.admissible configuration ∧ context.recordAt observer configuration = record) ∧
        ∀ configuration, (context.admissible configuration ∧ context.recordAt observer configuration = record) ->
          property (context.valueAt configuration) := Iff.rfl

example {Configuration : Type u} {Observer : Type v} {Readout : Type w} {Value : Type x}
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (value : Value) :
    context.RecordDeterminesValueAt observer record value ↔
      (∃ configuration, context.admissible configuration ∧ context.recordAt observer configuration = record) ∧
        ∀ configuration, (context.admissible configuration ∧ context.recordAt observer configuration = record) ->
          context.valueAt configuration = value := Iff.rfl

example (width : Real) (estimate : ResidualRecord.Estimate) :
    (ResidualRecord.recordAccess width).admissible estimate ↔ abs estimate.errorKelvin <= width := Iff.rfl

example (width : Real) (estimate : ResidualRecord.Estimate) :
    (ResidualRecord.recordAccess width).recordAt () estimate = estimate.residualKelvin + estimate.errorKelvin := rfl

example (width : Real) (estimate : ResidualRecord.Estimate) :
    (ResidualRecord.recordAccess width).valueAt estimate = estimate.residualKelvin := rfl

example (center width : Real) (property : Real -> Prop) :
    (ResidualRecord.recordAccess width).RecordConstrainsValueAt () center property ↔
      0 <= width ∧ ∀ residual, abs (residual - center) <= width -> property residual :=
  ResidualRecord.record_constraint_iff_interval center width property

example (center width : Real) (nonnegative : 0 <= width) (resolved : width < center) :
    (ResidualRecord.recordAccess width).RecordConstrainsValueAt () center (fun value => 0 < value) :=
  ResidualRecord.a_resolved_record_constrains_positive_residual center width nonnegative resolved

example :
    (ResidualRecord.recordAccess 1).RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) ∧
      ¬∃ value, (ResidualRecord.recordAccess 1).RecordDeterminesValueAt () (7 / 2) value :=
  ResidualRecord.the_reported_positive_interval_does_not_determine_exact_temperature

example : ∀ center : Real, (ResidualRecord.recordAccess 0).RecordDeterminesValueAt () center center :=
  zero_error_width_determines_the_recorded_value

example :
    (ResidualRecord.recordAccess 1).RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) ∧
      (ResidualRecord.recordAccess 1).recordAt () ⟨-1, 9 / 2⟩ = 7 / 2 ∧
        ¬(ResidualRecord.recordAccess 1).RecordFiberAt () (7 / 2) ⟨-1, 9 / 2⟩ ∧
          ¬0 < (ResidualRecord.Estimate.mk (-1) (9 / 2)).residualKelvin :=
  a_matching_readout_does_not_supply_its_error_budget

example (width bound : Real) (components : UncertainComponents) :
    (boundedOrigin width bound).admissible components ↔
      abs components.errorKelvin <= width ∧ 0 <= components.cosmologicalKelvin ∧
        0 <= components.otherKelvin ∧ components.otherKelvin <= bound := Iff.rfl

example (width bound : Real) (components : UncertainComponents) :
    (boundedOrigin width bound).recordAt () components =
      components.cosmologicalKelvin + components.otherKelvin + components.errorKelvin := rfl

example (width bound : Real) (components : UncertainComponents) :
    (boundedOrigin width bound).valueAt components = components.cosmologicalKelvin := rfl

example : ∀ center width bound : Real, 0 <= width -> 0 <= bound -> bound + width < center ->
    (boundedOrigin width bound).RecordConstrainsValueAt () center (fun value => 0 < value) :=
  an_other_contribution_bound_and_error_budget_force_a_positive_remainder

example : (5 / 2 : Real) < 7 / 2 ∧
    (boundedOrigin 1 (5 / 2)).RecordFiberAt () (7 / 2) ⟨0, 5 / 2, 1⟩ ∧
      ¬(boundedOrigin 1 (5 / 2)).RecordConstrainsValueAt () (7 / 2) (fun value => 0 < value) :=
  the_sum_bound_must_be_strict_even_when_the_other_bound_is_below_the_readout

example (readout : ForegroundErrors.Readout) : readout.centralSubtraction =
    readout.totalCenter - readout.atmosphereCenter - readout.ohmicCenter - readout.backlobe := rfl

example (readout : ForegroundErrors.Readout) (errors : ForegroundErrors.Offsets) :
    readout.actualSubtraction errors =
      (readout.totalCenter + errors.total) - (readout.atmosphereCenter + errors.atmosphere) -
        (readout.ohmicCenter + errors.ohmic + readout.backlobe) := rfl

example (readout : ForegroundErrors.Readout) (errors : ForegroundErrors.Offsets) :
    readout.ComponentErrorsBounded errors ↔
      abs errors.total <= readout.totalBound ∧ abs errors.atmosphere <= readout.atmosphereBound ∧
        abs errors.ohmic <= readout.ohmicBound := Iff.rfl

example (readout : ForegroundErrors.Readout) (center : Real) (errors : ForegroundErrors.Offsets) :
    readout.toResidualEstimate center errors =
      ⟨(readout.totalCenter + errors.total) - (readout.atmosphereCenter + errors.atmosphere) -
          (readout.ohmicCenter + errors.ohmic + readout.backlobe),
        center - ((readout.totalCenter + errors.total) - (readout.atmosphereCenter + errors.atmosphere) -
          (readout.ohmicCenter + errors.ohmic + readout.backlobe))⟩ := rfl

example : ForegroundErrors.sourceCentralReadout =
    ⟨67 / 10, 23 / 10, 8 / 10, 1 / 20, 3 / 10, 3 / 10, 4 / 10⟩ := rfl

example : ∀ (readout : ForegroundErrors.Readout) (center width : Real),
    0 <= readout.totalBound -> 0 <= readout.atmosphereBound -> 0 <= readout.ohmicBound ->
      ((∀ errors, readout.ComponentErrorsBounded errors ->
        (ResidualRecord.recordAccess width).RecordFiberAt () center
          (readout.toResidualEstimate center errors)) ↔
      readout.totalBound + readout.atmosphereBound + readout.ohmicBound +
        abs (readout.centralSubtraction - center) <= width) :=
  ForegroundErrors.component_box_fits_residual_record_iff

example : ∀ width : Real,
    (∀ errors, ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded errors ->
      (ResidualRecord.recordAccess width).RecordFiberAt () (7 / 2)
        (ForegroundErrors.sourceCentralReadout.toResidualEstimate (7 / 2) errors)) ↔
      21 / 20 <= width := source_component_box_at_reported_center_has_exact_budget

example : ∀ errors : ForegroundErrors.Offsets,
    ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded errors ->
      0 < ForegroundErrors.sourceCentralReadout.actualSubtraction errors :=
  bounded_source_components_still_give_positive_actual_subtraction

example : ∀ (spectrum : RadioSourceSpectrum) (readout : ProofStageSpectrumFormulaReadout),
    readout.FormulaDomainAt -> readout.NoSteeperThanWavelengthPowerAt ->
    spectrum.SteeperThanReadoutBound readout -> ¬spectrum.AccountsForWholeResidual readout :=
  RadioSourceSpectrum.a_steeper_spectrum_cannot_account_for_the_whole_residual

example : spectralReadout = ⟨2, 2, 1, 2, 0⟩ := rfl
example : boundarySpectrum = ⟨2, 2⟩ := rfl
example : partialSpectrum = ⟨1 / 4, 1⟩ := rfl

example : spectralReadout.FormulaDomainAt ∧ spectralReadout.NoSteeperThanWavelengthPowerAt ∧
    Real.rpow (spectralReadout.highFrequencyMegacyclesPerSecondValue /
      spectralReadout.lowFrequencyMegacyclesPerSecondValue) spectralReadout.maximumWavelengthPowerValue =
        boundarySpectrum.lowFrequencyKelvin / boundarySpectrum.highFrequencyKelvin ∧
    boundarySpectrum.AccountsForWholeResidual spectralReadout ∧
      ¬boundarySpectrum.SteeperThanReadoutBound spectralReadout :=
  equality_at_the_spectral_bound_does_not_exclude_a_whole_explanation

example : spectralReadout.FormulaDomainAt ∧ spectralReadout.NoSteeperThanWavelengthPowerAt ∧
    partialSpectrum.SteeperThanReadoutBound spectralReadout ∧
    partialSpectrum.highFrequencyKelvin < spectralReadout.highFrequencyResidualKelvinValue ∧
    0 <= partialSpectrum.lowFrequencyKelvin ∧
    partialSpectrum.lowFrequencyKelvin <= spectralReadout.lowFrequencyMinimumKelvinValue ∧
      ¬partialSpectrum.AccountsForWholeResidual spectralReadout :=
  a_steep_partial_contribution_survives_the_whole_explanation_test

example {T : PenziasWilsonTypes} (framework : HornRadiometerFramework T)
    (background : T.Background) (regime : T.Regime) :
    framework.knownRadioSourceSpectrumExcludedAt background regime ↔
      background = framework.excessAntennaTemperature ∧ regime = framework.measurementRegime ∧
      ∀ candidate, framework.knownRadioSourceCandidateAt candidate regime ->
        ¬(framework.radioSourceSpectrumAt candidate regime).AccountsForWholeResidual
          framework.proofStageSpectrumFormulaReadout := Iff.rfl

example {T : PenziasWilsonTypes} (framework : HornRadiometerFramework T)
    (index : T.SpectralIndex) (regime : T.Regime) :
    framework.knownRadioSourceSpectraSteeperThanBoundAt index regime ↔
      (∃ candidate, framework.knownRadioSourceCandidateAt candidate regime) ∧
      ∀ candidate, framework.knownRadioSourceCandidateAt candidate regime ->
        (framework.radioSourceSpectrumAt candidate regime).SteeperThanReadoutBound
          { framework.proofStageSpectrumFormulaReadout with
            maximumWavelengthPowerValue := framework.spectralIndexPowerValueAt index } := Iff.rfl

/-- The calculation supplies observations, the numerical bound and source
spectra, not the exclusion which the production theorem must derive. -/
example {T : PenziasWilsonTypes} (framework : HornRadiometerFramework T) :
    framework.ProofStageSpectralExclusionCalculation ↔
      (framework.backgroundDetectedAt framework.excessAntennaTemperature framework.measurementRegime ->
        framework.otherFrequencyBoundsConsistentAt framework.excessAntennaTemperature
          framework.observingFrequency framework.measurementRegime ∧
        framework.proofStageLowFrequencyMinimumMeasuredAt framework.proofStageComparisonFrequency
          framework.proofStageLowFrequencyMinimumTemperature framework.measurementRegime ∧
        framework.ProofStageSpectrumFormulaAt ∧
        framework.proofStageAverageSpectrumBoundCalculatedAt framework.excessAntennaTemperature
          framework.observingFrequency framework.residualTemperature framework.proofStageComparisonFrequency
          framework.proofStageLowFrequencyMinimumTemperature framework.proofStageMaximumSpectralIndex
          framework.measurementRegime ∧
        framework.knownRadioSourceSpectraSteeperThanBoundAt framework.proofStageMaximumSpectralIndex
          framework.measurementRegime) := Iff.rfl
