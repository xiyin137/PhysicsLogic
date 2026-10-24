import PhysicsLogic.Papers.WittenIndex1982

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982
universe u v w uLevel uHilbert

example : ∀ {Level : Type uLevel} (d : PairedSpectralData Level) (beta : Real),
    d.HeatTraceDefinedAt beta → ∀ reported : Int,
      ((reported : Real) = d.supertrace beta ↔ reported = d.index) :=
  PhysicsLogic.Papers.WittenIndex1982.PairedSpectralData.a_convergent_trace_identifies_exactly_the_canonical_index

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (regime : Regime),
    s.gradedTraceDefinesIndex regime ↔
      0 < (s.regulatedSpectralReadout regime).regulator ∧
        (s.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (regime : Regime) (reported : Int),
    ((reported : Real) = (s.regulatedSpectralReadout regime).spectrum.supertrace
        (s.regulatedSpectralReadout regime).regulator ∧
      0 < (s.regulatedSpectralReadout regime).regulator ∧
      (s.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt) ↔
      s.gradedTraceDefinesIndex regime ∧ reported = s.index regime :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.reported_index_trace_setup_iff_canonical_trace_and_matching_index

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (Hilbert : Type uHilbert)
    [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (s.regulatedSpectralReadout (s.periodic volume)).spectrum Hilbert),
    (∀ volume, (operators volume).RepresentsSpectrumAt) →
      (s.PeriodicFiniteVolumeIndexSetup ↔
        ∀ volume, s.SupersymmetricFiniteVolumeSetup (s.periodic volume) ∧
          0 < (s.regulatedSpectralReadout (s.periodic volume)).regulator ∧
            (s.regulatedSpectralReadout (s.periodic volume)).spectrum.AllPositiveBetaTracesDefinedAt) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.represented_periodic_setup_iff_boundary_and_convergent_heat_weights

-- A nonempty finite spectrum fixes the admitted report. Agreement is not
-- an optional convention, and normalized thermal parity is not substituted.
example : (1 : Real) = SpectralTraceCountermodels.oneVacuumAndOnePair.supertrace (Real.log 2) ∧
    ¬(2 : Real) = SpectralTraceCountermodels.oneVacuumAndOnePair.supertrace (Real.log 2) := by
  have exactTrace :=
    SpectralTraceCountermodels.a_normalized_thermal_parity_expectation_is_not_the_regulated_index.1
  constructor
  · exact exactTrace.symm
  · rw [exactTrace]
    norm_num
