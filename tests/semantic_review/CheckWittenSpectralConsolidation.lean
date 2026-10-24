import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w uLevel uHilbert
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}
  {Level : Type uLevel}

example (level : Type) (spectrum : PairedSpectralData level) (regulator : Real) :
    RegulatedSpectralReadout := ⟨level, spectrum, regulator⟩

example : ∀ (system : PeriodicIndexData Volume Regime Energy),
    system.PositiveEnergyCancellationPrinciple :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.the_regulated_spectral_readout_derives_the_cancellation_principle

example : ∀ (system : PeriodicIndexData Volume Regime Energy),
    system.PeriodicFiniteVolumeIndexSetup ↔
      ∀ volume,
        let regime := system.periodic volume
        let readout := system.regulatedSpectralReadout regime
        0 < (system.periodicCartanGaugeReadout regime).boxLength ∧
          system.bosonsAndFermionsShareBoundaryCondition regime ∧
          system.boundaryConditionPreservesSupersymmetry regime ∧
          (system.spatialSpinBoundaryReadout regime).PeriodicSpatialSpinsAt ∧
          (∀ cutoff : Real, Set.Finite {level | readout.spectrum.pairEnergy level ≤ cutoff}) ∧
          ((system.index regime : Real) =
              ∑' label, readout.spectrum.parity label *
                Real.exp (-readout.regulator * readout.spectrum.energy label) ∧
            0 < readout.regulator ∧
            ∀ beta : Real, 0 < beta →
              Summable (fun label => Real.exp (-beta * readout.spectrum.energy label))) ∧
          (∀ level, 0 < readout.spectrum.pairEnergy level) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.the_regulated_spectral_readout_derives_the_cancellation_principle
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights

example : ∀ (data : PairedSpectralData Level) (beta : Real),
    data.HeatTraceDefinedAt beta → data.FiniteEnergySublevelsAt :=
  PhysicsLogic.Papers.WittenIndex1982.PairedSpectralData.a_convergent_heat_trace_has_finite_energy_sublevels

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (Hilbert : Type uHilbert)
    [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum Hilbert),
    (∀ volume, (operators volume).RepresentsSpectrumAt) →
      (system.PeriodicFiniteVolumeIndexSetup ↔
        ∀ volume, system.SupersymmetricFiniteVolumeSetup (system.periodic volume) ∧
          system.gradedTraceDefinesIndex (system.periodic volume)) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.represented_periodic_setup_iff_boundary_and_trace_identification

#print axioms PhysicsLogic.Papers.WittenIndex1982.PairedSpectralData.a_convergent_heat_trace_has_finite_energy_sublevels
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.represented_periodic_setup_iff_boundary_and_trace_identification

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (regime : Regime)
    (reportedBosons reportedFermions : Nat),
    (reportedBosons = (system.regulatedSpectralReadout regime).spectrum.bosonicZeros ∧
      reportedFermions = (system.regulatedSpectralReadout regime).spectrum.fermionicZeros ∧
      (system.index regime : Real) = (system.regulatedSpectralReadout regime).spectrum.supertrace
        (system.regulatedSpectralReadout regime).regulator ∧
      0 < (system.regulatedSpectralReadout regime).regulator ∧
      (system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt) ↔
    system.gradedTraceDefinesIndex regime ∧
      reportedBosons = system.zeroEnergyBosons regime ∧
      reportedFermions = system.zeroEnergyFermions regime :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.reported_count_trace_setup_iff_canonical_trace_and_matching_counts

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.reported_count_trace_setup_iff_canonical_trace_and_matching_counts
