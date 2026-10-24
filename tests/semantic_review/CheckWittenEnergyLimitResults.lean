import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe u v
variable {V : Type u} {R : Type v}

example : ∀ {L : Type} (spectrum : PairedSpectralData L), spectrum.index ≠ 0 →
    ∃ label : spectrum.Label, spectrum.energy label = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PairedSpectralData.a_nonzero_index_supplies_a_zero_energy_label

example : ∀ {L : Type} (spectrum : PairedSpectralData L),
    (∀ level, 0 ≤ spectrum.pairEnergy level) → spectrum.index ≠ 0 →
      IsLeast (Set.range spectrum.energy) 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PairedSpectralData.nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum

example : ∀ (s : PeriodicIndexData V R Real),
    s.PeriodicSpectralGroundEnergyIdentification ↔
      ∀ v, let r := s.periodic v
        let spectrum := (s.regulatedSpectralReadout r).spectrum
        (∀ label : spectrum.Label, s.groundStateEnergy r ≤ spectrum.energy label) ∧
        (∀ lower : Real, (∀ label : spectrum.Label, lower ≤ spectrum.energy label) →
          lower ≤ s.groundStateEnergy r) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.spectral_ground_energy_identification_iff_explicit_bounds

example : ∀ (s : PeriodicIndexData V R Real), s.index s.calculablePeriodic ≠ 0 →
    s.PeriodicFiniteVolumeIndexSetup → s.IndexInvariantUnderAdmissibleDeformation →
    s.EveryPeriodicVolumeConnectsToCalculation → s.PeriodicSpectralGroundEnergyIdentification →
      ∀ v, s.groundStateEnergy (s.periodic v) = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_ground_energy_from_nonzero_index_and_identified_spectrum

open SpectralTraceCountermodels

example : oneVacuumAndOnePair.PositivePairsAt ∧ onePairWithoutVacuum.PositivePairsAt ∧
    oneVacuumAndOnePair.index = 1 ∧ onePairWithoutVacuum.index = 0 ∧
    (∀ beta : Real, 0 < beta → onePairWithoutVacuum.HeatTraceDefinedAt beta) ∧
    IsLeast (Set.range onePairWithoutVacuum.energy) 1 ∧ ¬IsGLB (Set.range oneVacuumAndOnePair.energy) 1 :=
  PhysicsLogic.Papers.WittenIndex1982.SpectralTraceCountermodels.a_nonzero_index_of_another_spectrum_does_not_fix_ground_energy

example : ∀ (s : PeriodicIndexData V R Real) (volume : V → Real) (limit : Filter V),
    s.CofinalNormalizedPeriodicGroundEnergyLimit volume limit ↔
      (s.zeroEnergy = 0 ∧ limit.NeBot ∧
        (∀ v, volume v = (s.periodicCartanGaugeReadout (s.periodic v)).boxLength ^ 3) ∧
        (∀ v, 0 < volume v) ∧
        (∀ bound : Real, ∀ᶠ v in limit, bound ≤ volume v) ∧
          ∀ epsilon : Real, 0 < epsilon → ∀ᶠ v in limit,
            |s.groundStateEnergy (s.periodic v) -
              s.infiniteVolumeGroundStateEnergyFor .periodic| < epsilon) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.cofinal_periodic_energy_limit_iff_explicit_eventual_bounds

example : ∀ (s : PeriodicIndexData V R Real) (volume : V → Real) (limit : Filter V),
    s.CofinalNormalizedPeriodicGroundEnergyLimit volume limit → s.PeriodicZeroEnergyLimitPrinciple :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle

example : ∀ (s : PeriodicIndexData V R Real), s.PeriodicFiniteVolumeIndexSetup →
    ∀ v, 0 < s.periodicSpatialVolume v :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_setup_derives_positive_box_volumes

example : ∀ (s : PeriodicIndexData V R Real), s.PeriodicFiniteVolumeIndexSetup →
    ∀ (volume : V → Real) (limit : Filter V),
      (s.CofinalNormalizedPeriodicGroundEnergyLimit volume limit ↔
        volume = s.periodicSpatialVolume ∧ s.CofinalPeriodicBoxGroundEnergyLimit limit) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.matched_energy_limit_iff_canonical_box_limit

example : ∀ (s : PeriodicIndexData V R Real) (limit : Filter V),
    s.CofinalPeriodicBoxGroundEnergyLimit limit ↔
      (s.zeroEnergy = 0 ∧ limit.NeBot ∧
        (∀ bound : Real, ∀ᶠ v in limit,
          bound ≤ (s.periodicCartanGaugeReadout (s.periodic v)).boxLength ^ 3) ∧
        ∀ epsilon : Real, 0 < epsilon → ∀ᶠ v in limit,
          |s.groundStateEnergy (s.periodic v) - s.infiniteVolumeGroundStateEnergyFor .periodic| < epsilon) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.canonical_box_limit_iff_explicit_eventual_bounds

-- All eleven physical inputs survive in the complete SU(N) conclusion.
example : ∀ (s : PeriodicIndexData V R Real) (n : Nat) (volume : V → Real) (limit : Filter V),
    s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → s.PeriodicZeroModeIndexEvaluation →
    s.PositiveEnergyCancellationPrinciple → s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    s.ZeroEnergyStateSetsGroundStateEnergy →
    s.CofinalNormalizedPeriodicGroundEnergyLimit volume limit →
      s.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧ ¬s.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit

example : (∀ n, 0 < IndexSystem.ThermodynamicCountermodels.spatialVolume n) ∧
    Filter.Tendsto IndexSystem.ThermodynamicCountermodels.spatialVolume Filter.atTop Filter.atTop :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.ThermodynamicCountermodels.the_actual_volume_family_is_positive_and_cofinal

open IndexSystem.ThermodynamicCountermodels

example : (∀ n, (fixedUnitBox n).RealizesPeriodicGaugeIdentification ∧
      0 < (fixedUnitBox n).spatialVolume) ∧
    (∀ n, 0 < spatialVolume n) ∧ Filter.Tendsto spatialVolume Filter.atTop Filter.atTop ∧
    ¬Filter.Tendsto (fun n => (fixedUnitBox n).spatialVolume) Filter.atTop Filter.atTop ∧
    spatialVolume ≠ (fun n => (fixedUnitBox n).spatialVolume) :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.ThermodynamicCountermodels.growing_labels_do_not_make_a_fixed_box_cofinal

example : (∀ n, 0 < IndexSystem.ThermodynamicCountermodels.energyAt (some n)) ∧
    Filter.Tendsto (fun n => IndexSystem.ThermodynamicCountermodels.energyAt (some n))
      Filter.atTop (nhds (IndexSystem.ThermodynamicCountermodels.energyAt none)) :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.ThermodynamicCountermodels.every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero

example : IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.ThermodynamicTransferSetupAt true ∧
    IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.DirectInfinitePropertyAt false ∧
      ¬IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.DirectInfinitePropertyAt true ∧
        ¬IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.UniformPropertyTransferBridge :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.ThermodynamicCountermodels.finite_volume_breaking_can_be_restored_at_infinite_volume

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit
#print axioms PhysicsLogic.Papers.WittenIndex1982.IndexSystem.ThermodynamicCountermodels.finite_volume_breaking_can_be_restored_at_infinite_volume
