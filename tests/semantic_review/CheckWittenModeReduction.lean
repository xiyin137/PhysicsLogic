import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (s : PeriodicIndexData Volume Regime Energy), s.PeriodicWeakCouplingReduction ↔
    (s.SupersymmetricFiniteVolumeSetup s.calculablePeriodic ∧
      (0 < (s.periodicModeSpectrum s.calculablePeriodic).squaredCoupling ∧
        0 < (s.periodicModeSpectrum s.calculablePeriodic).relativeTolerance ∧
        (s.periodicModeSpectrum s.calculablePeriodic).relativeTolerance < 1 ∧
        (s.periodicModeSpectrum s.calculablePeriodic).squaredCoupling ≤
          (s.periodicModeSpectrum s.calculablePeriodic).relativeTolerance) ∧
      s.flatConnectionsAreCommutingCartanConstants s.calculablePeriodic ∧
      (0 < (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength ∧
        (s.periodicModeSpectrum s.calculablePeriodic).discarded.Nonempty ∧
        ∀ state ∈ (s.periodicModeSpectrum s.calculablePeriodic).discarded,
          state.wave ≠ 0 ∧ 2 * Real.pi / (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength ≤ state.energy) ∧
      (0 < (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength ∧
        (s.periodicModeSpectrum s.calculablePeriodic).periodBasis.det ≠ 0 ∧
        ∀ wave, (s.periodicModeSpectrum s.calculablePeriodic).cartanEnergy wave =
          PeriodicModes.printedCartanEnergy (s.periodicModeSpectrum s.calculablePeriodic).periodBasis
            (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength
            (s.periodicModeSpectrum s.calculablePeriodic).squaredCoupling wave) ∧
      s.lowEnergyTheoryIsZeroModeQuantization s.calculablePeriodic s.periodicZeroModeTheory ∧
        (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength =
          (s.periodicCartanGaugeReadout s.periodicZeroModeTheory).boxLength ∧
        (s.periodicModeSpectrum s.calculablePeriodic).cartanEnergy =
          (s.periodicModeSpectrum s.periodicZeroModeTheory).cartanEnergy) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_reduction_iff_explicit_mode_and_box_conditions

example : ∀ (s : PeriodicIndexData Volume Regime Energy), s.PeriodicWeakCouplingReduction →
    ∀ cutoff : Real, 0 ≤ cutoff →
      (s.periodicModeSpectrum s.calculablePeriodic).relativeTolerance * cutoff < 2 * Real.pi →
      ∀ wave : PeriodicModes.CartanWave (s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory),
        PeriodicModes.cartanLevel (s.periodicModeSpectrum s.calculablePeriodic).periodBasis wave ≤ cutoff →
        ∀ state ∈ (s.periodicModeSpectrum s.calculablePeriodic).discarded,
          (s.periodicModeSpectrum s.calculablePeriodic).cartanEnergy wave < state.energy :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_reduction_separates_a_bounded_cartan_window
