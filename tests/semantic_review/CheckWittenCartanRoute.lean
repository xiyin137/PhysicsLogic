import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w uHilbert
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (s : PeriodicIndexData Volume Regime Energy) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter),
    s.PhysicalCartanZeroModeTraceAt n frame character ↔
      (s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
        s.PeriodicZeroModeCalculationData n → CartanFock.IsSUCartanFrame frame →
          (∀ rankIdentification : s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = n - 1,
            PeriodicModes.IsSUCartanPeriodBasis frame (s.periodBasisInSUFrame n rankIdentification)) ∧
          (s.cartanGaugeActionReadout s.periodicZeroModeTheory n).WeylCartanCovarianceAt frame character ∧
          (s.index s.calculablePeriodic : Complex) =
            LinearMap.trace Complex (CartanFock.physicalSpace frame character)
              (CartanFock.physicalGrading frame character)) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.physical_cartan_trace_iff_fermionic_trace_identification

example : ∀ (s : PeriodicIndexData Volume Regime Energy) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter),
    s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → CartanFock.IsSUCartanFrame frame →
    CartanFock.SourceStateClassification frame character → s.PhysicalCartanZeroModeTraceAt n frame character →
      (s.index s.calculablePeriodic).natAbs = n :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.actual_cartan_state_classification_derives_color_magnitude

-- The full general-N argument, not a rank-one example or a supplied index value.
example : ∀ (s : PeriodicIndexData Volume Regime Real) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter)
    (limit : Filter Volume),
    s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → CartanFock.IsSUCartanFrame frame →
    CartanFock.SourceStateClassification frame character → s.PhysicalCartanZeroModeTraceAt n frame character →
    s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    s.PeriodicSpectralGroundEnergyIdentification → s.CofinalPeriodicBoxGroundEnergyLimit limit →
      s.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧ ¬s.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_actual_cartan_states

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_actual_cartan_states
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.physical_cartan_trace_iff_fermionic_trace_identification

example : ∀ (s : PeriodicIndexData Volume Regime Real),
    s.index s.calculablePeriodic ≠ 0 → s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
      ∀ volume, (s.regulatedSpectralReadout (s.periodic volume)).spectrum.index ≠ 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_spectral_index_is_nonzero

example : ∀ (s : PeriodicIndexData Volume Regime Real),
    s.PeriodicFiniteVolumeIndexSetup → s.IndexInvariantUnderAdmissibleDeformation →
    s.EveryPeriodicVolumeConnectsToCalculation →
      ∀ volume, (s.regulatedSpectralReadout (s.periodic volume)).spectrum.index =
        s.index s.calculablePeriodic :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_spectral_index_equals_the_calculated_index

-- The full argument reaches N orthonormal physical ground states, not N labels.
example : ∀ (s : PeriodicIndexData Volume Regime Real) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter)
    (limit : Filter Volume) (Hilbert : Type uHilbert)
    [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (s.regulatedSpectralReadout (s.periodic volume)).spectrum Hilbert),
    s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeFermionicData n → CartanFock.IsSUCartanFrame frame →
    (Submodule.span Complex (Set.range (CartanFock.candidate (n - 1) character)) =
      CartanFock.physicalSpace frame character) → s.PhysicalCartanZeroModeTraceAt n frame character →
    (∀ volume, s.SupersymmetricFiniteVolumeSetup (s.periodic volume) ∧
      0 < (s.regulatedSpectralReadout (s.periodic volume)).regulator ∧
        (s.regulatedSpectralReadout (s.periodic volume)).spectrum.AllPositiveBetaTracesDefinedAt) →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    (∀ volume, (operators volume).RepresentsSpectrumAt) →
    (∀ volume, (operators volume).GroundEnergyInfimumAt (s.groundStateEnergy (s.periodic volume))) →
    s.CofinalPeriodicBoxGroundEnergyLimit limit →
      (∀ volume, ∃ states : Fin n → (operators volume).domain,
        Orthonormal Complex (fun label => (states label : Hilbert)) ∧
          (∀ label, (operators volume).operators.energyData.NonvacuousUnbrokenChargeVacuumAt
            (states label)) ∧
          s.groundStateEnergy (s.periodic volume) = 0 ∧
          (operators volume).operators.energyData.AttainedGroundEnergyAt
            (s.groundStateEnergy (s.periodic volume))) ∧
      s.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧ ¬s.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit
