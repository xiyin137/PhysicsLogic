import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe u v w
variable {V : Type u} {R : Type v} {E : Type w}

-- Natural subtraction is totalized, but the physical SU(N) scope is not.
example (s : PeriodicIndexData V R E) : s.suRank 0 = 0 := rfl
example (s : PeriodicIndexData V R E) : 0 = s.suRank 0 ∧ ¬(0 + 1 = (0 : Nat)) := by
  simp [PeriodicIndexData.suRank]
example (s : PeriodicIndexData V R E) : ¬s.PureN1SUTheory 0 ∧ ¬s.PureN1SUTheory 1 := by
  simp [PeriodicIndexData.PureN1SUTheory]

example : ∀ (s : PeriodicIndexData V R E) (n rank : Nat), 0 < n →
    (rank + 1 = n ↔ rank = s.suRank n) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.source_rank_equation_fixes_any_rank_readout

example : ∀ (s : PeriodicIndexData V R E) (n : Nat), s.PureN1SUTheory n →
    s.suRank n + 1 = n :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.pure_su_scope_derives_the_source_rank_relation

example : ∀ (s : PeriodicIndexData V R E) (n : Nat) (reported : InvariantPairTower),
    (reported.RealizesCartanPairPowers (s.suRank n) ↔
      reported.stateCount = (s.invariantPairTower n).stateCount) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.source_count_equation_fixes_any_tower_readout

example : ∀ (s : PeriodicIndexData V R E) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter),
    CartanFock.SourceStateClassification frame character →
      Module.finrank Complex (CartanFock.physicalSpace frame character) =
        (s.invariantPairTower n).stateCount :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.classified_physical_dimension_agrees_with_the_candidate_count

-- Totalizing labels at N=0 does not admit a physical SU(0) theory.
example (s : PeriodicIndexData V R E) : (s.invariantPairTower 0).stateCount = 1 := by
  simp [PeriodicIndexData.invariantPairTower, PeriodicIndexData.suRank]

-- A shortened reported tower cannot be substituted for the two SU(2) labels.
example (s : PeriodicIndexData V R E) :
    ¬(InvariantPairTower.mk 1).RealizesCartanPairPowers (s.suRank 2) := by
  simp [InvariantPairTower.RealizesCartanPairPowers, PeriodicIndexData.suRank]

example : ∀ (s : PeriodicIndexData V R E) (n : Nat), s.PureN1SUTheory n →
    s.PeriodicWeakCouplingReduction →
    (s.PeriodicZeroModeCalculationData n ↔
      (s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = n - 1 ∧
        (s.pseudoInvariantMultiplet n).RealizesVConstruction (n - 1) ∧
          s.weylVacuumRepresentationHasUnresolvedSign s.periodicZeroModeTheory ∧
            CartanFock.SourceOperatorAlgebra (n - 1))) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_zero_mode_data_iff_remaining_source_inputs

example : ∀ (s : PeriodicIndexData V R E) (n : Nat),
    s.PeriodicIndexCalculation n → (s.index s.calculablePeriodic).natAbs = n :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_calculation_has_color_magnitude

example : ∀ (s : PeriodicIndexData V R E) (n : Nat), s.PureN1SUTheory n →
    s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → s.PeriodicZeroModeIndexEvaluation →
    s.PositiveEnergyCancellationPrinciple → s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    s.ZeroEnergyStateSetsGroundStateEnergy →
      ∀ volume, s.groundStateEnergy (s.periodic volume) = s.zeroEnergy :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_ground_energy_from_zero_mode_route

example : ∀ (s : PeriodicIndexData V R E) (n : Nat), s.PureN1SUTheory n →
    s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → s.PeriodicZeroModeIndexEvaluation →
    s.PositiveEnergyCancellationPrinciple → s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    s.ZeroEnergyStateSetsGroundStateEnergy → s.PeriodicZeroEnergyLimitPrinciple →
      ¬s.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route

-- No truth-valued restriction in the legacy extension constrains periodic data.
-- This is a record-extension check, not a physical realization of either record.
example (s : PeriodicIndexData V R E) (legacy : IndexSystem V R E) :
    ({legacy with toPeriodicIndexData := s} : IndexSystem V R E).toPeriodicIndexData = s := rfl

-- The legacy API has exactly the same predicates, not a second specification.
variable (legacy : IndexSystem V R E) (r : R) (n : Nat)

example : legacy.index r = legacy.toPeriodicIndexData.index r := rfl
example : legacy.finiteSpatialVolume r = legacy.toPeriodicIndexData.finiteSpatialVolume r := rfl
example : legacy.finiteSpectrumIsDiscrete r = legacy.toPeriodicIndexData.finiteSpectrumIsDiscrete r := rfl
example : legacy.gradedTraceDefinesIndex r = legacy.toPeriodicIndexData.gradedTraceDefinesIndex r := rfl
example : legacy.heatKernelRegularizationIsBetaIndependent r =
    legacy.toPeriodicIndexData.heatKernelRegularizationIsBetaIndependent r := rfl
example : legacy.positiveEnergyStatesAreBoseFermiPaired r =
    legacy.toPeriodicIndexData.positiveEnergyStatesAreBoseFermiPaired r := rfl

example : legacy.suRank n = legacy.toPeriodicIndexData.suRank n := rfl
example : legacy.invariantPairTower n = legacy.toPeriodicIndexData.invariantPairTower n := rfl
example : legacy.HasZeroEnergyState r = legacy.toPeriodicIndexData.HasZeroEnergyState r := rfl
example : legacy.InfiniteVolumeSupersymmetryBroken =
    legacy.toPeriodicIndexData.InfiniteVolumeSupersymmetryBroken := rfl
example : legacy.PureN1SUTheory n = legacy.toPeriodicIndexData.PureN1SUTheory n := rfl
example : legacy.SupersymmetricFiniteVolumeSetup r =
    legacy.toPeriodicIndexData.SupersymmetricFiniteVolumeSetup r := rfl
example : legacy.IndexRealizedAt r = legacy.toPeriodicIndexData.IndexRealizedAt r := rfl
example : legacy.PositiveEnergyCancellationPrinciple =
    legacy.toPeriodicIndexData.PositiveEnergyCancellationPrinciple := rfl
example : legacy.PeriodicFiniteVolumeIndexSetup =
    legacy.toPeriodicIndexData.PeriodicFiniteVolumeIndexSetup := rfl
example (target : R) : legacy.AdmissibleDeformation r target =
    legacy.toPeriodicIndexData.AdmissibleDeformation r target := rfl
example : legacy.IndexInvariantUnderAdmissibleDeformation =
    legacy.toPeriodicIndexData.IndexInvariantUnderAdmissibleDeformation := rfl
example : legacy.EveryPeriodicVolumeConnectsToCalculation =
    legacy.toPeriodicIndexData.EveryPeriodicVolumeConnectsToCalculation := rfl
example : legacy.PeriodicWeakCouplingReduction =
    legacy.toPeriodicIndexData.PeriodicWeakCouplingReduction := rfl
example : legacy.PeriodicCartanGaugeConstraintData =
    legacy.toPeriodicIndexData.PeriodicCartanGaugeConstraintData := rfl
example : legacy.PeriodicZeroModeCalculationData n =
    legacy.toPeriodicIndexData.PeriodicZeroModeCalculationData n := rfl
example : legacy.PeriodicZeroModeIndexEvaluation =
    legacy.toPeriodicIndexData.PeriodicZeroModeIndexEvaluation := rfl
example : legacy.reportedPseudoInvariantBranchIndex n =
    legacy.toPeriodicIndexData.reportedPseudoInvariantBranchIndex n := rfl
example : legacy.PeriodicIndexCalculation n =
    legacy.toPeriodicIndexData.PeriodicIndexCalculation n := rfl
example : legacy.ZeroEnergyStateSetsGroundStateEnergy =
    legacy.toPeriodicIndexData.ZeroEnergyStateSetsGroundStateEnergy := rfl
example : legacy.PeriodicZeroEnergyLimitPrinciple =
    legacy.toPeriodicIndexData.PeriodicZeroEnergyLimitPrinciple := rfl

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route
