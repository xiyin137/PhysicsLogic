import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe u v w
variable {V : Type u} {R : Type v} {E : Type w}
variable (s : PeriodicIndexData V R E) (r target : R) (n : Nat)

-- Literal readbacks: names cannot substitute for these exact predicates.
example : s.index r = (s.regulatedSpectralReadout r).spectrum.index := rfl
example : s.finiteSpatialVolume r = (0 < (s.periodicCartanGaugeReadout r).boxLength) := rfl
example : s.finiteSpectrumIsDiscrete r =
    (s.regulatedSpectralReadout r).spectrum.FiniteEnergySublevelsAt := rfl
example : s.positiveEnergyStatesAreBoseFermiPaired r =
    (s.regulatedSpectralReadout r).spectrum.PositivePairsAt := rfl
example : s.zeroEnergyBosons r = (s.regulatedSpectralReadout r).spectrum.bosonicZeros := rfl
example : s.zeroEnergyFermions r = (s.regulatedSpectralReadout r).spectrum.fermionicZeros := rfl
example : s.bosonicZeroModeGroundStateCount r =
    (s.periodicModeSpectrum r).bosonicZeroModeCount := rfl
example : s.gradedTraceDefinesIndex r =
    ((s.index r : Real) = (s.regulatedSpectralReadout r).spectrum.supertrace
        (s.regulatedSpectralReadout r).regulator ∧
      0 < (s.regulatedSpectralReadout r).regulator ∧
      (s.regulatedSpectralReadout r).spectrum.AllPositiveBetaTracesDefinedAt) := rfl
example : s.heatKernelRegularizationIsBetaIndependent r =
    (s.regulatedSpectralReadout r).spectrum.BetaIndependentRegularizationAt := rfl

example : s.suRank n = n - 1 := rfl
example : (s.invariantPairTower n).stateCount = Fintype.card (Fin (s.suRank n + 1)) := rfl
example : s.HasZeroEnergyState r =
    countsContainZeroEnergyState (s.zeroEnergyBosons r) (s.zeroEnergyFermions r) := rfl
example : s.InfiniteVolumeSupersymmetryBroken =
    (s.infiniteVolumeGroundStateEnergyFor .periodic ≠ s.zeroEnergy) := rfl
example : s.PureN1SUTheory n = (s.isPureN1SUYangMills n ∧ 2 ≤ n) := rfl
example : s.SupersymmetricFiniteVolumeSetup r =
    (s.finiteSpatialVolume r ∧ s.bosonsAndFermionsShareBoundaryCondition r ∧
      s.boundaryConditionPreservesSupersymmetry r ∧
      (s.spatialSpinBoundaryReadout r).PeriodicSpatialSpinsAt) := rfl
example : s.IndexRealizedAt r =
    (s.index r = indexFromZeroEnergyCounts (s.zeroEnergyBosons r) (s.zeroEnergyFermions r)) := rfl
example : s.PositiveEnergyCancellationPrinciple =
    ((∀ r, s.finiteSpectrumIsDiscrete r → s.gradedTraceDefinesIndex r →
        s.positiveEnergyStatesAreBoseFermiPaired r → s.heatKernelRegularizationIsBetaIndependent r) ∧
      (∀ r, s.finiteSpectrumIsDiscrete r → s.gradedTraceDefinesIndex r →
        s.heatKernelRegularizationIsBetaIndependent r → s.positiveEnergyStatesAreBoseFermiPaired r →
          s.IndexRealizedAt r)) := rfl
example : s.PeriodicFiniteVolumeIndexSetup =
    (∀ v, s.SupersymmetricFiniteVolumeSetup (s.periodic v) ∧
      s.finiteSpectrumIsDiscrete (s.periodic v) ∧ s.gradedTraceDefinesIndex (s.periodic v) ∧
        s.positiveEnergyStatesAreBoseFermiPaired (s.periodic v)) := rfl
example : s.deformationHasSourceLargeFieldOrderControl r target =
    s.largeFieldDeformationReadout.ControlledPathAt r target := rfl
example : s.AdmissibleDeformation r target =
    (s.deformationPreservesSupersymmetry (s.largeFieldDeformationReadout.selectedPath r target) ∧
      s.deformationHasSourceLargeFieldOrderControl r target ∧
      s.deformationExcludesStatesEnteringFromInfinity (s.largeFieldDeformationReadout.selectedPath r target) ∧
      s.deformationExcludesStatesEnteringFromInfinity
        (LargeFieldDeformation.reversePath (s.largeFieldDeformationReadout.selectedPath r target))) := rfl
example : s.IndexInvariantUnderAdmissibleDeformation =
    (∀ r target, s.AdmissibleDeformation r target → s.index r = s.index target) := rfl
example : s.EveryPeriodicVolumeConnectsToCalculation =
    (∀ v, s.AdmissibleDeformation (s.periodic v) s.calculablePeriodic) := rfl
example : s.PeriodicWeakCouplingReduction =
    (s.SupersymmetricFiniteVolumeSetup s.calculablePeriodic ∧ s.weakCoupling s.calculablePeriodic ∧
      s.flatConnectionsAreCommutingCartanConstants s.calculablePeriodic ∧
        s.nonzeroMomentumModesHaveScaleOneOverL s.calculablePeriodic ∧
          s.zeroModesHaveScaleGSquaredOverL s.calculablePeriodic ∧
            s.PeriodicLowEnergyQuantization s.calculablePeriodic s.periodicZeroModeTheory) := rfl

example (regime : R) : s.weakCoupling regime = (s.periodicModeSpectrum regime).WeakAt := rfl
example (regime : R) : s.flatConnectionsAreCommutingCartanConstants regime =
    PeriodicConnections.FlatConnectionsHavePeriodicCartanRepresentatives
      (s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory + 1)
      (s.periodicCartanGaugeReadout regime).boxLength := rfl
example (regime : R) : s.nonzeroMomentumModesHaveScaleOneOverL regime =
    (s.periodicModeSpectrum regime).HasDiscardedMomentumGap (s.periodicCartanGaugeReadout regime).boxLength := rfl
example (regime : R) : s.zeroModesHaveScaleGSquaredOverL regime =
    (s.periodicModeSpectrum regime).RealizesPrintedCartanHamiltonian (s.periodicCartanGaugeReadout regime).boxLength := rfl
example (source target : R) : s.PeriodicLowEnergyQuantization source target ↔
    s.lowEnergyTheoryIsZeroModeQuantization source target ∧
      (s.periodicCartanGaugeReadout source).boxLength = (s.periodicCartanGaugeReadout target).boxLength ∧
      (s.periodicModeSpectrum source).cartanEnergy = (s.periodicModeSpectrum target).cartanEnergy := Iff.rfl
example : s.PeriodicCartanGaugeConstraintData =
    (s.periodicGaugeShiftsIdentifyCartanCoordinates s.periodicZeroModeTheory ∧
      s.gaussLawRequiresIdentityConnectedGaugeInvariance s.periodicZeroModeTheory ∧
      s.weylTransformationsAreIdentityConnectedGaugeTransformations s.periodicZeroModeTheory ∧
      (s.periodicCartanGaugeReadout s.periodicZeroModeTheory).RealizesPeriodicGaugeIdentification) := rfl

example : s.periodicGaugeShiftsIdentifyCartanCoordinates r ↔
    ∀ colors, s.PureN1SUTheory colors →
      ∀ rankIdentification : s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = colors - 1,
        (s.cartanGaugeActionReadout r colors).PeriodicShiftsAt
          (s.periodBasisInSUFrame colors rankIdentification)
          (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength := Iff.rfl
example : s.gaussLawRequiresIdentityConnectedGaugeInvariance r ↔
    ∀ colors, s.PureN1SUTheory colors → (s.cartanGaugeActionReadout r colors).GaussLawAt := Iff.rfl
example : s.weylTransformationsAreIdentityConnectedGaugeTransformations r ↔
    ∀ colors, s.PureN1SUTheory colors →
      (s.cartanGaugeActionReadout r colors).WeylRepresentativesConnectedAt := Iff.rfl
example : s.cartanZeroModesArePeriodicVariables r ↔
    ∀ colors, s.PureN1SUTheory colors →
      ∀ rankIdentification : s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = colors - 1,
        (s.cartanGaugeActionReadout r colors).PeriodicPhysicalProfilesAt
          (s.periodBasisInSUFrame colors rankIdentification)
          (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength := Iff.rfl
example : s.physicalStatesAreWeylInvariant r ↔
    ∀ colors, s.PureN1SUTheory colors →
      (s.cartanGaugeActionReadout r colors).WeylInvariantPhysicalStatesAt := Iff.rfl
example : s.PeriodicZeroModeCalculationData n =
    (s.suRank n + 1 = n ∧ s.bosonicZeroModeGroundStateCount s.periodicZeroModeTheory = 1 ∧
      s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = s.suRank n ∧
        (s.invariantPairTower n).RealizesCartanPairPowers (s.suRank n) ∧
          (s.pseudoInvariantMultiplet n).RealizesVConstruction (s.suRank n) ∧
            s.weylVacuumRepresentationHasUnresolvedSign s.periodicZeroModeTheory ∧
              CartanFock.SourceOperatorAlgebra (s.suRank n)) := rfl
example : s.PeriodicZeroModeIndexEvaluation =
    (∀ n, s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction →
      s.PeriodicCartanGaugeConstraintData → s.PeriodicZeroModeCalculationData n →
        s.index s.calculablePeriodic =
            (Finset.range (s.invariantPairTower n).stateCount).sum
              (fun p => (-1 : Int) ^ (s.invariantPairTower n).fermionNumberAt p) ∨
          s.index s.calculablePeriodic =
            (Finset.range (s.pseudoInvariantMultiplet n).componentCount).sum
              (fun _ => (-1 : Int) ^ (s.pseudoInvariantMultiplet n).fermionSignExponent)) := rfl
example : s.reportedPseudoInvariantBranchIndex n =
    (-1 : Int) ^ (s.pseudoInvariantMultiplet n).fermionSignExponent * Int.ofNat n := rfl
example : s.PeriodicZeroModeFermionicData n =
    (s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = s.suRank n ∧
      (s.pseudoInvariantMultiplet n).RealizesVConstruction (s.suRank n) ∧
      s.weylVacuumRepresentationHasUnresolvedSign s.periodicZeroModeTheory ∧
      CartanFock.SourceOperatorAlgebra (s.suRank n)) := rfl
example : s.PeriodicIndexCalculation n =
    (s.index s.calculablePeriodic = Int.ofNat n ∨
      s.index s.calculablePeriodic = s.reportedPseudoInvariantBranchIndex n) := rfl
example : s.ZeroEnergyStateSetsGroundStateEnergy =
    (∀ r, s.HasZeroEnergyState r → s.groundStateEnergy r = s.zeroEnergy) := rfl
example : s.PeriodicZeroEnergyLimitPrinciple =
    ((∀ v, s.groundStateEnergy (s.periodic v) = s.zeroEnergy) →
      s.infiniteVolumeGroundStateEnergyFor .periodic = s.zeroEnergy) := rfl
