import PhysicsLogic.Papers.WittenIndex1982
import PhysicsLogic.Papers.WittenIndex1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Witten 1982

Every source atom is interpreted in the primary paper-local semantics. Route
certificates below establish both every declared output and the soundness of
each source-mapped inference step.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Logic

universe u v w

structure SemanticContext
    (Volume : Type u) (Regime : Type v) (Energy : Type w) where
  system : IndexSystem Volume Regime Energy
  selectedVolume : Volume

namespace SemanticContext

variable
  {Volume : Type u} {Regime : Type v} {Energy : Type w}

def regimeOf
    (context : SemanticContext Volume Regime Energy) :
    SystemStage → Regime
  | .infiniteVolumeTheory =>
      context.system.periodic context.selectedVolume
  | .finitePeriodicTheory =>
      context.system.periodic context.selectedVolume
  | .weakCouplingPeriodicTheory =>
      context.system.calculablePeriodic
  | .periodicZeroModeTheory =>
      context.system.periodicZeroModeTheory
  | .finiteTwistedTheory =>
      context.system.twisted context.selectedVolume
  | .calculableTwistedTheory =>
      context.system.calculableTwisted

def indexAbsoluteValueEqualsAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) (value : Nat) : Prop :=
  match stage with
  | .finitePeriodicTheory =>
      ∀ volume,
        Int.natAbs
          (context.system.index (context.system.periodic volume)) = value
  | _ =>
      Int.natAbs
        (context.system.index (context.regimeOf stage)) = value

def indexEqualsAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) (value : Int) : Prop :=
  match stage with
  | .finiteTwistedTheory =>
      ∀ volume,
        context.system.index (context.system.twisted volume) = value
  | _ => context.system.index (context.regimeOf stage) = value

def indexIsNonzeroAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) : Prop :=
  match stage with
  | .finitePeriodicTheory =>
      ∀ volume,
        context.system.index (context.system.periodic volume) ≠ 0
  | .finiteTwistedTheory =>
      ∀ volume,
        context.system.index (context.system.twisted volume) ≠ 0
  | _ => context.system.index (context.regimeOf stage) ≠ 0

def zeroEnergyStateExistsAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) : Prop :=
  match stage with
  | .finitePeriodicTheory =>
      ∀ volume,
        context.system.HasZeroEnergyState
          (context.system.periodic volume)
  | .finiteTwistedTheory =>
      ∀ volume,
        context.system.HasZeroEnergyState
          (context.system.twisted volume)
  | _ => context.system.HasZeroEnergyState (context.regimeOf stage)

def nonzeroIndexForcesZeroEnergyStateAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) : Prop :=
  match stage with
  | .finitePeriodicTheory =>
      ∀ volume,
        context.system.index (context.system.periodic volume) ≠ 0 →
          context.system.HasZeroEnergyState
            (context.system.periodic volume)
  | .finiteTwistedTheory =>
      ∀ volume,
        context.system.index (context.system.twisted volume) ≠ 0 →
          context.system.HasZeroEnergyState
            (context.system.twisted volume)
  | _ =>
      context.system.index (context.regimeOf stage) ≠ 0 →
        context.system.HasZeroEnergyState (context.regimeOf stage)

def zeroEnergyStateMeansUnbrokenAt
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) : Prop :=
  match stage with
  | .finitePeriodicTheory =>
      ∀ volume,
        context.system.HasZeroEnergyState
            (context.system.periodic volume) →
          ¬context.system.SupersymmetryBrokenAt
            (context.system.periodic volume)
  | .finiteTwistedTheory =>
      ∀ volume,
        context.system.HasZeroEnergyState
            (context.system.twisted volume) →
          ¬context.system.SupersymmetryBrokenAt
            (context.system.twisted volume)
  | _ =>
      context.system.HasZeroEnergyState (context.regimeOf stage) →
        ¬context.system.SupersymmetryBrokenAt (context.regimeOf stage)

def unbrokenAtStage
    (context : SemanticContext Volume Regime Energy)
    (stage : SystemStage) : Prop :=
  match stage with
  | .infiniteVolumeTheory =>
      ¬context.system.InfiniteVolumeSupersymmetryBroken
  | .finitePeriodicTheory =>
      ∀ volume,
        ¬context.system.SupersymmetryBrokenAt
          (context.system.periodic volume)
  | .finiteTwistedTheory =>
      ∀ volume,
        ¬context.system.SupersymmetryBrokenAt
          (context.system.twisted volume)
  | _ =>
      ¬context.system.SupersymmetryBrokenAt (context.regimeOf stage)

def interpretAtom
    (context : SemanticContext Volume Regime Energy) :
    Atom → Prop
  | .theoryIsPureN1SUYangMills colors =>
      context.system.PureN1SUTheory colors
  | .periodicFiniteVolumeIndexSetup =>
      context.system.PeriodicFiniteVolumeIndexSetup
  | .twistedFiniteVolumeIndexSetup =>
      context.system.TwistedFiniteVolumeIndexSetup
  | .supersymmetricFiniteVolumeSetup stage =>
      context.system.SupersymmetricFiniteVolumeSetup
        (context.regimeOf stage)
  | .positiveEnergyCancellationPrinciple =>
      context.system.PositiveEnergyCancellationPrinciple
  | .periodicIndexRealizedAtEveryVolume =>
      ∀ volume,
        context.system.IndexRealizedAt
          (context.system.periodic volume)
  | .twistedIndexRealizedAtEveryVolume =>
      ∀ volume,
        context.system.IndexRealizedAt
          (context.system.twisted volume)
  | .periodicHeatKernelIsBetaIndependentAtEveryVolume =>
      context.system.PeriodicHeatKernelIsBetaIndependentAtEveryVolume
  | .twistedHeatKernelIsBetaIndependentAtEveryVolume =>
      context.system.TwistedHeatKernelIsBetaIndependentAtEveryVolume
  | .admissiblePeriodicDeformationToWeakCoupling =>
      context.system.EveryPeriodicVolumeConnectsToCalculation
  | .admissibleTwistedDeformationToCalculation =>
      context.system.EveryTwistedVolumeConnectsToCalculation
  | .indexInvariantUnderAdmissibleDeformation =>
      context.system.IndexInvariantUnderAdmissibleDeformation
  | .nonzeroIndexForcesZeroEnergyState stage =>
      context.nonzeroIndexForcesZeroEnergyStateAt stage
  | .zeroEnergyStateMeansUnbrokenSupersymmetry stage =>
      context.zeroEnergyStateMeansUnbrokenAt stage
  | .everyPeriodicFiniteVolumeZeroEnergyImpliesInfiniteVolumeUnbroken =>
      (∀ volume,
        context.system.groundStateEnergy
            (context.system.periodic volume) =
          context.system.zeroEnergy) →
        ¬context.system.InfiniteVolumeSupersymmetryBroken
  | .zeroIndexIsLogicallyInconclusive =>
      ZeroIndexIsLogicallyInconclusive

  | .periodicWeakCouplingReductionContract =>
      context.system.PeriodicWeakCouplingReduction
  | .periodicCartanGaugeConstraintContract =>
      context.system.PeriodicCartanGaugeConstraintData
  | .periodicZeroModeCalculationContract colors =>
      context.system.PeriodicZeroModeCalculationData colors
  | .periodicZeroModeEvaluationContract =>
      context.system.PeriodicCheckedRouteIndexEvaluation
  | .twistedSectorRouteCalculationContract colors =>
      context.system.TwistedSectorRouteCalculationData colors
  | .twistedSectorRouteEvaluationContract =>
      context.system.TwistedCheckedRouteIndexEvaluation
  | .weakCouplingAt stage =>
      context.system.weakCoupling (context.regimeOf stage)
  | .flatConnectionsAreCommutingCartanConstants stage =>
      context.system.flatConnectionsAreCommutingCartanConstants
        (context.regimeOf stage)
  | .nonzeroMomentumModesHaveScaleOneOverL stage =>
      context.system.nonzeroMomentumModesHaveScaleOneOverL
        (context.regimeOf stage)
  | .zeroModesHaveScaleGSquaredOverL stage =>
      context.system.zeroModesHaveScaleGSquaredOverL
        (context.regimeOf stage)
  | .lowEnergyTheoryIsZeroModeQuantization source effective =>
      context.system.PeriodicLowEnergyQuantization
        (context.regimeOf source) (context.regimeOf effective)
  | .periodicGaugeShiftsIdentifyCartanCoordinates stage =>
      context.system.periodicGaugeShiftsIdentifyCartanCoordinates
        (context.regimeOf stage) ∧
        (context.system.periodicCartanGaugeReadout
          (context.regimeOf stage)).RealizesPeriodicGaugeIdentification
  | .cartanZeroModesArePeriodicVariables stage =>
      context.system.cartanZeroModesArePeriodicVariables
        (context.regimeOf stage)
  | .weylTransformationsAreIdentityConnectedGaugeTransformations stage =>
      context.system.weylTransformationsAreIdentityConnectedGaugeTransformations
        (context.regimeOf stage)
  | .gaussLawRequiresIdentityConnectedGaugeInvariance stage =>
      context.system.gaussLawRequiresIdentityConnectedGaugeInvariance
        (context.regimeOf stage)
  | .physicalStatesAreWeylInvariant stage =>
      context.system.physicalStatesAreWeylInvariant
        (context.regimeOf stage)
  | .suRankPlusOneEqualsColors colors =>
      context.system.suRank colors + 1 = colors
  | .bosonicZeroModeGroundStateCountEqualsOne stage =>
      context.system.bosonicZeroModeGroundStateCount
        (context.regimeOf stage) = 1
  | .fermionicCartanZeroModePairCountEqualsRank stage colors =>
      context.system.fermionicCartanZeroModePairCount
        (context.regimeOf stage) = context.system.suRank colors
  | .trueInvariantCandidateTowerCountEquals _ count =>
      (context.system.invariantPairTower count).stateCount = count
  | .cartanPairCreationGeneratesTrueInvariantCandidateTower _ colors =>
      (context.system.invariantPairTower colors).HasCartanPairCreationChain
        (context.system.suRank colors) ∧
        CartanFock.SourceOperatorAlgebra (context.system.suRank colors)
  | .trueInvariantCandidateTowerHasCommonFermionParity _ colors =>
      (context.system.invariantPairTower colors).HasCommonEvenFermionParity
  | .pseudoInvariantMultipletRealizesVConstruction _ colors =>
      (context.system.pseudoInvariantMultiplet colors).RealizesVConstruction
        (context.system.suRank colors) ∧
        CartanFock.SourceOperatorAlgebra (context.system.suRank colors)
  | .weylVacuumRepresentationHasUnresolvedSign stage =>
      context.system.weylVacuumRepresentationHasUnresolvedSign
        (context.regimeOf stage)
  | .indexEqualsWittenPeriodicBranch stage colors =>
      context.system.index (context.regimeOf stage) =
          Int.ofNat colors ∨
        context.system.index (context.regimeOf stage) =
          context.system.reportedPseudoInvariantBranchIndex colors
  | .indexAbsoluteValueEquals stage value =>
      context.indexAbsoluteValueEqualsAt stage value
  | .indexIsNonzero stage =>
      context.indexIsNonzeroAt stage
  | .zeroEnergyStateExists stage =>
      context.zeroEnergyStateExistsAt stage
  | .groundStateEnergyIsZeroAtEveryPeriodicVolume =>
      ∀ volume,
        context.system.groundStateEnergy
            (context.system.periodic volume) =
          context.system.zeroEnergy
  | .supersymmetryIsUnbroken stage =>
      context.unbrokenAtStage stage

  | .zeroMomentumGaugeModeIsEliminated stage =>
      context.system.zeroMomentumGaugeModeIsEliminated
        (context.regimeOf stage)
  | .classicalZeroEnergyConfigurationsArePureGauge stage =>
      context.system.classicalZeroEnergyConfigurationsArePureGauge
        (context.regimeOf stage)
  | .perturbativeSectorHasOneBosonicGroundState stage =>
      context.system.bosonicGroundStatesPerPerturbativeSector
        (context.regimeOf stage) = 1
  | .fixedThetaSectorCountEquals stage count =>
      context.system.fixedThetaPerturbativeSectorCount
        (context.regimeOf stage) = count ∧
        (context.system.twistedGaugeOrbitReadout count).RealizesSourceMagneticOrbit
          count
  | .indexEquals stage value =>
      context.indexEqualsAt stage value
  | .groundStateEnergyIsZeroAtEveryTwistedVolume =>
      ∀ volume,
        context.system.groundStateEnergy
            (context.system.twisted volume) =
          context.system.zeroEnergy
  | .everyTwistedFiniteVolumeZeroEnergyImpliesTwistedInfiniteVolumeZero =>
      (∀ volume,
        context.system.groundStateEnergy
            (context.system.twisted volume) =
          context.system.zeroEnergy) →
        context.system.infiniteVolumeGroundStateEnergyFor
            .twisted =
          context.system.zeroEnergy
  | .infiniteVolumePhysicsIndependentOfBoundaryCondition =>
      context.system.InfiniteVolumeBoundaryConditionIndependence
  | .globalSymmetryCommutesWithSupersymmetryForTwistedVolumes =>
      context.system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes
  | .globalSymmetryIsSpontaneouslyBrokenForTwistedVolumes =>
      context.system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes
  | .brokenGlobalSymmetryTwistEnergyPrinciple =>
      context.system.BrokenGlobalSymmetryTwistEnergyPrinciple
  | .brokenGlobalSymmetryTwistHasNonzeroGroundEnergy =>
      context.system.GlobalSymmetryTwistHasNonzeroGroundEnergyAtEveryVolume
  | .globalSymmetryTwistedIndexIsRealizedAtEveryVolume =>
      context.system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume
  | .nonzeroGroundEnergyExcludesZeroEnergyStates =>
      context.system.NonzeroGroundEnergyExcludesZeroEnergyStates
  | .globalSymmetryTwistedIndexIsZeroAtEveryVolume =>
      context.system.GlobalSymmetryTwistedIndexIsZeroAtEveryVolume
  | .ordinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume =>
      context.system.OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume
  | .finiteVolumeIndexCanDependOnBoundaryCondition =>
      context.system.FiniteVolumeIndexCanDependOnBoundaryCondition

  | .electricFluxRouteCalculationContract colors =>
      context.system.ElectricFluxRouteCalculationData colors
  | .ordinaryElectricFluxRouteEvaluationContract =>
      context.system.OrdinaryElectricFluxCheckedRouteIndexEvaluation
  | .twistedElectricFluxRouteEvaluationContract =>
      context.system.TwistedElectricFluxCheckedRouteIndexEvaluation
  | .electricFluxCommutesWithSupersymmetry stage =>
      context.system.electricFluxCommutesWithSupersymmetry
        (context.regimeOf stage)
  | .electricFluxOperatorsShiftCartanCoordinates stage =>
      context.system.electricFluxOperatorsShiftCartanCoordinates
        (context.regimeOf stage)
  | .periodicZeroModeWavefunctionsAreCartanIndependent stage =>
      context.system.periodicZeroModeWavefunctionsAreCartanIndependent
        (context.regimeOf stage)
  | .ordinaryZeroEnergyStatesLieInZeroElectricFluxSector stage =>
      context.system.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
        (context.regimeOf stage)
  | .ordinaryElectricFluxSectorsHaveCalculatedIndices _ colors =>
      context.system.OrdinaryElectricFluxSectorConclusion colors
  | .twistedZeroEnergyStatesAreTransverseFluxInvariant stage =>
      context.system.twistedZeroEnergyStatesAreTransverseFluxInvariant
        (context.regimeOf stage)
  | .twistedParallelFluxEigenstatesExistForEveryValue stage colors =>
      context.system.twistedParallelFluxEigenstatesExistForEveryValue
        colors (context.regimeOf stage)
  | .twistedElectricFluxSectorsHaveCalculatedIndices _ colors =>
      context.system.TwistedElectricFluxSectorConclusion colors

  | .chiralVacuumRouteCalculationContract colors =>
      context.system.ChiralVacuumRouteCalculationData colors
  | .chiralVacuumCountRouteEvaluationContract =>
      context.system.ChiralVacuumCountCheckedRouteEvaluation
  | .chiralBranchSelectionRouteContract =>
      context.system.ChiralBranchSelectionContract
  | .chiralFourierRouteEvaluationContract =>
      context.system.ChiralFourierVacuumCheckedRouteEvaluation
  | .chiralLargeVolumeIdentificationRouteContract =>
      context.system.ChiralLargeVolumeIdentificationContract
  | .finiteVolumeGroundStateCountAtLeast count =>
      ∀ volume,
        context.system.HasAtLeastZeroEnergyStates
          (context.system.periodic volume) count
  | .classicalUOneChiralSymmetry colors =>
      context.system.classicalUOneChiralSymmetry colors
  | .chiralAnomalyCalculation colors =>
      context.system.ChiralAnomalyCalculation colors
  | .anomalyFreeDiscreteChiralGroupHasOrder colors order =>
      context.system.anomalyFreeDiscreteChiralSymmetryIsExact colors ∧
        context.system.anomalyFreeDiscreteChiralGroupOrder colors = order
  | .gluinoBilinearCondensateIsNonzero colors =>
      context.system.gluinoBilinearCondensateIsNonzero colors
  | .condensateLeavesDiscreteChiralSubgroupOfOrder colors order =>
      context.system.unbrokenDiscreteChiralGroupOrder colors = order
  | .infiniteVolumeChiralVacuumCountEquals colors count =>
      context.system.infiniteVolumeChiralVacuumCount colors = count
  | .zeroModeTowerHasComputedChiralChargeSequence colors =>
      (context.system.invariantPairTower colors).HasSUChiralChargeSequence
        colors
  | .trueInvariantBranchSelectedForChiralInterpretation colors =>
      context.system.trueInvariantBranchSelectedForChiralInterpretation
        colors
  | .fourierCombinationsHaveVacuumTransformationLaw colors =>
      context.system.fourierCombinationsHaveVacuumTransformationLaw colors
  | .finiteVolumeGroundStatesApproachChiralVacua colors =>
      context.system.finiteVolumeGroundStatesApproachChiralVacua colors
  | .chiralVacuumInterpretationIsSupported colors =>
      context.system.ChiralVacuumInterpretationSupported colors

def interpretedClaims
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat) : List (ClaimId × Prop) :=
  (claims colors).map fun claim =>
    (claim.id, claim.formula.eval context.interpretAtom)

theorem every_source_claim_has_semantics
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat) :
    (context.interpretedClaims colors).length = (claims colors).length := by
  simp [interpretedClaims]

theorem stepSound_of_expected_rule
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (stepId : StepId)
    (premiseIds : List ClaimId)
    (lookup :
      (argument colors).stepRule? stepId =
        some (premiseIds, stepConclusion stepId))
    (rule :
      (argument colors).ClaimsHold context.interpretAtom premiseIds →
        (argument colors).ClaimHolds
          context.interpretAtom (stepConclusion stepId)) :
    (argument colors).StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    (argument colors) context.interpretAtom stepId premiseIds
      (stepConclusion stepId)
      (by
        change (argument 0).stepIds.Nodup
        decide)
      lookup rule

private theorem certifyPremiseFreeStep
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (stepId : StepId)
    (conclusion : ClaimId)
    (lookup :
      (argument colors).stepRule? stepId = some ([], conclusion))
    (holds :
      (argument colors).ClaimHolds context.interpretAtom conclusion) :
    (argument colors).StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    (argument colors) context.interpretAtom stepId conclusion
      (by
        change (argument 0).stepIds.Nodup
        decide)
      lookup holds

private theorem atomClaim
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (id : ClaimId) (atom : Atom)
    (lookup : (argument colors).claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    (argument colors).ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    (argument colors) context.interpretAtom id (.atom atom) lookup holds

private theorem atomOfPremise
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (premiseIds : List ClaimId)
    (premises :
      (argument colors).ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      (argument colors).claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    (argument colors) context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    {premiseIds : List ClaimId}
    (premises :
      (argument colors).ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      (argument colors).claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context colors premiseIds premises id atom
    membership formulaLookup

theorem finite_volume_index_logic_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (scope : context.system.PureN1SUTheory colors)
    (setup : context.system.PeriodicFiniteVolumeIndexSetup)
    (cancellation : context.system.PositiveEnergyCancellationPrinciple)
    (connected : context.system.EveryPeriodicVolumeConnectsToCalculation)
    (invariant : context.system.IndexInvariantUnderAdmissibleDeformation)
    (zeroStateSetsEnergy :
      context.system.ZeroEnergyStateSetsGroundStateEnergy)
    (largeVolume : context.system.PeriodicZeroEnergyLimitPrinciple) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .finiteVolumeIndexLogic := by
  have realized :
      ∀ volume,
        context.system.IndexRealizedAt
          (context.system.periodic volume) :=
    IndexSystem.periodic_index_realized_from_pairing
      context.system cancellation setup
        (IndexSystem.periodic_heat_kernel_is_beta_independent_from_setup
          context.system cancellation setup)
  have heatKernel :
      context.system.PeriodicHeatKernelIsBetaIndependentAtEveryVolume :=
    IndexSystem.periodic_heat_kernel_is_beta_independent_from_setup
      context.system cancellation setup
  have nonzeroForces :
      context.nonzeroIndexForcesZeroEnergyStateAt
        .finitePeriodicTheory := by
    intro volume nonzero
    exact IndexSystem.nonzero_index_implies_zero_energy_state
      context.system (context.system.periodic volume)
      (realized volume) nonzero
  have zeroStateUnbroken :
      context.zeroEnergyStateMeansUnbrokenAt .finitePeriodicTheory := by
    intro volume state
    unfold IndexSystem.SupersymmetryBrokenAt
    intro nonzeroEnergy
    exact nonzeroEnergy
      (zeroStateSetsEnergy (context.system.periodic volume) state)
  have finiteImpliesInfinite :
      (∀ volume,
        context.system.groundStateEnergy
            (context.system.periodic volume) =
          context.system.zeroEnergy) →
        ¬context.system.InfiniteVolumeSupersymmetryBroken := by
    intro everyVolume
    unfold IndexSystem.InfiniteVolumeSupersymmetryBroken
    intro nonzeroEnergy
    exact nonzeroEnergy (largeVolume everyVolume)

  have scopeClaim :
      (argument colors).ClaimHolds context.interpretAtom .theoryScope :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .theoryScope
      (.atom (.theoryIsPureN1SUYangMills colors)) (by rfl) scope
  have setupClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .periodicFiniteVolumeSetup :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .periodicFiniteVolumeSetup
      (.atom .periodicFiniteVolumeIndexSetup) (by rfl) setup
  have pairingClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .positiveEnergyPairing :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .positiveEnergyPairing
      (.atom .positiveEnergyCancellationPrinciple) (by rfl) cancellation
  have heatKernelClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .heatKernelRegularization :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .heatKernelRegularization
      (.atom .periodicHeatKernelIsBetaIndependentAtEveryVolume)
      (by rfl) heatKernel
  have indexClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .periodicIndexDefinition :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .periodicIndexDefinition
      (.atom .periodicIndexRealizedAtEveryVolume) (by rfl) realized
  have admissibleClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .admissibleDeformationCriterion :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .admissibleDeformationCriterion
      (.atom .admissiblePeriodicDeformationToWeakCoupling)
      (by rfl) connected
  have invariantClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .indexDeformationInvariance :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .indexDeformationInvariance
      (.atom .indexInvariantUnderAdmissibleDeformation)
      (by rfl) invariant
  have transportClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .periodicIndexTransport :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .periodicIndexTransport
      (.conj
        (.atom .admissiblePeriodicDeformationToWeakCoupling)
        (.atom .indexInvariantUnderAdmissibleDeformation))
      (by rfl) ⟨connected, invariant⟩
  have nonzeroClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .nonzeroIndexForcesZeroEnergyState :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .nonzeroIndexForcesZeroEnergyState
      (.atom (.nonzeroIndexForcesZeroEnergyState
        .finitePeriodicTheory))
      (by rfl) nonzeroForces
  have zeroStateClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .zeroEnergyStateMeansFiniteVolumeUnbroken :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .zeroEnergyStateMeansFiniteVolumeUnbroken
      (.atom (.zeroEnergyStateMeansUnbrokenSupersymmetry
        .finitePeriodicTheory))
      (by rfl) zeroStateUnbroken
  have limitClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .everyFiniteVolumeImpliesInfiniteVolume :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .everyFiniteVolumeImpliesInfiniteVolume
      (.atom
        .everyPeriodicFiniteVolumeZeroEnergyImpliesInfiniteVolumeUnbroken)
      (by rfl) finiteImpliesInfinite
  have zeroIndexClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .zeroIndexInconclusive :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom .zeroIndexInconclusive
      (.atom .zeroIndexIsLogicallyInconclusive)
      (by rfl) zero_index_is_logically_inconclusive

  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
      [.specifyTheory, .choosePeriodicFiniteVolume,
        .pairPositiveEnergyStates, .regularizePeriodicTrace,
        .definePeriodicIndex, .stateAdmissibilityCriterion,
        .stateIndexDeformationInvariance,
        .connectPeriodicVolumesToCalculation,
        .stateNonzeroIndexCriterion, .stateZeroEnergyCriterion,
        .stateInfiniteVolumeLimit, .establishZeroIndexLimitation] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep
        context colors .specifyTheory .theoryScope (by rfl) scopeClaim
    · exact certifyPremiseFreeStep
        context colors .choosePeriodicFiniteVolume
          .periodicFiniteVolumeSetup (by rfl) setupClaim
    · exact certifyPremiseFreeStep
        context colors .pairPositiveEnergyStates
          .positiveEnergyPairing (by rfl) pairingClaim
    · apply stepSound_of_expected_rule
        context colors .regularizePeriodicTrace
          [.periodicFiniteVolumeSetup, .positiveEnergyPairing]
          (by rfl)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .periodicFiniteVolumeSetup
            (.atom .periodicFiniteVolumeIndexSetup)
            (by rfl)
            (premises .periodicFiniteVolumeSetup (by simp))
      have selectedCancellation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .positiveEnergyPairing
            (.atom .positiveEnergyCancellationPrinciple)
            (by rfl)
            (premises .positiveEnergyPairing (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .heatKernelRegularization
          (.atom .periodicHeatKernelIsBetaIndependentAtEveryVolume)
          (by rfl)
          (IndexSystem.periodic_heat_kernel_is_beta_independent_from_setup
            context.system selectedCancellation selectedSetup)
    · apply stepSound_of_expected_rule
        context colors .definePeriodicIndex
          [.periodicFiniteVolumeSetup, .positiveEnergyPairing,
            .heatKernelRegularization]
          (by rfl)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .periodicFiniteVolumeSetup
            (.atom .periodicFiniteVolumeIndexSetup)
            (by rfl)
            (premises .periodicFiniteVolumeSetup (by simp))
      have selectedCancellation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .positiveEnergyPairing
            (.atom .positiveEnergyCancellationPrinciple)
            (by rfl)
            (premises .positiveEnergyPairing (by simp))
      have selectedRegularization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .heatKernelRegularization
            (.atom .periodicHeatKernelIsBetaIndependentAtEveryVolume)
            (by rfl)
            (premises .heatKernelRegularization (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .periodicIndexDefinition
          (.atom .periodicIndexRealizedAtEveryVolume)
          (by rfl)
          (IndexSystem.periodic_index_realized_from_pairing
            context.system selectedCancellation selectedSetup
              selectedRegularization)
    · exact certifyPremiseFreeStep
        context colors .stateAdmissibilityCriterion
          .admissibleDeformationCriterion (by rfl) admissibleClaim
    · exact certifyPremiseFreeStep
        context colors .stateIndexDeformationInvariance
          .indexDeformationInvariance (by rfl) invariantClaim
    · apply stepSound_of_expected_rule
        context colors .connectPeriodicVolumesToCalculation
          [.admissibleDeformationCriterion,
            .indexDeformationInvariance] (by rfl)
      intro premises
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .periodicIndexTransport
          (.conj
            (.atom .admissiblePeriodicDeformationToWeakCoupling)
            (.atom .indexInvariantUnderAdmissibleDeformation))
          (by rfl)
          ⟨PaperArgument.formula_eval_of_claimHolds
              (argument colors) context.interpretAtom
                .admissibleDeformationCriterion
                (.atom .admissiblePeriodicDeformationToWeakCoupling)
                (by rfl)
                (premises .admissibleDeformationCriterion (by simp)),
            PaperArgument.formula_eval_of_claimHolds
              (argument colors) context.interpretAtom
                .indexDeformationInvariance
                (.atom .indexInvariantUnderAdmissibleDeformation)
                (by rfl)
                (premises .indexDeformationInvariance (by simp))⟩
    · apply stepSound_of_expected_rule
        context colors .stateNonzeroIndexCriterion
          [.periodicIndexDefinition] (by rfl)
      intro premises
      have selectedRealization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .periodicIndexDefinition
            (.atom .periodicIndexRealizedAtEveryVolume)
            (by rfl)
            (premises .periodicIndexDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .nonzeroIndexForcesZeroEnergyState
          (.atom (.nonzeroIndexForcesZeroEnergyState
            .finitePeriodicTheory))
          (by rfl) (fun volume nonzero =>
            IndexSystem.nonzero_index_implies_zero_energy_state
              context.system (context.system.periodic volume)
                (selectedRealization volume) nonzero)
    · exact certifyPremiseFreeStep
        context colors .stateZeroEnergyCriterion
          .zeroEnergyStateMeansFiniteVolumeUnbroken
          (by rfl) zeroStateClaim
    · exact certifyPremiseFreeStep
        context colors .stateInfiniteVolumeLimit
          .everyFiniteVolumeImpliesInfiniteVolume (by rfl) limitClaim
    · exact certifyPremiseFreeStep
        context colors .establishZeroIndexLimitation
          .zeroIndexInconclusive (by rfl) zeroIndexClaim
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    (routedArgument colors) context.interpretAtom
      .finiteVolumeIndexLogic finiteVolumeIndexLogicRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        (routedArgument colors) finiteVolumeIndexLogicRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem ordinary_periodic_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (finiteVolumeRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .finiteVolumeIndexLogic)
    (reduction : context.system.PeriodicWeakCouplingReduction)
    (gaugeData : context.system.PeriodicCartanGaugeConstraintData)
    (calculationData :
      context.system.PeriodicZeroModeCalculationData colors)
    (evaluation : context.system.PeriodicCheckedRouteIndexEvaluation) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .ordinaryPeriodicComputation := by
  have reductionContractClaim :=
    atomClaim context colors .periodicReductionContract
      .periodicWeakCouplingReductionContract (by rfl) reduction
  have gaugeContractClaim :=
    atomClaim context colors .periodicGaugeConstraintContract
      .periodicCartanGaugeConstraintContract (by rfl) gaugeData
  have calculationContractClaim :=
    atomClaim context colors .periodicCalculationContract
      (.periodicZeroModeCalculationContract colors) (by rfl)
        calculationData
  have evaluationContractClaim :=
    atomClaim context colors .periodicEvaluationContract
      .periodicZeroModeEvaluationContract (by rfl) evaluation
  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
      [.supplyPeriodicReductionContract,
        .chooseWeakCouplingCalculationPoint,
        .classifyPeriodicFlatConnections, .identifyNonzeroMomentumScale,
        .identifyZeroModeScale, .reduceToPeriodicZeroModes,
        .supplyPeriodicGaugeConstraintContract,
        .identifyPeriodicGaugeShifts,
        .statePeriodicGaussLawConstraint,
        .inferPeriodicCartanVariables,
        .identifyWeylGaugeTransformations,
        .supplyPeriodicCalculationContract,
        .specializeSURank, .computeBosonicZeroModeGroundState,
        .countFermionicCartanPairs, .generateInvariantPairTower,
        .imposeWeylInvariance, .selectTrueInvariantCandidateTower,
        .determineCommonParity,
        .constructPseudoInvariantMultiplet,
        .computeZeroModeChiralChargeSequence,
        .retainWeylSignAmbiguity,
        .supplyPeriodicEvaluationContract,
        .evaluatePeriodicZeroModeIndex, .takePeriodicIndexMagnitude,
        .transportPeriodicIndex,
        .inferPeriodicIndexNonzero, .inferPeriodicZeroEnergyState,
        .extendPeriodicZeroEnergyAcrossVolumes,
        .concludeInfiniteVolumeUnbroken] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context colors
        .supplyPeriodicReductionContract .periodicReductionContract
          (by rfl) reductionContractClaim
    · apply stepSound_of_expected_rule context colors
        .chooseWeakCouplingCalculationPoint
        [.periodicReductionContract] (by rfl)
      intro premises
      have selectedReduction := atomOfPremise context colors
        [.periodicReductionContract] premises .periodicReductionContract
          .periodicWeakCouplingReductionContract (by simp) (by rfl)
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .periodicWeakCoupling
          (.conj
            (.atom (.supersymmetricFiniteVolumeSetup
              .weakCouplingPeriodicTheory))
            (.atom (.weakCouplingAt .weakCouplingPeriodicTheory)))
          (by rfl) ⟨selectedReduction.1, selectedReduction.2.1⟩
    · apply stepSound_of_expected_rule context colors
        .classifyPeriodicFlatConnections [.periodicReductionContract]
          (by rfl)
      intro premises
      have selectedReduction := atomOfPremise context colors
        [.periodicReductionContract] premises .periodicReductionContract
          .periodicWeakCouplingReductionContract (by simp) (by rfl)
      exact atomClaim context colors .periodicFlatConnections
        (.flatConnectionsAreCommutingCartanConstants
          .weakCouplingPeriodicTheory)
        (by rfl) selectedReduction.2.2.1
    · apply stepSound_of_expected_rule context colors
        .identifyNonzeroMomentumScale [.periodicReductionContract]
          (by rfl)
      intro premises
      have selectedReduction := atomOfPremise context colors
        [.periodicReductionContract] premises .periodicReductionContract
          .periodicWeakCouplingReductionContract (by simp) (by rfl)
      exact atomClaim context colors .periodicNonzeroMomentumScale
        (.nonzeroMomentumModesHaveScaleOneOverL
          .weakCouplingPeriodicTheory)
        (by rfl) selectedReduction.2.2.2.1
    · apply stepSound_of_expected_rule context colors
        .identifyZeroModeScale [.periodicReductionContract] (by rfl)
      intro premises
      have selectedReduction := atomOfPremise context colors
        [.periodicReductionContract] premises .periodicReductionContract
          .periodicWeakCouplingReductionContract (by simp) (by rfl)
      exact atomClaim context colors .periodicZeroModeScale
        (.zeroModesHaveScaleGSquaredOverL .weakCouplingPeriodicTheory)
          (by rfl) selectedReduction.2.2.2.2.1
    · apply stepSound_of_expected_rule context colors
        .reduceToPeriodicZeroModes [.periodicReductionContract] (by rfl)
      intro premises
      have selectedReduction := atomOfPremise context colors
        [.periodicReductionContract] premises .periodicReductionContract
          .periodicWeakCouplingReductionContract (by simp) (by rfl)
      exact atomClaim context colors .periodicZeroModeReduction
        (.lowEnergyTheoryIsZeroModeQuantization
          .weakCouplingPeriodicTheory .periodicZeroModeTheory)
          (by rfl) selectedReduction.2.2.2.2.2
    · exact certifyPremiseFreeStep context colors
        .supplyPeriodicGaugeConstraintContract
          .periodicGaugeConstraintContract (by rfl) gaugeContractClaim
    · apply stepSound_of_expected_rule context colors
        .identifyPeriodicGaugeShifts [.periodicGaugeConstraintContract]
          (by rfl)
      intro premises
      have selectedGauge := atomOfPremise context colors
        [.periodicGaugeConstraintContract] premises
          .periodicGaugeConstraintContract
          .periodicCartanGaugeConstraintContract (by simp) (by rfl)
      exact atomClaim context colors .periodicGaugeShifts
        (.periodicGaugeShiftsIdentifyCartanCoordinates
          .periodicZeroModeTheory)
          (by rfl)
          ⟨selectedGauge.1, selectedGauge.2.2.2⟩
    · apply stepSound_of_expected_rule context colors
        .statePeriodicGaussLawConstraint
        [.periodicGaugeConstraintContract] (by rfl)
      intro premises
      have selectedGauge := atomOfPremise context colors
        [.periodicGaugeConstraintContract] premises
          .periodicGaugeConstraintContract
          .periodicCartanGaugeConstraintContract (by simp) (by rfl)
      exact atomClaim context colors .periodicGaussLawConstraint
        (.gaussLawRequiresIdentityConnectedGaugeInvariance
          .periodicZeroModeTheory)
          (by rfl) selectedGauge.2.1
    · apply stepSound_of_expected_rule
        context colors .inferPeriodicCartanVariables
          [.periodicGaugeShifts, .periodicGaussLawConstraint,
            .periodicGaugeConstraintContract] (by rfl)
      intro premises
      have selectedShifts := atomOfPremise context colors
        [.periodicGaugeShifts, .periodicGaussLawConstraint,
          .periodicGaugeConstraintContract] premises .periodicGaugeShifts
          (.periodicGaugeShiftsIdentifyCartanCoordinates
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedGaussLaw := atomOfPremise context colors
        [.periodicGaugeShifts, .periodicGaussLawConstraint,
          .periodicGaugeConstraintContract] premises
          .periodicGaussLawConstraint
          (.gaussLawRequiresIdentityConnectedGaugeInvariance
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedGauge := atomOfPremise context colors
        [.periodicGaugeShifts, .periodicGaussLawConstraint,
          .periodicGaugeConstraintContract] premises
          .periodicGaugeConstraintContract
          .periodicCartanGaugeConstraintContract (by simp) (by rfl)
      exact atomClaim context colors .periodicCartanVariables
        (.cartanZeroModesArePeriodicVariables .periodicZeroModeTheory)
          (by rfl)
          (context.system.toPeriodicIndexData.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles
            _ selectedShifts.1 selectedGaussLaw)
    · apply stepSound_of_expected_rule context colors
        .identifyWeylGaugeTransformations
        [.periodicGaugeConstraintContract] (by rfl)
      intro premises
      have selectedGauge := atomOfPremise context colors
        [.periodicGaugeConstraintContract] premises
          .periodicGaugeConstraintContract
          .periodicCartanGaugeConstraintContract (by simp) (by rfl)
      exact atomClaim context colors .periodicWeylTransformationsConnected
        (.weylTransformationsAreIdentityConnectedGaugeTransformations
          .periodicZeroModeTheory)
          (by rfl) selectedGauge.2.2.1
    · exact certifyPremiseFreeStep context colors
        .supplyPeriodicCalculationContract .periodicCalculationContract
          (by rfl) calculationContractClaim
    · apply stepSound_of_expected_rule context colors .specializeSURank
        [.periodicCalculationContract] (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .suRankRelation
        (.suRankPlusOneEqualsColors colors) (by rfl) selectedCalculation.1
    · apply stepSound_of_expected_rule context colors
        .computeBosonicZeroModeGroundState [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicBosonicGroundState
        (.bosonicZeroModeGroundStateCountEqualsOne
          .periodicZeroModeTheory)
          (by rfl) selectedCalculation.2.1
    · apply stepSound_of_expected_rule context colors
        .countFermionicCartanPairs [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicFermionicPairCount
        (.fermionicCartanZeroModePairCountEqualsRank
          .periodicZeroModeTheory colors)
          (by rfl) selectedCalculation.2.2.1
    · apply stepSound_of_expected_rule context colors
        .generateInvariantPairTower [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicPairCreationTower
        (.cartanPairCreationGeneratesTrueInvariantCandidateTower
          .periodicZeroModeTheory colors)
          (by rfl)
          ⟨InvariantPairTower.cartan_pair_operator_generates_successive_levels
              (context.system.invariantPairTower colors)
              (context.system.suRank colors)
              selectedCalculation.2.2.2.1,
            selectedCalculation.2.2.2.2.2.2⟩
    · apply stepSound_of_expected_rule
        context colors .imposeWeylInvariance
          [.periodicWeylTransformationsConnected,
            .periodicGaussLawConstraint, .periodicGaugeConstraintContract]
          (by rfl)
      intro premises
      have selectedWeyl := atomOfPremise context colors
        [.periodicWeylTransformationsConnected,
          .periodicGaussLawConstraint, .periodicGaugeConstraintContract]
          premises .periodicWeylTransformationsConnected
          (.weylTransformationsAreIdentityConnectedGaugeTransformations
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedGaussLaw := atomOfPremise context colors
        [.periodicWeylTransformationsConnected,
          .periodicGaussLawConstraint, .periodicGaugeConstraintContract]
          premises .periodicGaussLawConstraint
          (.gaussLawRequiresIdentityConnectedGaugeInvariance
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedGauge := atomOfPremise context colors
        [.periodicWeylTransformationsConnected,
          .periodicGaussLawConstraint, .periodicGaugeConstraintContract]
          premises .periodicGaugeConstraintContract
          .periodicCartanGaugeConstraintContract (by simp) (by rfl)
      exact atomClaim context colors .periodicPhysicalWeylInvariance
        (.physicalStatesAreWeylInvariant .periodicZeroModeTheory)
          (by rfl)
          (context.system.toPeriodicIndexData.connected_weyl_representatives_and_gauss_law_derive_physical_invariance
            _ selectedWeyl selectedGaussLaw)
    · apply stepSound_of_expected_rule context colors
        .selectTrueInvariantCandidateTower [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicTrueInvariantCandidateCount
        (.trueInvariantCandidateTowerCountEquals
          .periodicZeroModeTheory colors)
          (by rfl)
          (selectedCalculation.2.2.2.1.trans selectedCalculation.1)
    · apply stepSound_of_expected_rule context colors
        .determineCommonParity [.periodicCalculationContract] (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicCommonParity
        (.trueInvariantCandidateTowerHasCommonFermionParity
          .periodicZeroModeTheory colors)
          (by rfl)
          (InvariantPairTower.cartan_pair_powers_have_common_even_parity
            (context.system.invariantPairTower colors))
    · apply stepSound_of_expected_rule context colors
        .constructPseudoInvariantMultiplet [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicPseudoInvariantMultiplet
        (.pseudoInvariantMultipletRealizesVConstruction
          .periodicZeroModeTheory colors)
          (by rfl)
          ⟨selectedCalculation.2.2.2.2.1,
            selectedCalculation.2.2.2.2.2.2⟩
    · apply stepSound_of_expected_rule context colors
        .computeZeroModeChiralChargeSequence [.periodicCalculationContract]
          (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicChiralChargeSequence
        (.zeroModeTowerHasComputedChiralChargeSequence colors)
          (by rfl)
          (InvariantPairTower.cartan_pair_powers_give_su_chiral_charge_sequence
            (context.system.invariantPairTower colors)
            (context.system.suRank colors) colors
            selectedCalculation.2.2.2.1 selectedCalculation.1)
    · apply stepSound_of_expected_rule context colors
        .retainWeylSignAmbiguity [.periodicCalculationContract] (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.periodicCalculationContract] premises .periodicCalculationContract
          (.periodicZeroModeCalculationContract colors) (by simp) (by rfl)
      exact atomClaim context colors .periodicSignAmbiguity
        (.weylVacuumRepresentationHasUnresolvedSign
          .periodicZeroModeTheory)
          (by rfl) selectedCalculation.2.2.2.2.2.1
    · exact certifyPremiseFreeStep context colors
        .supplyPeriodicEvaluationContract .periodicEvaluationContract
          (by rfl) evaluationContractClaim
    · apply stepSound_of_expected_rule context colors
        .evaluatePeriodicZeroModeIndex
        [.theoryScope, .periodicWeakCoupling,
          .periodicFlatConnections, .periodicNonzeroMomentumScale,
          .periodicZeroModeScale, .periodicZeroModeReduction,
          .periodicGaugeShifts, .periodicGaussLawConstraint,
          .periodicCartanVariables, .periodicWeylTransformationsConnected,
          .periodicPhysicalWeylInvariance, .suRankRelation,
          .periodicBosonicGroundState, .periodicFermionicPairCount,
          .periodicPairCreationTower, .periodicTrueInvariantCandidateCount,
          .periodicCommonParity, .periodicPseudoInvariantMultiplet,
          .periodicSignAmbiguity, .periodicEvaluationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context colors premises
        .theoryScope
          (.theoryIsPureN1SUYangMills colors) (by simp) (by rfl)
      have selectedWeak :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .periodicWeakCoupling
            (.conj
              (.atom (.supersymmetricFiniteVolumeSetup
                .weakCouplingPeriodicTheory))
              (.atom (.weakCouplingAt .weakCouplingPeriodicTheory)))
            (by rfl) (premises .periodicWeakCoupling (by simp))
      have selectedFlat := atomOfPremiseIn context colors premises
        .periodicFlatConnections
          (.flatConnectionsAreCommutingCartanConstants
            .weakCouplingPeriodicTheory)
          (by simp) (by rfl)
      have selectedNonzeroScale := atomOfPremiseIn context colors premises
        .periodicNonzeroMomentumScale
          (.nonzeroMomentumModesHaveScaleOneOverL
            .weakCouplingPeriodicTheory)
          (by simp) (by rfl)
      have selectedZeroScale := atomOfPremiseIn context colors premises
        .periodicZeroModeScale
          (.zeroModesHaveScaleGSquaredOverL .weakCouplingPeriodicTheory)
          (by simp) (by rfl)
      have selectedReduction := atomOfPremiseIn context colors premises
        .periodicZeroModeReduction
          (.lowEnergyTheoryIsZeroModeQuantization
            .weakCouplingPeriodicTheory .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedShifts := atomOfPremiseIn context colors premises
        .periodicGaugeShifts
          (.periodicGaugeShiftsIdentifyCartanCoordinates
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedGaussLaw := atomOfPremiseIn context colors premises
        .periodicGaussLawConstraint
          (.gaussLawRequiresIdentityConnectedGaugeInvariance
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedCartan := atomOfPremiseIn context colors premises
        .periodicCartanVariables
          (.cartanZeroModesArePeriodicVariables .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedWeyl := atomOfPremiseIn context colors premises
        .periodicWeylTransformationsConnected
          (.weylTransformationsAreIdentityConnectedGaugeTransformations
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedPhysicalWeyl := atomOfPremiseIn context colors premises
        .periodicPhysicalWeylInvariance
          (.physicalStatesAreWeylInvariant .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedRank := atomOfPremiseIn context colors premises
        .suRankRelation (.suRankPlusOneEqualsColors colors)
          (by simp) (by rfl)
      have selectedBosonic := atomOfPremiseIn context colors premises
        .periodicBosonicGroundState
          (.bosonicZeroModeGroundStateCountEqualsOne
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedFermionic := atomOfPremiseIn context colors premises
        .periodicFermionicPairCount
          (.fermionicCartanZeroModePairCountEqualsRank
            .periodicZeroModeTheory colors)
          (by simp) (by rfl)
      have selectedPairTower := atomOfPremiseIn context colors premises
        .periodicPairCreationTower
          (.cartanPairCreationGeneratesTrueInvariantCandidateTower
            .periodicZeroModeTheory colors)
          (by simp) (by rfl)
      have selectedTrueCount := atomOfPremiseIn context colors premises
        .periodicTrueInvariantCandidateCount
          (.trueInvariantCandidateTowerCountEquals
            .periodicZeroModeTheory colors)
          (by simp) (by rfl)
      have selectedParity := atomOfPremiseIn context colors premises
        .periodicCommonParity
          (.trueInvariantCandidateTowerHasCommonFermionParity
            .periodicZeroModeTheory colors)
          (by simp) (by rfl)
      have selectedPseudo := atomOfPremiseIn context colors premises
        .periodicPseudoInvariantMultiplet
          (.pseudoInvariantMultipletRealizesVConstruction
            .periodicZeroModeTheory colors)
          (by simp) (by rfl)
      have selectedSign := atomOfPremiseIn context colors premises
        .periodicSignAmbiguity
          (.weylVacuumRepresentationHasUnresolvedSign
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremiseIn context colors premises
        .periodicEvaluationContract
          .periodicZeroModeEvaluationContract (by simp) (by rfl)
      exact atomClaim context colors .calculatedPeriodicIndexBranches
        (.indexEqualsWittenPeriodicBranch
          .weakCouplingPeriodicTheory colors)
          (by rfl)
          (context.system.periodic_graded_sums_determine_reported_branches
            colors selectedRank selectedTrueCount selectedPseudo.1
            (selectedEvaluation colors selectedScope selectedWeak selectedFlat
              selectedNonzeroScale selectedZeroScale selectedReduction
              selectedShifts.1 selectedGaussLaw selectedCartan selectedWeyl
              selectedPhysicalWeyl selectedRank selectedBosonic
              selectedFermionic selectedPairTower.1 selectedTrueCount
              selectedParity selectedPseudo.1 selectedSign))
    · apply stepSound_of_expected_rule
        context colors .takePeriodicIndexMagnitude
          [.calculatedPeriodicIndexBranches] (by rfl)
      intro premises
      have selectedCalculation := atomOfPremise context colors
        [.calculatedPeriodicIndexBranches] premises
          .calculatedPeriodicIndexBranches
          (.indexEqualsWittenPeriodicBranch
            .weakCouplingPeriodicTheory colors)
          (by simp) (by rfl)
      exact atomClaim context colors .calculatedPeriodicIndexMagnitude
        (.indexAbsoluteValueEquals .weakCouplingPeriodicTheory colors)
          (by rfl)
          (IndexSystem.periodic_calculated_index_has_magnitude
            context.system colors selectedCalculation)
    · apply stepSound_of_expected_rule
        context colors .transportPeriodicIndex
          [.periodicFiniteVolumeSetup, .periodicWeakCoupling,
            .periodicIndexTransport, .calculatedPeriodicIndexBranches]
          (by rfl)
      intro premises
      have selectedSetup := atomOfPremise context colors
        [.periodicFiniteVolumeSetup, .periodicWeakCoupling,
          .periodicIndexTransport, .calculatedPeriodicIndexBranches]
          premises .periodicFiniteVolumeSetup
          .periodicFiniteVolumeIndexSetup (by simp) (by rfl)
      have selectedReduction :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .periodicWeakCoupling
            (.conj
              (.atom (.supersymmetricFiniteVolumeSetup
                .weakCouplingPeriodicTheory))
              (.atom (.weakCouplingAt .weakCouplingPeriodicTheory)))
            (by rfl) (premises .periodicWeakCoupling (by simp))
      have selectedTransport :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .periodicIndexTransport
            (.conj
              (.atom .admissiblePeriodicDeformationToWeakCoupling)
              (.atom .indexInvariantUnderAdmissibleDeformation))
            (by rfl) (premises .periodicIndexTransport (by simp))
      have selectedCalculation := atomOfPremise context colors
        [.periodicFiniteVolumeSetup, .periodicWeakCoupling,
          .periodicIndexTransport, .calculatedPeriodicIndexBranches]
          premises .calculatedPeriodicIndexBranches
          (.indexEqualsWittenPeriodicBranch
            .weakCouplingPeriodicTheory colors)
          (by simp) (by rfl)
      exact atomClaim context colors .periodicIndexMagnitudeAllVolumes
        (.indexAbsoluteValueEquals .finitePeriodicTheory colors)
          (by rfl)
          (IndexSystem.periodic_volume_index_has_magnitude
            context.system colors selectedReduction.1
              (fun volume => (selectedSetup volume).1)
                selectedTransport.2 selectedTransport.1
                  selectedCalculation)
    · apply stepSound_of_expected_rule
        context colors .inferPeriodicIndexNonzero
          [.theoryScope, .periodicIndexMagnitudeAllVolumes] (by rfl)
      intro premises
      have selectedScope := atomOfPremise context colors
        [.theoryScope, .periodicIndexMagnitudeAllVolumes] premises
          .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedMagnitude := atomOfPremise context colors
        [.theoryScope, .periodicIndexMagnitudeAllVolumes] premises
          .periodicIndexMagnitudeAllVolumes
          (.indexAbsoluteValueEquals .finitePeriodicTheory colors)
          (by simp) (by rfl)
      exact atomClaim context colors .periodicIndexNonzero
        (.indexIsNonzero .finitePeriodicTheory) (by rfl)
          (fun volume indexZero => by
            rcases selectedScope with ⟨_, colorsAtLeastTwo⟩
            have magnitude := selectedMagnitude volume
            rw [indexZero] at magnitude
            omega)
    · apply stepSound_of_expected_rule
        context colors .inferPeriodicZeroEnergyState
          [.nonzeroIndexForcesZeroEnergyState, .periodicIndexNonzero]
          (by rfl)
      intro premises
      have selectedCriterion := atomOfPremise context colors
        [.nonzeroIndexForcesZeroEnergyState, .periodicIndexNonzero]
          premises .nonzeroIndexForcesZeroEnergyState
          (.nonzeroIndexForcesZeroEnergyState .finitePeriodicTheory)
          (by simp) (by rfl)
      have selectedNonzero := atomOfPremise context colors
        [.nonzeroIndexForcesZeroEnergyState, .periodicIndexNonzero]
          premises .periodicIndexNonzero
          (.indexIsNonzero .finitePeriodicTheory) (by simp) (by rfl)
      exact atomClaim context colors .periodicZeroEnergyState
        (.zeroEnergyStateExists .finitePeriodicTheory) (by rfl)
          (fun volume =>
            selectedCriterion volume (selectedNonzero volume))
    · apply stepSound_of_expected_rule
        context colors .extendPeriodicZeroEnergyAcrossVolumes
          [.periodicZeroEnergyState,
            .zeroEnergyStateMeansFiniteVolumeUnbroken] (by rfl)
      intro premises
      have selectedStates := atomOfPremise context colors
        [.periodicZeroEnergyState,
          .zeroEnergyStateMeansFiniteVolumeUnbroken] premises
          .periodicZeroEnergyState
          (.zeroEnergyStateExists .finitePeriodicTheory) (by simp) (by rfl)
      have selectedCriterion := atomOfPremise context colors
        [.periodicZeroEnergyState,
          .zeroEnergyStateMeansFiniteVolumeUnbroken] premises
          .zeroEnergyStateMeansFiniteVolumeUnbroken
          (.zeroEnergyStateMeansUnbrokenSupersymmetry
            .finitePeriodicTheory)
          (by simp) (by rfl)
      exact atomClaim context colors .periodicGroundEnergyEveryVolume
        .groundStateEnergyIsZeroAtEveryPeriodicVolume (by rfl)
          (fun volume =>
            not_ne_iff.mp (selectedCriterion volume (selectedStates volume)))
    · apply stepSound_of_expected_rule
        context colors .concludeInfiniteVolumeUnbroken
          [.periodicGroundEnergyEveryVolume,
            .everyFiniteVolumeImpliesInfiniteVolume] (by rfl)
      intro premises
      have selectedGroundEnergy := atomOfPremise context colors
        [.periodicGroundEnergyEveryVolume,
          .everyFiniteVolumeImpliesInfiniteVolume] premises
          .periodicGroundEnergyEveryVolume
          .groundStateEnergyIsZeroAtEveryPeriodicVolume (by simp) (by rfl)
      have selectedLimit := atomOfPremise context colors
        [.periodicGroundEnergyEveryVolume,
          .everyFiniteVolumeImpliesInfiniteVolume] premises
          .everyFiniteVolumeImpliesInfiniteVolume
          .everyPeriodicFiniteVolumeZeroEnergyImpliesInfiniteVolumeUnbroken
          (by simp) (by rfl)
      exact atomClaim context colors .infiniteVolumeSupersymmetryUnbroken
        (.supersymmetryIsUnbroken .infiniteVolumeTheory)
          (by rfl) (selectedLimit selectedGroundEnergy)
  have dependencyIds :
      (routedArgument colors).routeDependencyIds
          ordinaryPeriodicComputationRoute =
        [.finiteVolumeIndexLogic] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    (routedArgument colors) context.interpretAtom
      .ordinaryPeriodicComputation ordinaryPeriodicComputationRoute
  · rfl
  · simp [RoutedArgument.routeIds, routedArgument, routes,
      finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
      twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
      electricFluxSectorRefinementRoute,
      chiralVacuumInterpretationRoute]
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact finiteVolumeRoute
  · exact stepsSound
  · set_option maxRecDepth 2000 in
    rfl
  · rfl
  · rfl

theorem twisted_boundary_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (finiteVolumeRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .finiteVolumeIndexLogic)
    (setup : context.system.TwistedFiniteVolumeIndexSetup)
    (sectorData :
      context.system.TwistedSectorRouteCalculationData colors)
    (evaluation : context.system.TwistedCheckedRouteIndexEvaluation)
    (connected : context.system.EveryTwistedVolumeConnectsToCalculation)
    (zeroStateSetsEnergy :
      context.system.ZeroEnergyStateSetsGroundStateEnergy)
    (twistedLargeVolume :
      context.system.TwistedZeroEnergyLimitPrinciple)
    (boundaryIndependence :
      context.system.InfiniteVolumeBoundaryConditionIndependence) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .twistedBoundaryComputation := by
  have zeroStateCriterion :
      context.zeroEnergyStateMeansUnbrokenAt
        .finiteTwistedTheory := by
    intro volume state
    unfold IndexSystem.SupersymmetryBrokenAt
    intro nonzeroEnergy
    exact nonzeroEnergy
      (zeroStateSetsEnergy (context.system.twisted volume) state)
  have finiteSetupContractClaim :=
    atomClaim context colors .twistedFiniteVolumeIndexContract
      .twistedFiniteVolumeIndexSetup (by rfl) setup
  have sectorContractClaim :=
    atomClaim context colors .twistedSectorCalculationContract
      (.twistedSectorRouteCalculationContract colors) (by rfl)
        sectorData
  have evaluationContractClaim :=
    atomClaim context colors .twistedSectorEvaluationContract
      .twistedSectorRouteEvaluationContract (by rfl) evaluation
  have connectedClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .twistedAdmissibleDeformationCriterion :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .twistedAdmissibleDeformationCriterion
      (.atom .admissibleTwistedDeformationToCalculation)
      (by rfl) connected
  have zeroStateCriterionClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .twistedZeroEnergyStateMeansFiniteVolumeUnbroken :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
      (.atom (.zeroEnergyStateMeansUnbrokenSupersymmetry
        .finiteTwistedTheory))
      (by rfl) zeroStateCriterion
  have limitClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .everyTwistedFiniteVolumeImpliesInfiniteVolume :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .everyTwistedFiniteVolumeImpliesInfiniteVolume
      (.atom
        .everyTwistedFiniteVolumeZeroEnergyImpliesTwistedInfiniteVolumeZero)
      (by rfl) twistedLargeVolume
  have boundaryClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .boundaryConditionIndependence :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
      .boundaryConditionIndependence
      (.atom .infiniteVolumePhysicsIndependentOfBoundaryCondition)
      (by rfl) boundaryIndependence
  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
      [.supplyTwistedFiniteVolumeIndexContract,
        .supplyTwistedSectorCalculationContract,
        .supplyTwistedSectorEvaluationContract,
        .chooseTwistedFiniteVolume,
        .connectTwistedVolumesToCalculation, .regularizeTwistedTrace,
        .defineTwistedIndex,
        .eliminateTwistedZeroMode,
        .classifyTwistedZeroEnergyConfigurations,
        .computeOneTwistedSector, .countFixedThetaSectors,
        .sumTwistedSectors, .transportTwistedIndex,
        .stateTwistedNonzeroIndexCriterion,
        .stateTwistedZeroEnergyCriterion,
        .inferTwistedIndexNonzero, .inferTwistedZeroEnergyState,
        .inferTwistedFiniteVolumeUnbroken,
        .extendTwistedZeroEnergyAcrossVolumes,
        .stateTwistedInfiniteVolumeLimit,
        .stateBoundaryConditionIndependence,
        .concludeByTwistedRoute] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact certifyPremiseFreeStep context colors
        .supplyTwistedFiniteVolumeIndexContract
          .twistedFiniteVolumeIndexContract (by rfl)
            finiteSetupContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyTwistedSectorCalculationContract
          .twistedSectorCalculationContract (by rfl)
            sectorContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyTwistedSectorEvaluationContract
          .twistedSectorEvaluationContract (by rfl)
            evaluationContractClaim
    · apply stepSound_of_expected_rule context colors
        .chooseTwistedFiniteVolume
          [.twistedFiniteVolumeIndexContract,
            .twistedSectorCalculationContract] (by rfl)
      intro premises
      have selectedFiniteSetup := atomOfPremise context colors
        [.twistedFiniteVolumeIndexContract,
          .twistedSectorCalculationContract]
          premises .twistedFiniteVolumeIndexContract
          .twistedFiniteVolumeIndexSetup (by simp) (by rfl)
      have selectedSector := atomOfPremise context colors
        [.twistedFiniteVolumeIndexContract,
          .twistedSectorCalculationContract]
          premises .twistedSectorCalculationContract
          (.twistedSectorRouteCalculationContract colors)
          (by simp) (by rfl)
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .twistedFiniteVolumeSetup
          (.conj
            (.atom .twistedFiniteVolumeIndexSetup)
            (.atom (.supersymmetricFiniteVolumeSetup
              .calculableTwistedTheory)))
          (by rfl) ⟨selectedFiniteSetup, selectedSector.1⟩
    · exact certifyPremiseFreeStep context colors
        .connectTwistedVolumesToCalculation
          .twistedAdmissibleDeformationCriterion (by rfl)
            connectedClaim
    · apply stepSound_of_expected_rule
        context colors .regularizeTwistedTrace
          [.twistedFiniteVolumeSetup, .positiveEnergyPairing]
          (by rfl)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedFiniteVolumeSetup
            (.conj
              (.atom .twistedFiniteVolumeIndexSetup)
              (.atom (.supersymmetricFiniteVolumeSetup
                .calculableTwistedTheory)))
            (by rfl) (premises .twistedFiniteVolumeSetup (by simp))
      have selectedCancellation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .positiveEnergyPairing
            (.atom .positiveEnergyCancellationPrinciple)
            (by rfl)
            (premises .positiveEnergyPairing (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .twistedHeatKernelRegularization
          (.atom .twistedHeatKernelIsBetaIndependentAtEveryVolume)
          (by rfl)
          (IndexSystem.twisted_heat_kernel_is_beta_independent_from_setup
            context.system selectedCancellation selectedSetup.1)
    · apply stepSound_of_expected_rule
        context colors .defineTwistedIndex
          [.twistedFiniteVolumeSetup, .positiveEnergyPairing,
            .twistedHeatKernelRegularization]
          (by rfl)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedFiniteVolumeSetup
            (.conj
              (.atom .twistedFiniteVolumeIndexSetup)
              (.atom (.supersymmetricFiniteVolumeSetup
                .calculableTwistedTheory)))
            (by rfl) (premises .twistedFiniteVolumeSetup (by simp))
      have selectedCancellation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .positiveEnergyPairing
            (.atom .positiveEnergyCancellationPrinciple)
            (by rfl) (premises .positiveEnergyPairing (by simp))
      have selectedRegularization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedHeatKernelRegularization
            (.atom .twistedHeatKernelIsBetaIndependentAtEveryVolume)
            (by rfl)
            (premises .twistedHeatKernelRegularization (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .twistedIndexDefinition
          (.atom .twistedIndexRealizedAtEveryVolume)
          (by rfl)
          (IndexSystem.twisted_index_realized_from_pairing
            context.system selectedCancellation selectedSetup.1
              selectedRegularization)
    · apply stepSound_of_expected_rule context colors
        .eliminateTwistedZeroMode [.twistedSectorCalculationContract]
          (by rfl)
      intro premises
      have selectedSector := atomOfPremise context colors
        [.twistedSectorCalculationContract] premises
          .twistedSectorCalculationContract
          (.twistedSectorRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedZeroModeElimination
        (.zeroMomentumGaugeModeIsEliminated .calculableTwistedTheory)
          (by rfl) selectedSector.2.1
    · apply stepSound_of_expected_rule context colors
        .classifyTwistedZeroEnergyConfigurations
          [.twistedZeroModeElimination,
            .twistedSectorCalculationContract] (by rfl)
      intro premises
      have selectedElimination := atomOfPremise context colors
        [.twistedZeroModeElimination, .twistedSectorCalculationContract]
          premises .twistedZeroModeElimination
          (.zeroMomentumGaugeModeIsEliminated .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedSector := atomOfPremise context colors
        [.twistedZeroModeElimination, .twistedSectorCalculationContract]
          premises .twistedSectorCalculationContract
          (.twistedSectorRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedPureGaugeClassification
        (.classicalZeroEnergyConfigurationsArePureGauge
          .calculableTwistedTheory)
          (by rfl) (selectedSector.2.2.1 selectedElimination)
    · apply stepSound_of_expected_rule context colors
        .computeOneTwistedSector
          [.twistedZeroModeElimination,
            .twistedPureGaugeClassification,
            .twistedSectorCalculationContract] (by rfl)
      intro premises
      have selectedElimination := atomOfPremise context colors
        [.twistedZeroModeElimination, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .twistedZeroModeElimination
          (.zeroMomentumGaugeModeIsEliminated .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedClassification := atomOfPremise context colors
        [.twistedZeroModeElimination, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .twistedPureGaugeClassification
          (.classicalZeroEnergyConfigurationsArePureGauge
            .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedSector := atomOfPremise context colors
        [.twistedZeroModeElimination, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .twistedSectorCalculationContract
          (.twistedSectorRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedSectorGroundState
        (.perturbativeSectorHasOneBosonicGroundState
          .calculableTwistedTheory)
          (by rfl)
          (selectedSector.2.2.2.1 selectedElimination
            selectedClassification)
    · apply stepSound_of_expected_rule context colors
        .countFixedThetaSectors
          [.theoryScope, .twistedPureGaugeClassification,
            .twistedSectorCalculationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremise context colors
        [.theoryScope, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedClassification := atomOfPremise context colors
        [.theoryScope, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .twistedPureGaugeClassification
          (.classicalZeroEnergyConfigurationsArePureGauge
            .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedSector := atomOfPremise context colors
        [.theoryScope, .twistedPureGaugeClassification,
          .twistedSectorCalculationContract]
          premises .twistedSectorCalculationContract
          (.twistedSectorRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedSectorCount
        (.fixedThetaSectorCountEquals .calculableTwistedTheory colors)
          (by rfl)
          ⟨selectedSector.2.2.2.2.1 selectedScope selectedClassification,
            selectedSector.2.2.2.2.2⟩
    · apply stepSound_of_expected_rule context colors
        .sumTwistedSectors
          [.theoryScope, .twistedFiniteVolumeSetup,
            .twistedZeroModeElimination,
            .twistedPureGaugeClassification,
            .twistedSectorGroundState, .twistedSectorCount,
            .twistedSectorEvaluationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context colors premises
        .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .twistedFiniteVolumeSetup
            (.conj
              (.atom .twistedFiniteVolumeIndexSetup)
              (.atom (.supersymmetricFiniteVolumeSetup
                .calculableTwistedTheory)))
            (by rfl) (premises .twistedFiniteVolumeSetup (by simp))
      have selectedElimination := atomOfPremiseIn context colors premises
        .twistedZeroModeElimination
          (.zeroMomentumGaugeModeIsEliminated .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedClassification := atomOfPremiseIn context colors premises
        .twistedPureGaugeClassification
          (.classicalZeroEnergyConfigurationsArePureGauge
            .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedGround := atomOfPremiseIn context colors premises
        .twistedSectorGroundState
          (.perturbativeSectorHasOneBosonicGroundState
            .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedCount := atomOfPremiseIn context colors premises
        .twistedSectorCount
          (.fixedThetaSectorCountEquals
            .calculableTwistedTheory colors)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremiseIn context colors premises
        .twistedSectorEvaluationContract
          .twistedSectorRouteEvaluationContract (by simp) (by rfl)
      exact atomClaim context colors .calculatedTwistedIndex
        (.indexEquals .calculableTwistedTheory (Int.ofNat colors))
          (by rfl)
          (selectedEvaluation colors selectedScope selectedSetup.1
            selectedSetup.2 selectedElimination selectedClassification
              selectedGround selectedCount.1)
    · apply stepSound_of_expected_rule
        context colors .transportTwistedIndex
          [.twistedAdmissibleDeformationCriterion,
            .indexDeformationInvariance, .calculatedTwistedIndex]
          (by rfl)
      intro premises
      have selectedConnection :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedAdmissibleDeformationCriterion
            (.atom .admissibleTwistedDeformationToCalculation)
            (by rfl)
            (premises .twistedAdmissibleDeformationCriterion (by simp))
      have selectedInvariant :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .indexDeformationInvariance
            (.atom .indexInvariantUnderAdmissibleDeformation)
            (by rfl)
            (premises .indexDeformationInvariance (by simp))
      have selectedCalculation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .calculatedTwistedIndex
            (.atom (.indexEquals .calculableTwistedTheory
              (Int.ofNat colors)))
            (by rfl) (premises .calculatedTwistedIndex (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .twistedIndexAllVolumes
          (.atom (.indexEquals .finiteTwistedTheory
            (Int.ofNat colors)))
          (by rfl)
          (IndexSystem.twisted_volume_has_calculated_index_value
            context.system colors selectedInvariant selectedConnection
              selectedCalculation)
    · apply stepSound_of_expected_rule
        context colors .stateTwistedNonzeroIndexCriterion
          [.twistedIndexDefinition] (by rfl)
      intro premises
      have selectedRealization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .twistedIndexDefinition
            (.atom .twistedIndexRealizedAtEveryVolume)
            (by rfl) (premises .twistedIndexDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .twistedNonzeroIndexForcesZeroEnergyState
          (.atom (.nonzeroIndexForcesZeroEnergyState
            .finiteTwistedTheory))
          (by rfl) (fun volume nonzero =>
            IndexSystem.nonzero_index_implies_zero_energy_state
              context.system (context.system.twisted volume)
                (selectedRealization volume) nonzero)
    · exact certifyPremiseFreeStep context colors
        .stateTwistedZeroEnergyCriterion
          .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
          (by rfl) zeroStateCriterionClaim
    · apply stepSound_of_expected_rule
        context colors .inferTwistedIndexNonzero
          [.theoryScope, .twistedIndexAllVolumes] (by rfl)
      intro premises
      have selectedScope :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .theoryScope
            (.atom (.theoryIsPureN1SUYangMills colors))
            (by rfl) (premises .theoryScope (by simp))
      have selectedIndex :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .twistedIndexAllVolumes
            (.atom (.indexEquals .finiteTwistedTheory
              (Int.ofNat colors)))
            (by rfl) (premises .twistedIndexAllVolumes (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .twistedIndexNonzero
          (.atom (.indexIsNonzero .finiteTwistedTheory))
          (by rfl) (fun volume => by
            rw [selectedIndex volume]
            have colorsNonzero : colors ≠ 0 := by
              rcases selectedScope with ⟨_, colorsAtLeastTwo⟩
              omega
            simp [colorsNonzero])
    · apply stepSound_of_expected_rule
        context colors .inferTwistedZeroEnergyState
          [.twistedNonzeroIndexForcesZeroEnergyState,
            .twistedIndexNonzero] (by rfl)
      intro premises
      have selectedCriterion :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedNonzeroIndexForcesZeroEnergyState
            (.atom (.nonzeroIndexForcesZeroEnergyState
              .finiteTwistedTheory))
            (by rfl)
            (premises .twistedNonzeroIndexForcesZeroEnergyState (by simp))
      have selectedNonzero :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .twistedIndexNonzero
            (.atom (.indexIsNonzero .finiteTwistedTheory))
            (by rfl) (premises .twistedIndexNonzero (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .twistedZeroEnergyState
          (.atom (.zeroEnergyStateExists .finiteTwistedTheory))
          (by rfl) (fun volume =>
            selectedCriterion volume (selectedNonzero volume))
    · apply stepSound_of_expected_rule
        context colors .inferTwistedFiniteVolumeUnbroken
          [.twistedZeroEnergyState,
            .twistedZeroEnergyStateMeansFiniteVolumeUnbroken]
          (by rfl)
      intro premises
      have selectedStates :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedZeroEnergyState
            (.atom (.zeroEnergyStateExists .finiteTwistedTheory))
            (by rfl) (premises .twistedZeroEnergyState (by simp))
      have selectedCriterion :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
            (.atom (.zeroEnergyStateMeansUnbrokenSupersymmetry
              .finiteTwistedTheory))
            (by rfl)
            (premises
              .twistedZeroEnergyStateMeansFiniteVolumeUnbroken (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .twistedFiniteVolumeUnbroken
          (.atom (.supersymmetryIsUnbroken .finiteTwistedTheory))
          (by rfl) (fun volume =>
            selectedCriterion volume (selectedStates volume))
    · apply stepSound_of_expected_rule
        context colors .extendTwistedZeroEnergyAcrossVolumes
          [.twistedZeroEnergyState,
            .twistedZeroEnergyStateMeansFiniteVolumeUnbroken]
          (by rfl)
      intro premises
      have selectedStates :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedZeroEnergyState
            (.atom (.zeroEnergyStateExists .finiteTwistedTheory))
            (by rfl) (premises .twistedZeroEnergyState (by simp))
      have selectedCriterion :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
            (.atom (.zeroEnergyStateMeansUnbrokenSupersymmetry
              .finiteTwistedTheory))
            (by rfl)
            (premises
              .twistedZeroEnergyStateMeansFiniteVolumeUnbroken (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .twistedGroundEnergyEveryVolume
          (.atom .groundStateEnergyIsZeroAtEveryTwistedVolume)
          (by rfl) (fun volume =>
            not_ne_iff.mp
              (selectedCriterion volume (selectedStates volume)))
    · exact certifyPremiseFreeStep context colors
        .stateTwistedInfiniteVolumeLimit
          .everyTwistedFiniteVolumeImpliesInfiniteVolume
          (by rfl) limitClaim
    · exact certifyPremiseFreeStep context colors
        .stateBoundaryConditionIndependence
          .boundaryConditionIndependence (by rfl) boundaryClaim
    · apply stepSound_of_expected_rule
        context colors .concludeByTwistedRoute
          [.twistedGroundEnergyEveryVolume,
            .everyTwistedFiniteVolumeImpliesInfiniteVolume,
            .boundaryConditionIndependence] (by rfl)
      intro premises
      have selectedGroundEnergy :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .twistedGroundEnergyEveryVolume
            (.atom .groundStateEnergyIsZeroAtEveryTwistedVolume)
            (by rfl)
            (premises .twistedGroundEnergyEveryVolume (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .everyTwistedFiniteVolumeImpliesInfiniteVolume
            (.atom
              .everyTwistedFiniteVolumeZeroEnergyImpliesTwistedInfiniteVolumeZero)
            (by rfl)
            (premises
              .everyTwistedFiniteVolumeImpliesInfiniteVolume (by simp))
      have selectedBoundary :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .boundaryConditionIndependence
            (.atom .infiniteVolumePhysicsIndependentOfBoundaryCondition)
            (by rfl)
            (premises .boundaryConditionIndependence (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .twistedRouteInfiniteVolumeUnbroken
          (.atom (.supersymmetryIsUnbroken .infiniteVolumeTheory))
          (by rfl) (by
            change
              ¬context.system.InfiniteVolumeSupersymmetryBroken
            unfold IndexSystem.InfiniteVolumeSupersymmetryBroken
              PeriodicIndexData.InfiniteVolumeSupersymmetryBroken
            rw [selectedBoundary, selectedLimit selectedGroundEnergy]
            simp)
  have dependencyIds :
      (routedArgument colors).routeDependencyIds
          twistedBoundaryComputationRoute =
        [.finiteVolumeIndexLogic] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    (routedArgument colors) context.interpretAtom
      .twistedBoundaryComputation twistedBoundaryComputationRoute
  · rfl
  · simp [RoutedArgument.routeIds, routedArgument, routes,
      finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
      twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
      electricFluxSectorRefinementRoute,
      chiralVacuumInterpretationRoute]
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact finiteVolumeRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem finite_boundary_condition_scope_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (commutes :
      context.system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
    (broken :
      context.system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
    (twistEnergy :
      context.system.BrokenGlobalSymmetryTwistEnergyPrinciple)
    (realized :
      context.system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume)
    (noZeroStates :
      context.system.NonzeroGroundEnergyExcludesZeroEnergyStates)
    (periodicNonzero :
      context.system.OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .finiteBoundaryConditionScope := by
  have twistEnergyContractClaim :=
    atomClaim context colors .brokenSymmetryTwistEnergyPrinciple
      .brokenGlobalSymmetryTwistEnergyPrinciple (by rfl) twistEnergy
  have commutesClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .commutingGlobalSymmetry :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
        .commutingGlobalSymmetry
        (.atom
          .globalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
        (by rfl) commutes
  have brokenClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .spontaneouslyBrokenGlobalSymmetry :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
        .spontaneouslyBrokenGlobalSymmetry
        (.atom
          .globalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
        (by rfl) broken
  have realizedClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .globalTwistedIndexDefinition :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
        .globalTwistedIndexDefinition
        (.atom .globalSymmetryTwistedIndexIsRealizedAtEveryVolume)
        (by rfl) realized
  have noZeroStatesClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .nonzeroEnergyExcludesZeroStates :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
        .nonzeroEnergyExcludesZeroStates
        (.atom .nonzeroGroundEnergyExcludesZeroEnergyStates)
        (by rfl) noZeroStates
  have periodicNonzeroClaim :
      (argument colors).ClaimHolds context.interpretAtom
        .ordinaryPeriodicIndexCanRemainNonzero :=
    PaperArgument.claimHolds_of_formula
      (argument colors) context.interpretAtom
        .ordinaryPeriodicIndexCanRemainNonzero
        (.atom .ordinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume)
        (by rfl) periodicNonzero
  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
        finiteBoundaryConditionScopeRoute.steps := by
    change (argument colors).StepsSound context.interpretAtom
      [.stateCommutingGlobalSymmetry,
       .stateSpontaneouslyBrokenGlobalSymmetry,
       .supplyBrokenSymmetryTwistEnergyPrinciple,
       .inferBrokenSymmetryTwistEnergy, .defineGlobalTwistedIndex,
       .stateNonzeroEnergyZeroStateCriterion,
       .deriveGlobalTwistedIndexZero,
       .stateOrdinaryPeriodicNonzeroPossibility,
       .deriveFiniteBoundaryIndexDependence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context colors
        .stateCommutingGlobalSymmetry .commutingGlobalSymmetry
          (by rfl) commutesClaim
    · exact certifyPremiseFreeStep context colors
        .stateSpontaneouslyBrokenGlobalSymmetry
          .spontaneouslyBrokenGlobalSymmetry (by rfl) brokenClaim
    · exact certifyPremiseFreeStep context colors
        .supplyBrokenSymmetryTwistEnergyPrinciple
          .brokenSymmetryTwistEnergyPrinciple (by rfl)
            twistEnergyContractClaim
    · apply stepSound_of_expected_rule
        context colors .inferBrokenSymmetryTwistEnergy
          [.commutingGlobalSymmetry,
            .spontaneouslyBrokenGlobalSymmetry,
            .brokenSymmetryTwistEnergyPrinciple] (by rfl)
      intro premises
      have selectedCommutes :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .commutingGlobalSymmetry
            (.atom
              .globalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
            (by rfl)
            (premises .commutingGlobalSymmetry (by simp))
      have selectedBroken :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .spontaneouslyBrokenGlobalSymmetry
            (.atom
              .globalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
            (by rfl)
            (premises .spontaneouslyBrokenGlobalSymmetry (by simp))
      have selectedTwistEnergy := atomOfPremise context colors
        [.commutingGlobalSymmetry,
          .spontaneouslyBrokenGlobalSymmetry,
          .brokenSymmetryTwistEnergyPrinciple] premises
          .brokenSymmetryTwistEnergyPrinciple
          .brokenGlobalSymmetryTwistEnergyPrinciple
          (by simp) (by rfl)
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .brokenSymmetryTwistEnergy
          (.atom .brokenGlobalSymmetryTwistHasNonzeroGroundEnergy)
          (by rfl)
          (context.system
            |>.broken_global_symmetry_twist_has_nonzero_ground_energy
              selectedCommutes selectedBroken selectedTwistEnergy)
    · exact certifyPremiseFreeStep context colors
        .defineGlobalTwistedIndex .globalTwistedIndexDefinition
          (by rfl) realizedClaim
    · exact certifyPremiseFreeStep context colors
        .stateNonzeroEnergyZeroStateCriterion
          .nonzeroEnergyExcludesZeroStates (by rfl) noZeroStatesClaim
    · apply stepSound_of_expected_rule
        context colors .deriveGlobalTwistedIndexZero
          [.brokenSymmetryTwistEnergy,
            .globalTwistedIndexDefinition,
            .nonzeroEnergyExcludesZeroStates] (by rfl)
      intro premises
      have selectedEnergy :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .brokenSymmetryTwistEnergy
            (.atom .brokenGlobalSymmetryTwistHasNonzeroGroundEnergy)
            (by rfl)
            (premises .brokenSymmetryTwistEnergy (by simp))
      have selectedRealization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .globalTwistedIndexDefinition
            (.atom .globalSymmetryTwistedIndexIsRealizedAtEveryVolume)
            (by rfl)
            (premises .globalTwistedIndexDefinition (by simp))
      have selectedNoZeroStates :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .nonzeroEnergyExcludesZeroStates
            (.atom .nonzeroGroundEnergyExcludesZeroEnergyStates)
            (by rfl)
            (premises .nonzeroEnergyExcludesZeroStates (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .globalTwistedIndexZero
          (.atom .globalSymmetryTwistedIndexIsZeroAtEveryVolume)
          (by rfl)
          (context.system
            |>.nonzero_global_symmetry_twist_energy_has_zero_finite_volume_index
              selectedEnergy selectedRealization selectedNoZeroStates)
    · exact certifyPremiseFreeStep context colors
        .stateOrdinaryPeriodicNonzeroPossibility
          .ordinaryPeriodicIndexCanRemainNonzero (by rfl)
            periodicNonzeroClaim
    · apply stepSound_of_expected_rule
        context colors .deriveFiniteBoundaryIndexDependence
          [.globalTwistedIndexZero,
            .ordinaryPeriodicIndexCanRemainNonzero] (by rfl)
      intro premises
      have selectedGlobalZero :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .globalTwistedIndexZero
            (.atom .globalSymmetryTwistedIndexIsZeroAtEveryVolume)
            (by rfl) (premises .globalTwistedIndexZero (by simp))
      have selectedPeriodicNonzero :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .ordinaryPeriodicIndexCanRemainNonzero
            (.atom .ordinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume)
            (by rfl)
            (premises .ordinaryPeriodicIndexCanRemainNonzero (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .finiteBoundaryIndexDependence
          (.atom .finiteVolumeIndexCanDependOnBoundaryCondition)
          (by rfl)
          (context.system.finite_volume_boundary_conditions_can_change_index
            selectedPeriodicNonzero selectedGlobalZero)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    (routedArgument colors) context.interpretAtom
      .finiteBoundaryConditionScope finiteBoundaryConditionScopeRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        (routedArgument colors) finiteBoundaryConditionScopeRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem electric_flux_sector_refinement_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (finiteVolumeRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .finiteVolumeIndexLogic)
    (ordinaryPeriodicRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .ordinaryPeriodicComputation)
    (twistedBoundaryRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .twistedBoundaryComputation)
    (fluxData : context.system.ElectricFluxRouteCalculationData colors)
    (ordinaryEvaluation :
      context.system.OrdinaryElectricFluxCheckedRouteIndexEvaluation)
    (twistedEvaluation :
      context.system.TwistedElectricFluxCheckedRouteIndexEvaluation) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .electricFluxSectorRefinement := by
  have fluxContractClaim :=
    atomClaim context colors .fluxCalculationContract
      (.electricFluxRouteCalculationContract colors) (by rfl) fluxData
  have ordinaryEvaluationContractClaim :=
    atomClaim context colors .ordinaryFluxEvaluationContract
      .ordinaryElectricFluxRouteEvaluationContract (by rfl)
        ordinaryEvaluation
  have twistedEvaluationContractClaim :=
    atomClaim context colors .twistedFluxEvaluationContract
      .twistedElectricFluxRouteEvaluationContract (by rfl)
        twistedEvaluation

  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
      [.supplyFluxCalculationContract,
        .supplyOrdinaryFluxEvaluationContract,
        .supplyTwistedFluxEvaluationContract,
        .stateFluxSupersymmetryCommutation,
        .identifyOrdinaryFluxShiftAction,
        .identifyCartanIndependentZeroWavefunctions,
        .locateOrdinaryZeroFluxSupport,
        .evaluateOrdinaryFluxSectors,
        .identifyTwistedTransverseFluxInvariance,
        .constructTwistedParallelFluxEigenstates,
        .evaluateTwistedFluxSectors] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact certifyPremiseFreeStep context colors
        .supplyFluxCalculationContract .fluxCalculationContract
          (by rfl) fluxContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyOrdinaryFluxEvaluationContract
          .ordinaryFluxEvaluationContract (by rfl)
            ordinaryEvaluationContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyTwistedFluxEvaluationContract
          .twistedFluxEvaluationContract (by rfl)
            twistedEvaluationContractClaim
    · apply stepSound_of_expected_rule context colors
        .stateFluxSupersymmetryCommutation
          [.theoryScope, .fluxCalculationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremise context colors
        [.theoryScope, .fluxCalculationContract] premises
          .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.theoryScope, .fluxCalculationContract] premises
          .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .fluxSupersymmetryCommutation
          (.conj
            (.atom (.electricFluxCommutesWithSupersymmetry
              .periodicZeroModeTheory))
            (.atom (.electricFluxCommutesWithSupersymmetry
              .calculableTwistedTheory)))
          (by rfl) (selectedData.1 selectedScope)
    · apply stepSound_of_expected_rule context colors
        .identifyOrdinaryFluxShiftAction
          [.periodicGaugeShifts, .fluxCalculationContract] (by rfl)
      intro premises
      have selectedShifts := atomOfPremise context colors
        [.periodicGaugeShifts, .fluxCalculationContract] premises
          .periodicGaugeShifts
          (.periodicGaugeShiftsIdentifyCartanCoordinates
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.periodicGaugeShifts, .fluxCalculationContract] premises
          .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .ordinaryFluxShiftAction
        (.electricFluxOperatorsShiftCartanCoordinates
          .periodicZeroModeTheory)
          (by rfl) (selectedData.2.1 selectedShifts.1)
    · apply stepSound_of_expected_rule context colors
        .identifyCartanIndependentZeroWavefunctions
          [.periodicBosonicGroundState, .fluxCalculationContract]
          (by rfl)
      intro premises
      have selectedBosonic := atomOfPremise context colors
        [.periodicBosonicGroundState, .fluxCalculationContract]
          premises .periodicBosonicGroundState
          (.bosonicZeroModeGroundStateCountEqualsOne
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.periodicBosonicGroundState, .fluxCalculationContract]
          premises .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors
        .periodicCartanIndependentWavefunctions
          (.periodicZeroModeWavefunctionsAreCartanIndependent
            .periodicZeroModeTheory)
          (by rfl) (selectedData.2.2.1 selectedBosonic)
    · apply stepSound_of_expected_rule
        context colors .locateOrdinaryZeroFluxSupport
          [.ordinaryFluxShiftAction,
            .periodicCartanIndependentWavefunctions,
            .fluxCalculationContract] (by rfl)
      intro premises
      have selectedShift := atomOfPremise context colors
        [.ordinaryFluxShiftAction,
          .periodicCartanIndependentWavefunctions,
          .fluxCalculationContract]
          premises .ordinaryFluxShiftAction
          (.electricFluxOperatorsShiftCartanCoordinates
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedIndependence := atomOfPremise context colors
        [.ordinaryFluxShiftAction,
          .periodicCartanIndependentWavefunctions,
          .fluxCalculationContract]
          premises .periodicCartanIndependentWavefunctions
          (.periodicZeroModeWavefunctionsAreCartanIndependent
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.ordinaryFluxShiftAction,
          .periodicCartanIndependentWavefunctions,
          .fluxCalculationContract]
          premises .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .ordinaryZeroFluxSupport
        (.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
          .periodicZeroModeTheory)
          (by rfl)
          (selectedData.2.2.2.1 selectedShift selectedIndependence)
    · apply stepSound_of_expected_rule context colors
        .evaluateOrdinaryFluxSectors
          [.theoryScope, .calculatedPeriodicIndexBranches,
            .fluxSupersymmetryCommutation, .ordinaryFluxShiftAction,
            .periodicCartanIndependentWavefunctions,
            .ordinaryZeroFluxSupport, .ordinaryFluxEvaluationContract]
          (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context colors premises
        .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedPeriodic := atomOfPremiseIn context colors premises
        .calculatedPeriodicIndexBranches
          (.indexEqualsWittenPeriodicBranch
            .weakCouplingPeriodicTheory colors)
          (by simp) (by rfl)
      have selectedCommutation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .fluxSupersymmetryCommutation
            (.conj
              (.atom (.electricFluxCommutesWithSupersymmetry
                .periodicZeroModeTheory))
              (.atom (.electricFluxCommutesWithSupersymmetry
                .calculableTwistedTheory)))
            (by rfl)
            (premises .fluxSupersymmetryCommutation (by simp))
      have selectedShift := atomOfPremiseIn context colors premises
        .ordinaryFluxShiftAction
          (.electricFluxOperatorsShiftCartanCoordinates
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedIndependence := atomOfPremiseIn context colors premises
        .periodicCartanIndependentWavefunctions
          (.periodicZeroModeWavefunctionsAreCartanIndependent
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedSupport := atomOfPremiseIn context colors premises
        .ordinaryZeroFluxSupport
          (.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremiseIn context colors premises
        .ordinaryFluxEvaluationContract
          .ordinaryElectricFluxRouteEvaluationContract (by simp) (by rfl)
      exact atomClaim context colors .ordinaryFluxSectorIndices
        (.ordinaryElectricFluxSectorsHaveCalculatedIndices
          .weakCouplingPeriodicTheory colors)
          (by rfl)
          (selectedEvaluation colors selectedScope selectedPeriodic
            selectedCommutation.1 selectedShift selectedIndependence
              selectedSupport)
    · apply stepSound_of_expected_rule context colors
        .identifyTwistedTransverseFluxInvariance
          [.calculatedTwistedIndex, .fluxCalculationContract] (by rfl)
      intro premises
      have selectedTwisted := atomOfPremise context colors
        [.calculatedTwistedIndex, .fluxCalculationContract]
          premises .calculatedTwistedIndex
          (.indexEquals .calculableTwistedTheory (Int.ofNat colors))
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.calculatedTwistedIndex, .fluxCalculationContract]
          premises .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedTransverseFluxInvariance
        (.twistedZeroEnergyStatesAreTransverseFluxInvariant
          .calculableTwistedTheory)
          (by rfl) (selectedData.2.2.2.2.1 selectedTwisted)
    · apply stepSound_of_expected_rule context colors
        .constructTwistedParallelFluxEigenstates
          [.twistedSectorCount, .fluxCalculationContract] (by rfl)
      intro premises
      have selectedCount := atomOfPremise context colors
        [.twistedSectorCount, .fluxCalculationContract]
          premises .twistedSectorCount
          (.fixedThetaSectorCountEquals .calculableTwistedTheory colors)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.twistedSectorCount, .fluxCalculationContract]
          premises .fluxCalculationContract
          (.electricFluxRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .twistedParallelFluxEigenstates
        (.twistedParallelFluxEigenstatesExistForEveryValue
          .calculableTwistedTheory colors)
          (by rfl) (selectedData.2.2.2.2.2 selectedCount.1)
    · apply stepSound_of_expected_rule context colors
        .evaluateTwistedFluxSectors
          [.theoryScope, .calculatedTwistedIndex,
            .fluxSupersymmetryCommutation,
            .twistedTransverseFluxInvariance,
            .twistedParallelFluxEigenstates,
            .twistedFluxEvaluationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context colors premises
        .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedTwisted := atomOfPremiseIn context colors premises
        .calculatedTwistedIndex
          (.indexEquals .calculableTwistedTheory (Int.ofNat colors))
          (by simp) (by rfl)
      have selectedCommutation :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .fluxSupersymmetryCommutation
            (.conj
              (.atom (.electricFluxCommutesWithSupersymmetry
                .periodicZeroModeTheory))
              (.atom (.electricFluxCommutesWithSupersymmetry
                .calculableTwistedTheory)))
            (by rfl)
            (premises .fluxSupersymmetryCommutation (by simp))
      have selectedTransverse := atomOfPremiseIn context colors premises
        .twistedTransverseFluxInvariance
          (.twistedZeroEnergyStatesAreTransverseFluxInvariant
            .calculableTwistedTheory)
          (by simp) (by rfl)
      have selectedParallel := atomOfPremiseIn context colors premises
        .twistedParallelFluxEigenstates
          (.twistedParallelFluxEigenstatesExistForEveryValue
            .calculableTwistedTheory colors)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremiseIn context colors premises
        .twistedFluxEvaluationContract
          .twistedElectricFluxRouteEvaluationContract (by simp) (by rfl)
      exact atomClaim context colors .twistedFluxSectorIndices
        (.twistedElectricFluxSectorsHaveCalculatedIndices
          .calculableTwistedTheory colors)
          (by rfl)
          (selectedEvaluation colors selectedScope selectedTwisted
            selectedCommutation.2 selectedTransverse selectedParallel)
  have dependencyIds :
      (routedArgument colors).routeDependencyIds
          electricFluxSectorRefinementRoute =
        [.finiteVolumeIndexLogic, .ordinaryPeriodicComputation,
          .twistedBoundaryComputation] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    (routedArgument colors) context.interpretAtom
      .electricFluxSectorRefinement electricFluxSectorRefinementRoute
  · rfl
  · simp [RoutedArgument.routeIds, routedArgument, routes,
      finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
      twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
      electricFluxSectorRefinementRoute,
      chiralVacuumInterpretationRoute]
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl | rfl
    · exact finiteVolumeRoute
    · exact ordinaryPeriodicRoute
    · exact twistedBoundaryRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem chiral_vacuum_route_is_semantically_realized
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (finiteVolumeRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .finiteVolumeIndexLogic)
    (ordinaryPeriodicRoute :
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom .ordinaryPeriodicComputation)
    (chiralData :
      context.system.ChiralVacuumRouteCalculationData colors)
    (condensate :
      context.system.gluinoBilinearCondensateIsNonzero colors)
    (vacuumCountEvaluation :
      context.system.ChiralVacuumCountCheckedRouteEvaluation)
    (branchSelection :
      context.system.ChiralBranchSelectionContract)
    (fourierEvaluation :
      context.system.ChiralFourierVacuumCheckedRouteEvaluation)
    (largeVolumeEvaluation :
      context.system.ChiralLargeVolumeIdentificationContract) :
    (routedArgument colors).RouteSemanticallyCertified
      context.interpretAtom .chiralVacuumInterpretation := by
  have chiralContractClaim :=
    atomClaim context colors .chiralCalculationContract
      (.chiralVacuumRouteCalculationContract colors) (by rfl) chiralData
  have vacuumCountEvaluationContractClaim :=
    atomClaim context colors .chiralVacuumCountEvaluationContract
      .chiralVacuumCountRouteEvaluationContract (by rfl)
        vacuumCountEvaluation
  have branchSelectionContractClaim :=
    atomClaim context colors .chiralBranchSelectionContract
      .chiralBranchSelectionRouteContract (by rfl) branchSelection
  have fourierEvaluationContractClaim :=
    atomClaim context colors .chiralFourierEvaluationContract
      .chiralFourierRouteEvaluationContract (by rfl) fourierEvaluation
  have largeVolumeEvaluationContractClaim :=
    atomClaim context colors .chiralLargeVolumeIdentificationContract
      .chiralLargeVolumeIdentificationRouteContract (by rfl)
        largeVolumeEvaluation
  have condensateClaim :=
    atomClaim context colors .gluinoCondensateHypothesis
      (.gluinoBilinearCondensateIsNonzero colors) (by rfl) condensate

  have stepsSound :
      (argument colors).StepsSound context.interpretAtom
      [.supplyChiralCalculationContract,
        .supplyChiralVacuumCountEvaluationContract,
        .supplyChiralBranchSelectionContract,
        .supplyChiralFourierEvaluationContract,
        .supplyChiralLargeVolumeIdentificationContract,
        .boundFiniteVolumeGroundStates,
        .identifyClassicalChiralSymmetry, .calculateChiralAnomaly,
        .hypothesizeGluinoCondensate,
        .inferResidualTwofoldSymmetry, .countChiralVacua,
        .selectTrueInvariantBranch,
        .identifyZeroModeChiralCharges, .formFourierVacuumCandidates,
        .stateLargeVolumeIdentification, .interpretChiralVacua] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context colors
        .supplyChiralCalculationContract .chiralCalculationContract
          (by rfl) chiralContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyChiralVacuumCountEvaluationContract
          .chiralVacuumCountEvaluationContract (by rfl)
            vacuumCountEvaluationContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyChiralBranchSelectionContract
          .chiralBranchSelectionContract (by rfl)
            branchSelectionContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyChiralFourierEvaluationContract
          .chiralFourierEvaluationContract (by rfl)
            fourierEvaluationContractClaim
    · exact certifyPremiseFreeStep context colors
        .supplyChiralLargeVolumeIdentificationContract
          .chiralLargeVolumeIdentificationContract (by rfl)
            largeVolumeEvaluationContractClaim
    · apply stepSound_of_expected_rule
        context colors .boundFiniteVolumeGroundStates
          [.periodicIndexDefinition, .periodicIndexMagnitudeAllVolumes]
          (by rfl)
      intro premises
      have selectedRealization :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .periodicIndexDefinition
            (.atom .periodicIndexRealizedAtEveryVolume)
            (by rfl) (premises .periodicIndexDefinition (by simp))
      have selectedMagnitude :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .periodicIndexMagnitudeAllVolumes
            (.atom (.indexAbsoluteValueEquals .finitePeriodicTheory colors))
            (by rfl)
            (premises .periodicIndexMagnitudeAllVolumes (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .finiteVolumeGroundStateMultiplicity
          (.atom (.finiteVolumeGroundStateCountAtLeast colors))
          (by rfl) (fun volume =>
            IndexSystem.calculated_index_bounds_zero_energy_multiplicity
              context.system (context.system.periodic volume) colors
                (selectedRealization volume) (selectedMagnitude volume))
    · apply stepSound_of_expected_rule context colors
        .identifyClassicalChiralSymmetry
          [.theoryScope, .chiralCalculationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremise context colors
        [.theoryScope, .chiralCalculationContract] premises
          .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.theoryScope, .chiralCalculationContract] premises
          .chiralCalculationContract
          (.chiralVacuumRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .classicalChiralSymmetry
        (.classicalUOneChiralSymmetry colors) (by rfl)
          (selectedData.1 selectedScope)
    · apply stepSound_of_expected_rule context colors
        .calculateChiralAnomaly
          [.classicalChiralSymmetry, .chiralCalculationContract]
          (by rfl)
      intro premises
      have selectedClassical := atomOfPremise context colors
        [.classicalChiralSymmetry, .chiralCalculationContract] premises
          .classicalChiralSymmetry
          (.classicalUOneChiralSymmetry colors) (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.classicalChiralSymmetry, .chiralCalculationContract] premises
          .chiralCalculationContract
          (.chiralVacuumRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .anomalyReducedChiralSymmetry
        (.chiralAnomalyCalculation colors) (by rfl)
          (selectedData.2.1 selectedClassical)
    · exact certifyPremiseFreeStep context colors
        .hypothesizeGluinoCondensate .gluinoCondensateHypothesis
          (by rfl) condensateClaim
    · apply stepSound_of_expected_rule context colors
        .inferResidualTwofoldSymmetry
          [.anomalyReducedChiralSymmetry, .gluinoCondensateHypothesis,
            .chiralCalculationContract] (by rfl)
      intro premises
      have selectedAnomaly := atomOfPremise context colors
        [.anomalyReducedChiralSymmetry, .gluinoCondensateHypothesis,
          .chiralCalculationContract] premises
          .anomalyReducedChiralSymmetry
          (.chiralAnomalyCalculation colors) (by simp) (by rfl)
      have selectedCondensate := atomOfPremise context colors
        [.anomalyReducedChiralSymmetry, .gluinoCondensateHypothesis,
          .chiralCalculationContract] premises
          .gluinoCondensateHypothesis
          (.gluinoBilinearCondensateIsNonzero colors)
          (by simp) (by rfl)
      have selectedData := atomOfPremise context colors
        [.anomalyReducedChiralSymmetry, .gluinoCondensateHypothesis,
          .chiralCalculationContract] premises
          .chiralCalculationContract
          (.chiralVacuumRouteCalculationContract colors)
          (by simp) (by rfl)
      exact atomClaim context colors .residualTwofoldChiralSymmetry
        (.condensateLeavesDiscreteChiralSubgroupOfOrder colors 2)
          (by rfl)
          (selectedData.2.2 selectedAnomaly selectedCondensate)
    · apply stepSound_of_expected_rule
        context colors .countChiralVacua
          [.theoryScope, .anomalyReducedChiralSymmetry,
            .residualTwofoldChiralSymmetry,
            .chiralVacuumCountEvaluationContract] (by rfl)
      intro premises
      have selectedScope := atomOfPremise context colors
        [.theoryScope, .anomalyReducedChiralSymmetry,
          .residualTwofoldChiralSymmetry,
          .chiralVacuumCountEvaluationContract] premises
          .theoryScope (.theoryIsPureN1SUYangMills colors)
          (by simp) (by rfl)
      have selectedAnomaly := atomOfPremise context colors
        [.theoryScope, .anomalyReducedChiralSymmetry,
          .residualTwofoldChiralSymmetry,
          .chiralVacuumCountEvaluationContract] premises
          .anomalyReducedChiralSymmetry
          (.chiralAnomalyCalculation colors) (by simp) (by rfl)
      have selectedResidual := atomOfPremise context colors
        [.theoryScope, .anomalyReducedChiralSymmetry,
          .residualTwofoldChiralSymmetry,
          .chiralVacuumCountEvaluationContract] premises
          .residualTwofoldChiralSymmetry
          (.condensateLeavesDiscreteChiralSubgroupOfOrder colors 2)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremise context colors
        [.theoryScope, .anomalyReducedChiralSymmetry,
          .residualTwofoldChiralSymmetry,
          .chiralVacuumCountEvaluationContract] premises
          .chiralVacuumCountEvaluationContract
          .chiralVacuumCountRouteEvaluationContract
          (by simp) (by rfl)
      exact atomClaim context colors .chiralVacuumCount
        (.infiniteVolumeChiralVacuumCountEquals colors colors)
          (by rfl)
          (selectedEvaluation colors selectedScope selectedAnomaly
            selectedResidual)
    · apply stepSound_of_expected_rule context colors
        .selectTrueInvariantBranch
          [.periodicSignAmbiguity, .chiralBranchSelectionContract]
          (by rfl)
      intro premises
      have selectedSign := atomOfPremise context colors
        [.periodicSignAmbiguity, .chiralBranchSelectionContract]
          premises .periodicSignAmbiguity
          (.weylVacuumRepresentationHasUnresolvedSign
            .periodicZeroModeTheory)
          (by simp) (by rfl)
      have selectedBranch := atomOfPremise context colors
        [.periodicSignAmbiguity, .chiralBranchSelectionContract]
          premises .chiralBranchSelectionContract
          .chiralBranchSelectionRouteContract (by simp) (by rfl)
      exact atomClaim context colors .trueInvariantBranchSelection
        (.trueInvariantBranchSelectedForChiralInterpretation colors)
          (by rfl) (selectedBranch colors selectedSign)
    · apply stepSound_of_expected_rule
        context colors .identifyZeroModeChiralCharges
          [.periodicChiralChargeSequence,
            .trueInvariantBranchSelection] (by rfl)
      intro premises
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom .chiralChargeTower
          (.conj
            (.atom
              (.trueInvariantBranchSelectedForChiralInterpretation colors))
            (.atom (.zeroModeTowerHasComputedChiralChargeSequence colors)))
          (by rfl)
          ⟨PaperArgument.formula_eval_of_claimHolds
              (argument colors) context.interpretAtom
                .trueInvariantBranchSelection
                (.atom
                  (.trueInvariantBranchSelectedForChiralInterpretation
                    colors))
                (by rfl)
                (premises .trueInvariantBranchSelection (by simp)),
            PaperArgument.formula_eval_of_claimHolds
              (argument colors) context.interpretAtom
                .periodicChiralChargeSequence
                (.atom
                  (.zeroModeTowerHasComputedChiralChargeSequence colors))
                (by rfl)
                (premises .periodicChiralChargeSequence (by simp))⟩
    · apply stepSound_of_expected_rule context colors
        .formFourierVacuumCandidates
          [.chiralChargeTower, .chiralVacuumCount,
            .chiralFourierEvaluationContract] (by rfl)
      intro premises
      have selectedChargeTower :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .chiralChargeTower
            (.conj
              (.atom
                (.trueInvariantBranchSelectedForChiralInterpretation
                  colors))
              (.atom
                (.zeroModeTowerHasComputedChiralChargeSequence colors)))
            (by rfl) (premises .chiralChargeTower (by simp))
      have selectedVacuumCount := atomOfPremise context colors
        [.chiralChargeTower, .chiralVacuumCount,
          .chiralFourierEvaluationContract] premises
          .chiralVacuumCount
          (.infiniteVolumeChiralVacuumCountEquals colors colors)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremise context colors
        [.chiralChargeTower, .chiralVacuumCount,
          .chiralFourierEvaluationContract] premises
          .chiralFourierEvaluationContract
          .chiralFourierRouteEvaluationContract (by simp) (by rfl)
      exact atomClaim context colors .chiralFourierVacua
        (.fourierCombinationsHaveVacuumTransformationLaw colors)
          (by rfl)
          (selectedEvaluation colors selectedChargeTower.1
            selectedChargeTower.2 selectedVacuumCount)
    · apply stepSound_of_expected_rule context colors
        .stateLargeVolumeIdentification
          [.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
            .chiralLargeVolumeIdentificationContract] (by rfl)
      intro premises
      have selectedMultiplicity := atomOfPremise context colors
        [.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
          .chiralLargeVolumeIdentificationContract] premises
          .finiteVolumeGroundStateMultiplicity
          (.finiteVolumeGroundStateCountAtLeast colors)
          (by simp) (by rfl)
      have selectedVacuumCount := atomOfPremise context colors
        [.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
          .chiralLargeVolumeIdentificationContract] premises
          .chiralVacuumCount
          (.infiniteVolumeChiralVacuumCountEquals colors colors)
          (by simp) (by rfl)
      have selectedEvaluation := atomOfPremise context colors
        [.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
          .chiralLargeVolumeIdentificationContract] premises
          .chiralLargeVolumeIdentificationContract
          .chiralLargeVolumeIdentificationRouteContract
          (by simp) (by rfl)
      exact atomClaim context colors .largeVolumeVacuumIdentification
        (.finiteVolumeGroundStatesApproachChiralVacua colors)
          (by rfl)
          (selectedEvaluation colors selectedMultiplicity
            selectedVacuumCount)
    · apply stepSound_of_expected_rule
        context colors .interpretChiralVacua
          [.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
            .chiralChargeTower, .chiralFourierVacua,
            .largeVolumeVacuumIdentification] (by rfl)
      intro premises
      have selectedMultiplicity :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .finiteVolumeGroundStateMultiplicity
            (.atom (.finiteVolumeGroundStateCountAtLeast colors))
            (by rfl)
            (premises .finiteVolumeGroundStateMultiplicity (by simp))
      have selectedVacuumCount :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .chiralVacuumCount
            (.atom (.infiniteVolumeChiralVacuumCountEquals colors colors))
            (by rfl) (premises .chiralVacuumCount (by simp))
      have selectedChargeEvidence :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .chiralChargeTower
            (.conj
              (.atom
                (.trueInvariantBranchSelectedForChiralInterpretation
                  colors))
              (.atom
                (.zeroModeTowerHasComputedChiralChargeSequence colors)))
            (by rfl) (premises .chiralChargeTower (by simp))
      have selectedFourier :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom .chiralFourierVacua
            (.atom
              (.fourierCombinationsHaveVacuumTransformationLaw colors))
            (by rfl) (premises .chiralFourierVacua (by simp))
      have selectedIdentification :=
        PaperArgument.formula_eval_of_claimHolds
          (argument colors) context.interpretAtom
            .largeVolumeVacuumIdentification
            (.atom (.finiteVolumeGroundStatesApproachChiralVacua colors))
            (by rfl)
            (premises .largeVolumeVacuumIdentification (by simp))
      exact PaperArgument.claimHolds_of_formula
        (argument colors) context.interpretAtom
          .chiralVacuumInterpretation
          (.atom (.chiralVacuumInterpretationIsSupported colors))
          (by rfl)
          ⟨selectedMultiplicity, selectedVacuumCount,
            ⟨selectedChargeEvidence.1, selectedChargeEvidence.2,
              selectedFourier⟩,
            selectedIdentification⟩
  have dependencyIds :
      (routedArgument colors).routeDependencyIds
          chiralVacuumInterpretationRoute =
        [.ordinaryPeriodicComputation, .finiteVolumeIndexLogic] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    (routedArgument colors) context.interpretAtom
      .chiralVacuumInterpretation chiralVacuumInterpretationRoute
  · rfl
  · simp [RoutedArgument.routeIds, routedArgument, routes,
      finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
      twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
      electricFluxSectorRefinementRoute,
      chiralVacuumInterpretationRoute]
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact ordinaryPeriodicRoute
    · exact finiteVolumeRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- Raw paper-local inputs construct every Witten 1982 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (theoryScope : context.system.PureN1SUTheory colors)
    (periodicSetup : context.system.PeriodicFiniteVolumeIndexSetup)
    (periodicCancellation :
      context.system.PositiveEnergyCancellationPrinciple)
    (periodicConnected :
      context.system.EveryPeriodicVolumeConnectsToCalculation)
    (periodicInvariant :
      context.system.IndexInvariantUnderAdmissibleDeformation)
    (zeroStateSetsEnergy :
      context.system.ZeroEnergyStateSetsGroundStateEnergy)
    (periodicLargeVolume :
      context.system.PeriodicZeroEnergyLimitPrinciple)
    (periodicReduction : context.system.PeriodicWeakCouplingReduction)
    (periodicGaugeData :
      context.system.PeriodicCartanGaugeConstraintData)
    (periodicCalculationData :
      context.system.PeriodicZeroModeCalculationData colors)
    (periodicEvaluation :
      context.system.PeriodicCheckedRouteIndexEvaluation)
    (twistedSetup : context.system.TwistedFiniteVolumeIndexSetup)
    (twistedSectorData :
      context.system.TwistedSectorRouteCalculationData colors)
    (twistedEvaluation :
      context.system.TwistedCheckedRouteIndexEvaluation)
    (twistedConnected :
      context.system.EveryTwistedVolumeConnectsToCalculation)
    (twistedLargeVolume :
      context.system.TwistedZeroEnergyLimitPrinciple)
    (boundaryIndependence :
      context.system.InfiniteVolumeBoundaryConditionIndependence)
    (globalCommutes :
      context.system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
    (globalBroken :
      context.system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
    (twistEnergy :
      context.system.BrokenGlobalSymmetryTwistEnergyPrinciple)
    (globalTwistedRealized :
      context.system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume)
    (noZeroStates :
      context.system.NonzeroGroundEnergyExcludesZeroEnergyStates)
    (periodicNonzero :
      context.system.OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume)
    (fluxData : context.system.ElectricFluxRouteCalculationData colors)
    (ordinaryFluxEvaluation :
      context.system.OrdinaryElectricFluxCheckedRouteIndexEvaluation)
    (twistedFluxEvaluation :
      context.system.TwistedElectricFluxCheckedRouteIndexEvaluation)
    (chiralData :
      context.system.ChiralVacuumRouteCalculationData colors)
    (condensate :
      context.system.gluinoBilinearCondensateIsNonzero colors)
    (vacuumCountEvaluation :
      context.system.ChiralVacuumCountCheckedRouteEvaluation)
    (branchSelection :
      context.system.ChiralBranchSelectionContract)
    (fourierEvaluation :
      context.system.ChiralFourierVacuumCheckedRouteEvaluation)
    (largeVolumeEvaluation :
      context.system.ChiralLargeVolumeIdentificationContract) :
    (routedArgument colors).RoutesSemanticallyCertified
      context.interpretAtom (routedArgument colors).routeIds := by
  have finiteVolumeCertificate :=
    finite_volume_index_logic_route_is_semantically_realized context colors
      theoryScope periodicSetup periodicCancellation periodicConnected
        periodicInvariant zeroStateSetsEnergy periodicLargeVolume
  have ordinaryPeriodicCertificate :=
    ordinary_periodic_route_is_semantically_realized context colors
      finiteVolumeCertificate periodicReduction periodicGaugeData
        periodicCalculationData periodicEvaluation
  have twistedBoundaryCertificate :=
    twisted_boundary_route_is_semantically_realized context colors
      finiteVolumeCertificate twistedSetup twistedSectorData
        twistedEvaluation twistedConnected zeroStateSetsEnergy
          twistedLargeVolume boundaryIndependence
  have finiteBoundaryScopeCertificate :=
    finite_boundary_condition_scope_route_is_semantically_realized
      context colors globalCommutes globalBroken twistEnergy
        globalTwistedRealized noZeroStates periodicNonzero
  have electricFluxCertificate :=
    electric_flux_sector_refinement_route_is_semantically_realized
      context colors finiteVolumeCertificate ordinaryPeriodicCertificate
        twistedBoundaryCertificate fluxData ordinaryFluxEvaluation
          twistedFluxEvaluation
  have chiralVacuumCertificate :=
    chiral_vacuum_route_is_semantically_realized context colors
      finiteVolumeCertificate ordinaryPeriodicCertificate chiralData
        condensate vacuumCountEvaluation branchSelection fourierEvaluation
          largeVolumeEvaluation
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Volume Regime Energy)
    (colors : Nat)
    (theoryScope : context.system.PureN1SUTheory colors)
    (periodicSetup : context.system.PeriodicFiniteVolumeIndexSetup)
    (periodicCancellation :
      context.system.PositiveEnergyCancellationPrinciple)
    (periodicConnected :
      context.system.EveryPeriodicVolumeConnectsToCalculation)
    (periodicInvariant :
      context.system.IndexInvariantUnderAdmissibleDeformation)
    (zeroStateSetsEnergy :
      context.system.ZeroEnergyStateSetsGroundStateEnergy)
    (periodicLargeVolume :
      context.system.PeriodicZeroEnergyLimitPrinciple)
    (periodicReduction : context.system.PeriodicWeakCouplingReduction)
    (periodicGaugeData :
      context.system.PeriodicCartanGaugeConstraintData)
    (periodicCalculationData :
      context.system.PeriodicZeroModeCalculationData colors)
    (periodicEvaluation :
      context.system.PeriodicCheckedRouteIndexEvaluation)
    (twistedSetup : context.system.TwistedFiniteVolumeIndexSetup)
    (twistedSectorData :
      context.system.TwistedSectorRouteCalculationData colors)
    (twistedEvaluation :
      context.system.TwistedCheckedRouteIndexEvaluation)
    (twistedConnected :
      context.system.EveryTwistedVolumeConnectsToCalculation)
    (twistedLargeVolume :
      context.system.TwistedZeroEnergyLimitPrinciple)
    (boundaryIndependence :
      context.system.InfiniteVolumeBoundaryConditionIndependence)
    (globalCommutes :
      context.system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
    (globalBroken :
      context.system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
    (twistEnergy :
      context.system.BrokenGlobalSymmetryTwistEnergyPrinciple)
    (globalTwistedRealized :
      context.system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume)
    (noZeroStates :
      context.system.NonzeroGroundEnergyExcludesZeroEnergyStates)
    (periodicNonzero :
      context.system.OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume)
    (fluxData : context.system.ElectricFluxRouteCalculationData colors)
    (ordinaryFluxEvaluation :
      context.system.OrdinaryElectricFluxCheckedRouteIndexEvaluation)
    (twistedFluxEvaluation :
      context.system.TwistedElectricFluxCheckedRouteIndexEvaluation)
    (chiralData :
      context.system.ChiralVacuumRouteCalculationData colors)
    (condensate :
      context.system.gluinoBilinearCondensateIsNonzero colors)
    (vacuumCountEvaluation :
      context.system.ChiralVacuumCountCheckedRouteEvaluation)
    (branchSelection :
      context.system.ChiralBranchSelectionContract)
    (fourierEvaluation :
      context.system.ChiralFourierVacuumCheckedRouteEvaluation)
    (largeVolumeEvaluation :
      context.system.ChiralLargeVolumeIdentificationContract) :
    ∀ routeId,
      (routedArgument colors).RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context colors theoryScope
      periodicSetup periodicCancellation periodicConnected periodicInvariant
        zeroStateSetsEnergy periodicLargeVolume periodicReduction
          periodicGaugeData periodicCalculationData periodicEvaluation
            twistedSetup twistedSectorData twistedEvaluation
              twistedConnected twistedLargeVolume boundaryIndependence
                globalCommutes globalBroken twistEnergy globalTwistedRealized
                  noZeroStates periodicNonzero fluxData ordinaryFluxEvaluation
                    twistedFluxEvaluation chiralData condensate
                      vacuumCountEvaluation branchSelection fourierEvaluation
                        largeVolumeEvaluation
  intro routeId
  exact routesCertified routeId (by
    cases routeId <;>
      simp [RoutedArgument.routeIds, routedArgument, routes,
        finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
        twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
        electricFluxSectorRefinementRoute,
        chiralVacuumInterpretationRoute])

end SemanticContext

end PhysicsLogic.Papers.WittenIndex1982
