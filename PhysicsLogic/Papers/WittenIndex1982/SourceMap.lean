import PhysicsLogic.Logic.Route

/-!
# Source Map for Witten's 1982 Supersymmetric-Index Argument

This auxiliary file records primary-source provenance and paper order. The
semantic content is implemented separately in `WittenIndex1982.lean`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Logic

inductive SystemStage where
  | infiniteVolumeTheory
  | finitePeriodicTheory
  | weakCouplingPeriodicTheory
  | periodicZeroModeTheory
  | finiteTwistedTheory
  | calculableTwistedTheory
deriving DecidableEq, Repr

inductive BoundaryCondition where
  | ordinaryPeriodic
  | twistedMagneticFlux
deriving DecidableEq, Repr

inductive Atom where
  | theoryIsPureN1SUYangMills (colors : Nat)
  | periodicFiniteVolumeIndexSetup
  | twistedFiniteVolumeIndexSetup
  | supersymmetricFiniteVolumeSetup (stage : SystemStage)
  | positiveEnergyCancellationPrinciple
  | periodicIndexRealizedAtEveryVolume
  | twistedIndexRealizedAtEveryVolume
  | periodicHeatKernelIsBetaIndependentAtEveryVolume
  | twistedHeatKernelIsBetaIndependentAtEveryVolume
  | admissiblePeriodicDeformationToWeakCoupling
  | admissibleTwistedDeformationToCalculation
  | indexInvariantUnderAdmissibleDeformation
  | nonzeroIndexForcesZeroEnergyState (stage : SystemStage)
  | zeroEnergyStateMeansUnbrokenSupersymmetry (stage : SystemStage)
  | everyPeriodicFiniteVolumeZeroEnergyImpliesInfiniteVolumeUnbroken
  | zeroIndexIsLogicallyInconclusive

  | periodicWeakCouplingReductionContract
  | periodicCartanGaugeConstraintContract
  | periodicZeroModeCalculationContract (colors : Nat)
  | periodicZeroModeEvaluationContract
  | twistedSectorRouteCalculationContract (colors : Nat)
  | twistedSectorRouteEvaluationContract
  | weakCouplingAt (stage : SystemStage)
  | flatConnectionsAreCommutingCartanConstants (stage : SystemStage)
  | nonzeroMomentumModesHaveScaleOneOverL (stage : SystemStage)
  | zeroModesHaveScaleGSquaredOverL (stage : SystemStage)
  | lowEnergyTheoryIsZeroModeQuantization
      (source effective : SystemStage)
  | periodicGaugeShiftsIdentifyCartanCoordinates (stage : SystemStage)
  | cartanZeroModesArePeriodicVariables (stage : SystemStage)
  | weylTransformationsAreIdentityConnectedGaugeTransformations
      (stage : SystemStage)
  | gaussLawRequiresIdentityConnectedGaugeInvariance
      (stage : SystemStage)
  | physicalStatesAreWeylInvariant (stage : SystemStage)
  | suRankPlusOneEqualsColors (colors : Nat)
  | bosonicZeroModeGroundStateCountEqualsOne (stage : SystemStage)
  | fermionicCartanZeroModePairCountEqualsRank
      (stage : SystemStage) (colors : Nat)
  | trueInvariantCandidateTowerCountEquals
      (stage : SystemStage) (count : Nat)
  | cartanPairCreationGeneratesTrueInvariantCandidateTower
      (stage : SystemStage) (colors : Nat)
  | trueInvariantCandidateTowerHasCommonFermionParity
      (stage : SystemStage) (colors : Nat)
  | pseudoInvariantMultipletRealizesVConstruction
      (stage : SystemStage) (colors : Nat)
  | weylVacuumRepresentationHasUnresolvedSign (stage : SystemStage)
  | indexEqualsWittenPeriodicBranch
      (stage : SystemStage) (colors : Nat)
  | indexAbsoluteValueEquals (stage : SystemStage) (value : Nat)
  | indexIsNonzero (stage : SystemStage)
  | zeroEnergyStateExists (stage : SystemStage)
  | groundStateEnergyIsZeroAtEveryPeriodicVolume
  | everyTwistedFiniteVolumeZeroEnergyImpliesTwistedInfiniteVolumeZero
  | supersymmetryIsUnbroken (stage : SystemStage)

  | zeroMomentumGaugeModeIsEliminated (stage : SystemStage)
  | classicalZeroEnergyConfigurationsArePureGauge (stage : SystemStage)
  | perturbativeSectorHasOneBosonicGroundState (stage : SystemStage)
  | fixedThetaSectorCountEquals
      (stage : SystemStage) (count : Nat)
  | indexEquals (stage : SystemStage) (value : Int)
  | groundStateEnergyIsZeroAtEveryTwistedVolume
  | infiniteVolumePhysicsIndependentOfBoundaryCondition
  | globalSymmetryCommutesWithSupersymmetryForTwistedVolumes
  | globalSymmetryIsSpontaneouslyBrokenForTwistedVolumes
  | brokenGlobalSymmetryTwistEnergyPrinciple
  | brokenGlobalSymmetryTwistHasNonzeroGroundEnergy
  | globalSymmetryTwistedIndexIsRealizedAtEveryVolume
  | nonzeroGroundEnergyExcludesZeroEnergyStates
  | globalSymmetryTwistedIndexIsZeroAtEveryVolume
  | ordinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume
  | finiteVolumeIndexCanDependOnBoundaryCondition

  | electricFluxRouteCalculationContract (colors : Nat)
  | ordinaryElectricFluxRouteEvaluationContract
  | twistedElectricFluxRouteEvaluationContract
  | electricFluxCommutesWithSupersymmetry (stage : SystemStage)
  | electricFluxOperatorsShiftCartanCoordinates (stage : SystemStage)
  | periodicZeroModeWavefunctionsAreCartanIndependent
      (stage : SystemStage)
  | ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
      (stage : SystemStage)
  | ordinaryElectricFluxSectorsHaveCalculatedIndices
      (stage : SystemStage) (colors : Nat)
  | twistedZeroEnergyStatesAreTransverseFluxInvariant
      (stage : SystemStage)
  | twistedParallelFluxEigenstatesExistForEveryValue
      (stage : SystemStage) (colors : Nat)
  | twistedElectricFluxSectorsHaveCalculatedIndices
      (stage : SystemStage) (colors : Nat)

  | chiralVacuumRouteCalculationContract (colors : Nat)
  | chiralVacuumCountRouteEvaluationContract
  | chiralBranchSelectionRouteContract
  | chiralFourierRouteEvaluationContract
  | chiralLargeVolumeIdentificationRouteContract
  | finiteVolumeGroundStateCountAtLeast (count : Nat)
  | classicalUOneChiralSymmetry (colors : Nat)
  | chiralAnomalyCalculation (colors : Nat)
  | anomalyFreeDiscreteChiralGroupHasOrder (colors order : Nat)
  | gluinoBilinearCondensateIsNonzero (colors : Nat)
  | condensateLeavesDiscreteChiralSubgroupOfOrder (colors order : Nat)
  | infiniteVolumeChiralVacuumCountEquals (colors count : Nat)
  | zeroModeTowerHasComputedChiralChargeSequence (colors : Nat)
  | trueInvariantBranchSelectedForChiralInterpretation (colors : Nat)
  | fourierCombinationsHaveVacuumTransformationLaw (colors : Nat)
  | finiteVolumeGroundStatesApproachChiralVacua (colors : Nat)
  | chiralVacuumInterpretationIsSupported (colors : Nat)
deriving DecidableEq, Repr

inductive ClaimId where
  | theoryScope
  | periodicFiniteVolumeSetup
  | positiveEnergyPairing
  | heatKernelRegularization
  | periodicIndexDefinition
  | admissibleDeformationCriterion
  | indexDeformationInvariance
  | periodicIndexTransport
  | nonzeroIndexForcesZeroEnergyState
  | zeroEnergyStateMeansFiniteVolumeUnbroken
  | everyFiniteVolumeImpliesInfiniteVolume
  | zeroIndexInconclusive

  | periodicReductionContract
  | periodicGaugeConstraintContract
  | periodicCalculationContract
  | periodicEvaluationContract
  | periodicWeakCoupling
  | periodicFlatConnections
  | periodicNonzeroMomentumScale
  | periodicZeroModeScale
  | periodicZeroModeReduction
  | periodicGaugeShifts
  | periodicGaussLawConstraint
  | periodicCartanVariables
  | periodicWeylTransformationsConnected
  | periodicPhysicalWeylInvariance
  | suRankRelation
  | periodicBosonicGroundState
  | periodicFermionicPairCount
  | periodicTrueInvariantCandidateCount
  | periodicPairCreationTower
  | periodicCommonParity
  | periodicPseudoInvariantMultiplet
  | periodicChiralChargeSequence
  | periodicSignAmbiguity
  | calculatedPeriodicIndexBranches
  | calculatedPeriodicIndexMagnitude
  | periodicIndexMagnitudeAllVolumes
  | periodicIndexNonzero
  | periodicZeroEnergyState
  | periodicGroundEnergyEveryVolume
  | infiniteVolumeSupersymmetryUnbroken

  | twistedFiniteVolumeIndexContract
  | twistedSectorCalculationContract
  | twistedSectorEvaluationContract
  | twistedFiniteVolumeSetup
  | twistedHeatKernelRegularization
  | twistedAdmissibleDeformationCriterion
  | twistedIndexDefinition
  | twistedZeroModeElimination
  | twistedPureGaugeClassification
  | twistedSectorGroundState
  | twistedSectorCount
  | calculatedTwistedIndex
  | twistedIndexAllVolumes
  | twistedNonzeroIndexForcesZeroEnergyState
  | twistedZeroEnergyStateMeansFiniteVolumeUnbroken
  | twistedIndexNonzero
  | twistedZeroEnergyState
  | twistedFiniteVolumeUnbroken
  | twistedGroundEnergyEveryVolume
  | everyTwistedFiniteVolumeImpliesInfiniteVolume
  | boundaryConditionIndependence
  | twistedRouteInfiniteVolumeUnbroken
  | commutingGlobalSymmetry
  | spontaneouslyBrokenGlobalSymmetry
  | brokenSymmetryTwistEnergyPrinciple
  | brokenSymmetryTwistEnergy
  | globalTwistedIndexDefinition
  | nonzeroEnergyExcludesZeroStates
  | globalTwistedIndexZero
  | ordinaryPeriodicIndexCanRemainNonzero
  | finiteBoundaryIndexDependence

  | fluxCalculationContract
  | ordinaryFluxEvaluationContract
  | twistedFluxEvaluationContract
  | fluxSupersymmetryCommutation
  | ordinaryFluxShiftAction
  | periodicCartanIndependentWavefunctions
  | ordinaryZeroFluxSupport
  | ordinaryFluxSectorIndices
  | twistedTransverseFluxInvariance
  | twistedParallelFluxEigenstates
  | twistedFluxSectorIndices

  | chiralCalculationContract
  | chiralVacuumCountEvaluationContract
  | chiralBranchSelectionContract
  | chiralFourierEvaluationContract
  | chiralLargeVolumeIdentificationContract
  | finiteVolumeGroundStateMultiplicity
  | classicalChiralSymmetry
  | anomalyReducedChiralSymmetry
  | gluinoCondensateHypothesis
  | residualTwofoldChiralSymmetry
  | chiralVacuumCount
  | trueInvariantBranchSelection
  | chiralChargeTower
  | chiralFourierVacua
  | largeVolumeVacuumIdentification
  | chiralVacuumInterpretation
deriving DecidableEq, Repr

inductive StepId where
  | specifyTheory
  | choosePeriodicFiniteVolume
  | pairPositiveEnergyStates
  | regularizePeriodicTrace
  | definePeriodicIndex
  | stateAdmissibilityCriterion
  | stateIndexDeformationInvariance
  | connectPeriodicVolumesToCalculation
  | stateNonzeroIndexCriterion
  | stateZeroEnergyCriterion
  | stateInfiniteVolumeLimit
  | establishZeroIndexLimitation

  | supplyPeriodicReductionContract
  | supplyPeriodicGaugeConstraintContract
  | supplyPeriodicCalculationContract
  | supplyPeriodicEvaluationContract
  | chooseWeakCouplingCalculationPoint
  | classifyPeriodicFlatConnections
  | identifyNonzeroMomentumScale
  | identifyZeroModeScale
  | reduceToPeriodicZeroModes
  | identifyPeriodicGaugeShifts
  | statePeriodicGaussLawConstraint
  | inferPeriodicCartanVariables
  | identifyWeylGaugeTransformations
  | specializeSURank
  | computeBosonicZeroModeGroundState
  | countFermionicCartanPairs
  | generateInvariantPairTower
  | imposeWeylInvariance
  | selectTrueInvariantCandidateTower
  | determineCommonParity
  | constructPseudoInvariantMultiplet
  | computeZeroModeChiralChargeSequence
  | retainWeylSignAmbiguity
  | evaluatePeriodicZeroModeIndex
  | takePeriodicIndexMagnitude
  | transportPeriodicIndex
  | inferPeriodicIndexNonzero
  | inferPeriodicZeroEnergyState
  | extendPeriodicZeroEnergyAcrossVolumes
  | concludeInfiniteVolumeUnbroken

  | supplyTwistedFiniteVolumeIndexContract
  | supplyTwistedSectorCalculationContract
  | supplyTwistedSectorEvaluationContract
  | chooseTwistedFiniteVolume
  | connectTwistedVolumesToCalculation
  | regularizeTwistedTrace
  | defineTwistedIndex
  | eliminateTwistedZeroMode
  | classifyTwistedZeroEnergyConfigurations
  | computeOneTwistedSector
  | countFixedThetaSectors
  | sumTwistedSectors
  | transportTwistedIndex
  | stateTwistedNonzeroIndexCriterion
  | stateTwistedZeroEnergyCriterion
  | inferTwistedIndexNonzero
  | inferTwistedZeroEnergyState
  | inferTwistedFiniteVolumeUnbroken
  | extendTwistedZeroEnergyAcrossVolumes
  | stateTwistedInfiniteVolumeLimit
  | stateBoundaryConditionIndependence
  | concludeByTwistedRoute
  | stateCommutingGlobalSymmetry
  | stateSpontaneouslyBrokenGlobalSymmetry
  | supplyBrokenSymmetryTwistEnergyPrinciple
  | inferBrokenSymmetryTwistEnergy
  | defineGlobalTwistedIndex
  | stateNonzeroEnergyZeroStateCriterion
  | deriveGlobalTwistedIndexZero
  | stateOrdinaryPeriodicNonzeroPossibility
  | deriveFiniteBoundaryIndexDependence

  | supplyFluxCalculationContract
  | supplyOrdinaryFluxEvaluationContract
  | supplyTwistedFluxEvaluationContract
  | stateFluxSupersymmetryCommutation
  | identifyOrdinaryFluxShiftAction
  | identifyCartanIndependentZeroWavefunctions
  | locateOrdinaryZeroFluxSupport
  | evaluateOrdinaryFluxSectors
  | identifyTwistedTransverseFluxInvariance
  | constructTwistedParallelFluxEigenstates
  | evaluateTwistedFluxSectors

  | supplyChiralCalculationContract
  | supplyChiralVacuumCountEvaluationContract
  | supplyChiralBranchSelectionContract
  | supplyChiralFourierEvaluationContract
  | supplyChiralLargeVolumeIdentificationContract
  | boundFiniteVolumeGroundStates
  | identifyClassicalChiralSymmetry
  | calculateChiralAnomaly
  | hypothesizeGluinoCondensate
  | inferResidualTwofoldSymmetry
  | countChiralVacua
  | selectTrueInvariantBranch
  | identifyZeroModeChiralCharges
  | formFourierVacuumCandidates
  | stateLargeVolumeIdentification
  | interpretChiralVacua
deriving DecidableEq, Repr

def stepConclusion : StepId → ClaimId
  | .specifyTheory => .theoryScope
  | .choosePeriodicFiniteVolume => .periodicFiniteVolumeSetup
  | .pairPositiveEnergyStates => .positiveEnergyPairing
  | .regularizePeriodicTrace => .heatKernelRegularization
  | .definePeriodicIndex => .periodicIndexDefinition
  | .stateAdmissibilityCriterion => .admissibleDeformationCriterion
  | .stateIndexDeformationInvariance => .indexDeformationInvariance
  | .connectPeriodicVolumesToCalculation => .periodicIndexTransport
  | .stateNonzeroIndexCriterion => .nonzeroIndexForcesZeroEnergyState
  | .stateZeroEnergyCriterion => .zeroEnergyStateMeansFiniteVolumeUnbroken
  | .stateInfiniteVolumeLimit => .everyFiniteVolumeImpliesInfiniteVolume
  | .establishZeroIndexLimitation => .zeroIndexInconclusive
  | .supplyPeriodicReductionContract => .periodicReductionContract
  | .supplyPeriodicGaugeConstraintContract =>
      .periodicGaugeConstraintContract
  | .supplyPeriodicCalculationContract => .periodicCalculationContract
  | .supplyPeriodicEvaluationContract => .periodicEvaluationContract
  | .chooseWeakCouplingCalculationPoint => .periodicWeakCoupling
  | .classifyPeriodicFlatConnections => .periodicFlatConnections
  | .identifyNonzeroMomentumScale => .periodicNonzeroMomentumScale
  | .identifyZeroModeScale => .periodicZeroModeScale
  | .reduceToPeriodicZeroModes => .periodicZeroModeReduction
  | .identifyPeriodicGaugeShifts => .periodicGaugeShifts
  | .statePeriodicGaussLawConstraint => .periodicGaussLawConstraint
  | .inferPeriodicCartanVariables => .periodicCartanVariables
  | .identifyWeylGaugeTransformations =>
      .periodicWeylTransformationsConnected
  | .specializeSURank => .suRankRelation
  | .computeBosonicZeroModeGroundState => .periodicBosonicGroundState
  | .countFermionicCartanPairs => .periodicFermionicPairCount
  | .generateInvariantPairTower => .periodicPairCreationTower
  | .imposeWeylInvariance => .periodicPhysicalWeylInvariance
  | .selectTrueInvariantCandidateTower =>
      .periodicTrueInvariantCandidateCount
  | .determineCommonParity => .periodicCommonParity
  | .constructPseudoInvariantMultiplet =>
      .periodicPseudoInvariantMultiplet
  | .computeZeroModeChiralChargeSequence =>
      .periodicChiralChargeSequence
  | .retainWeylSignAmbiguity => .periodicSignAmbiguity
  | .evaluatePeriodicZeroModeIndex => .calculatedPeriodicIndexBranches
  | .takePeriodicIndexMagnitude => .calculatedPeriodicIndexMagnitude
  | .transportPeriodicIndex => .periodicIndexMagnitudeAllVolumes
  | .inferPeriodicIndexNonzero => .periodicIndexNonzero
  | .inferPeriodicZeroEnergyState => .periodicZeroEnergyState
  | .extendPeriodicZeroEnergyAcrossVolumes => .periodicGroundEnergyEveryVolume
  | .concludeInfiniteVolumeUnbroken => .infiniteVolumeSupersymmetryUnbroken
  | .supplyTwistedFiniteVolumeIndexContract =>
      .twistedFiniteVolumeIndexContract
  | .supplyTwistedSectorCalculationContract =>
      .twistedSectorCalculationContract
  | .supplyTwistedSectorEvaluationContract =>
      .twistedSectorEvaluationContract
  | .chooseTwistedFiniteVolume => .twistedFiniteVolumeSetup
  | .connectTwistedVolumesToCalculation =>
      .twistedAdmissibleDeformationCriterion
  | .regularizeTwistedTrace => .twistedHeatKernelRegularization
  | .defineTwistedIndex => .twistedIndexDefinition
  | .eliminateTwistedZeroMode => .twistedZeroModeElimination
  | .classifyTwistedZeroEnergyConfigurations =>
      .twistedPureGaugeClassification
  | .computeOneTwistedSector => .twistedSectorGroundState
  | .countFixedThetaSectors => .twistedSectorCount
  | .sumTwistedSectors => .calculatedTwistedIndex
  | .transportTwistedIndex => .twistedIndexAllVolumes
  | .stateTwistedNonzeroIndexCriterion =>
      .twistedNonzeroIndexForcesZeroEnergyState
  | .stateTwistedZeroEnergyCriterion =>
      .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
  | .inferTwistedIndexNonzero => .twistedIndexNonzero
  | .inferTwistedZeroEnergyState => .twistedZeroEnergyState
  | .inferTwistedFiniteVolumeUnbroken => .twistedFiniteVolumeUnbroken
  | .extendTwistedZeroEnergyAcrossVolumes =>
      .twistedGroundEnergyEveryVolume
  | .stateTwistedInfiniteVolumeLimit =>
      .everyTwistedFiniteVolumeImpliesInfiniteVolume
  | .stateBoundaryConditionIndependence => .boundaryConditionIndependence
  | .concludeByTwistedRoute => .twistedRouteInfiniteVolumeUnbroken
  | .stateCommutingGlobalSymmetry => .commutingGlobalSymmetry
  | .stateSpontaneouslyBrokenGlobalSymmetry =>
      .spontaneouslyBrokenGlobalSymmetry
  | .supplyBrokenSymmetryTwistEnergyPrinciple =>
      .brokenSymmetryTwistEnergyPrinciple
  | .inferBrokenSymmetryTwistEnergy => .brokenSymmetryTwistEnergy
  | .defineGlobalTwistedIndex => .globalTwistedIndexDefinition
  | .stateNonzeroEnergyZeroStateCriterion =>
      .nonzeroEnergyExcludesZeroStates
  | .deriveGlobalTwistedIndexZero => .globalTwistedIndexZero
  | .stateOrdinaryPeriodicNonzeroPossibility =>
      .ordinaryPeriodicIndexCanRemainNonzero
  | .deriveFiniteBoundaryIndexDependence =>
      .finiteBoundaryIndexDependence
  | .supplyFluxCalculationContract => .fluxCalculationContract
  | .supplyOrdinaryFluxEvaluationContract =>
      .ordinaryFluxEvaluationContract
  | .supplyTwistedFluxEvaluationContract =>
      .twistedFluxEvaluationContract
  | .stateFluxSupersymmetryCommutation =>
      .fluxSupersymmetryCommutation
  | .identifyOrdinaryFluxShiftAction => .ordinaryFluxShiftAction
  | .identifyCartanIndependentZeroWavefunctions =>
      .periodicCartanIndependentWavefunctions
  | .locateOrdinaryZeroFluxSupport => .ordinaryZeroFluxSupport
  | .evaluateOrdinaryFluxSectors => .ordinaryFluxSectorIndices
  | .identifyTwistedTransverseFluxInvariance =>
      .twistedTransverseFluxInvariance
  | .constructTwistedParallelFluxEigenstates =>
      .twistedParallelFluxEigenstates
  | .evaluateTwistedFluxSectors => .twistedFluxSectorIndices
  | .supplyChiralCalculationContract => .chiralCalculationContract
  | .supplyChiralVacuumCountEvaluationContract =>
      .chiralVacuumCountEvaluationContract
  | .supplyChiralBranchSelectionContract =>
      .chiralBranchSelectionContract
  | .supplyChiralFourierEvaluationContract =>
      .chiralFourierEvaluationContract
  | .supplyChiralLargeVolumeIdentificationContract =>
      .chiralLargeVolumeIdentificationContract
  | .boundFiniteVolumeGroundStates => .finiteVolumeGroundStateMultiplicity
  | .identifyClassicalChiralSymmetry => .classicalChiralSymmetry
  | .calculateChiralAnomaly => .anomalyReducedChiralSymmetry
  | .hypothesizeGluinoCondensate => .gluinoCondensateHypothesis
  | .inferResidualTwofoldSymmetry => .residualTwofoldChiralSymmetry
  | .countChiralVacua => .chiralVacuumCount
  | .selectTrueInvariantBranch => .trueInvariantBranchSelection
  | .identifyZeroModeChiralCharges => .chiralChargeTower
  | .formFourierVacuumCandidates => .chiralFourierVacua
  | .stateLargeVolumeIdentification => .largeVolumeVacuumIdentification
  | .interpretChiralVacua => .chiralVacuumInterpretation

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work := "E. Witten, Constraints on Supersymmetry Breaking (1982)"
    locator := locator
    relation := relation }

def section2 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("sec. 2, pp. 254-260, " ++ locator) relation

def section7 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("sec. 7, pp. 283-290, " ++ locator) relation

def section8 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("sec. 8, pp. 290-300, " ++ locator) relation

def claims (colors : Nat) : List (Claim ClaimId Atom) :=
  [ { id := .theoryScope
      formula := .atom (.theoryIsPureN1SUYangMills colors)
      role := .setupPremise
      sources := [section7 "minimal supersymmetric SU(N) gauge theory, eqs. (43)-(44)"
        .normalizedStatement] },
    { id := .periodicFiniteVolumeSetup
      formula := .atom .periodicFiniteVolumeIndexSetup
      role := .setupPremise
      sources := [section2 "finite volume with matching supersymmetric periodic boundary conditions"
        .normalizedStatement] },
    { id := .positiveEnergyPairing
      formula := .atom .positiveEnergyCancellationPrinciple
      role := .intermediate
      sources := [section2 "positive-energy Bose-Fermi pairing, eqs. (1)-(3)"
        .normalizedStatement] },
    { id := .heatKernelRegularization
      formula := .atom .periodicHeatKernelIsBetaIndependentAtEveryVolume
      role := .intermediate
      sources := [section2 "Tr((-1)^F exp(-beta H)) after eq. (4)"
        .directStatement] },
    { id := .periodicIndexDefinition
      formula := .atom .periodicIndexRealizedAtEveryVolume
      role := .termDefinition
      sources := [section2 "Tr(-1)^F = n_B(E=0)-n_F(E=0), eq. (4)"
        .directStatement] },
    { id := .admissibleDeformationCriterion
      formula := .atom .admissiblePeriodicDeformationToWeakCoupling
      role := .setupPremise
      sources := [section2 "large-field asymptotics and states entering from infinity"
        .normalizedStatement] },
    { id := .indexDeformationInvariance
      formula := .atom .indexInvariantUnderAdmissibleDeformation
      role := .intermediate
      sources := [section2 "index invariance under gentle parameter changes"
        .normalizedStatement] },
    { id := .periodicIndexTransport
      formula := .conj
        (.atom .admissiblePeriodicDeformationToWeakCoupling)
        (.atom .indexInvariantUnderAdmissibleDeformation)
      role := .intermediate
      sources := [section2 "calculate in a convenient small-volume, weak-coupling limit"
        .normalizedStatement] },
    { id := .nonzeroIndexForcesZeroEnergyState
      formula := .atom
        (.nonzeroIndexForcesZeroEnergyState .finitePeriodicTheory)
      role := .intermediate
      sources := [section2 "property (ii) following figs. 2-3"
        .directStatement] },
    { id := .zeroEnergyStateMeansFiniteVolumeUnbroken
      formula := .atom
        (.zeroEnergyStateMeansUnbrokenSupersymmetry .finitePeriodicTheory)
      role := .intermediate
      sources := [section2 "zero-energy state implies unbroken supersymmetry"
        .normalizedStatement] },
    { id := .everyFiniteVolumeImpliesInfiniteVolume
      formula := .atom
        .everyPeriodicFiniteVolumeZeroEnergyImpliesInfiniteVolumeUnbroken
      role := .intermediate
      sources := [section2 "large-volume limit of E(V)=0"
        .directStatement] },
    { id := .zeroIndexInconclusive
      formula := .atom .zeroIndexIsLogicallyInconclusive
      role := .interpretation
      sources := [section2 "alternatives (A) and (B), p. 257"
        .directStatement] },

    { id := .periodicReductionContract
      formula := .atom .periodicWeakCouplingReductionContract
      role := .intermediate
      sources := [section8
        "retain the weak-coupling setup, flat-connection reduction, momentum scales, and zero-mode reduction as one explicit calculation package"
        .normalizedStatement] },
    { id := .periodicGaugeConstraintContract
      formula := .atom .periodicCartanGaugeConstraintContract
      role := .intermediate
      sources := [section8
        "retain the exact c_i -> c_i + 2*pi/L gauge shift, gauge-orbit wavefunction identification, Gauss-law constraint, Weyl connection, and their two consequence bridges as one explicit gauge package"
        .normalizedStatement] },
    { id := .periodicCalculationContract
      formula := .atom (.periodicZeroModeCalculationContract colors)
      role := .intermediate
      sources := [section8
        "retain the rank, bosonic and fermionic counts, pair tower, U^(r+1)=0, UV=VU=0, V^2 proportional to U^r, two-spinor cubic exclusion, pseudo-invariant branch, and unresolved Weyl sign as one explicit zero-mode package"
        .normalizedStatement] },
    { id := .periodicEvaluationContract
      formula := .atom .periodicZeroModeEvaluationContract
      role := .intermediate
      sources := [section8
        "retain the deferred Cartan-Weyl zero-mode evaluation as an explicit branch-valued calculation contract"
        .normalizedStatement] },
    { id := .periodicWeakCoupling
      formula := .conj
        (.atom (.supersymmetricFiniteVolumeSetup
          .weakCouplingPeriodicTheory))
        (.atom (.weakCouplingAt .weakCouplingPeriodicTheory))
      role := .setupPremise
      sources := [section8 "g^2 << 1, pp. 291 and 294"
        .directStatement] },
    { id := .periodicFlatConnections
      formula := .atom
        (.flatConnectionsAreCommutingCartanConstants
          .weakCouplingPeriodicTheory)
      role := .intermediate
      sources := [section8 "flat fields reduce to commuting Cartan constants, eqs. (63), (71)"
        .normalizedStatement] },
    { id := .periodicNonzeroMomentumScale
      formula := .atom
        (.nonzeroMomentumModesHaveScaleOneOverL .weakCouplingPeriodicTheory)
      role := .intermediate
      sources := [section8 "nonzero-momentum energy scale 1/L, p. 294"
        .directStatement] },
    { id := .periodicZeroModeScale
      formula := .atom
        (.zeroModesHaveScaleGSquaredOverL .weakCouplingPeriodicTheory)
      role := .intermediate
      sources := [section8 "zero-mode excitation scale g^2/L, pp. 291, 293-294"
        .directStatement] },
    { id := .periodicZeroModeReduction
      formula := .atom
        (.lowEnergyTheoryIsZeroModeQuantization
          .weakCouplingPeriodicTheory .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "Born-Oppenheimer quantization of c and epsilon zero modes"
        .normalizedStatement] },
    { id := .periodicGaugeShifts
      formula := .atom
        (.periodicGaugeShiftsIdentifyCartanCoordinates
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "periodic gauge transformations shift c_i by 2*pi/L and physical wavefunctions identify the translated orbit, eq. (66), pp. 291-292"
        .directStatement] },
    { id := .periodicGaussLawConstraint
      formula := .atom
        (.gaussLawRequiresIdentityConnectedGaugeInvariance
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "Gauss' law requires invariance under identity-connected gauge transformations, pp. 292-293"
        .directStatement] },
    { id := .periodicCartanVariables
      formula := .atom
        (.cartanZeroModesArePeriodicVariables .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "the c_i must be regarded as periodic variables, p. 292"
        .directStatement] },
    { id := .periodicWeylTransformationsConnected
      formula := .atom
        (.weylTransformationsAreIdentityConnectedGaugeTransformations
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "Weyl transformations are global gauge transformations connected to the identity, p. 295"
        .directStatement] },
    { id := .periodicPhysicalWeylInvariance
      formula := .atom
        (.physicalStatesAreWeylInvariant .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "physical states must be Weyl invariant, p. 295"
        .directStatement] },
    { id := .suRankRelation
      formula := .atom (.suRankPlusOneEqualsColors colors)
      role := .intermediate
      sources := [section8 "rank(SU(N))=N-1, p. 295"
        .directStatement] },
    { id := .periodicBosonicGroundState
      formula := .atom
        (.bosonicZeroModeGroundStateCountEqualsOne .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "constant bosonic wavefunction is the unique zero-energy ground state"
        .directStatement] },
    { id := .periodicFermionicPairCount
      formula := .atom
        (.fermionicCartanZeroModePairCountEqualsRank
          .periodicZeroModeTheory colors)
      role := .intermediate
      sources := [section8 "two spin states for each of r Cartan labels, p. 295"
        .normalizedStatement] },
    { id := .periodicTrueInvariantCandidateCount
      formula := .atom
        (.trueInvariantCandidateTowerCountEquals
          .periodicZeroModeTheory colors)
      role := .intermediate
      sources :=
        [section8
          "if |Omega> is true-invariant, the candidates |Omega>,U|Omega>,...,U^r|Omega> give r+1 physical invariants"
          .directStatement] },
    { id := .periodicPairCreationTower
      formula := .atom
        (.cartanPairCreationGeneratesTrueInvariantCandidateTower
          .periodicZeroModeTheory colors)
      role := .intermediate
      sources :=
        [section8 "U^p|Omega> for p=0,...,r, termination U^(r+1)=0, UV=VU=0, and the forbidden cubic invariant from two spinor components, p. 296"
          .directStatement] },
    { id := .periodicCommonParity
      formula := .atom
        (.trueInvariantCandidateTowerHasCommonFermionParity
          .periodicZeroModeTheory colors)
      role := .intermediate
      sources := [section8 "the U-generated true-invariant candidates are all bosonic"
        .directStatement] },
    { id := .periodicPseudoInvariantMultiplet
      formula := .atom
        (.pseudoInvariantMultipletRealizesVConstruction
          .periodicZeroModeTheory colors)
      role := .intermediate
      sources :=
        [section8
          "if |Omega> is pseudo-invariant, V|Omega> supplies r+1 true invariants of spin r/2, V^2 has the surviving U^r grade, and the alternate common sign remains unresolved"
          .directStatement] },
    { id := .periodicChiralChargeSequence
      formula := .atom
        (.zeroModeTowerHasComputedChiralChargeSequence colors)
      role := .evidence
      sources := [section8 "computed chiralities 0,2,...,2N-2 of the zero-mode tower"
        .directStatement] },
    { id := .periodicSignAmbiguity
      formula := .atom
        (.weylVacuumRepresentationHasUnresolvedSign
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "true-invariant versus pseudo-invariant vacuum ambiguity"
        .directStatement] },
    { id := .calculatedPeriodicIndexMagnitude
      formula := .atom
        (.indexAbsoluteValueEquals .weakCouplingPeriodicTheory colors)
      role := .intermediate
      sources := [section8 "both branches have |Tr(-1)^F|=r+1=N"
        .normalizedStatement] },
    { id := .calculatedPeriodicIndexBranches
      formula := .atom
        (.indexEqualsWittenPeriodicBranch
          .weakCouplingPeriodicTheory colors)
      role := .intermediate
      sources := [section8 "U/V graded sums on pp. 293-296; retain reported V grading: p. 296 prints (-1)^(r+1)(r+1), inconsistent at rank one with p. 294's -2; common magnitude r+1 is unaffected"
        .normalizedStatement] },
    { id := .periodicIndexMagnitudeAllVolumes
      formula := .atom
        (.indexAbsoluteValueEquals .finitePeriodicTheory colors)
      role := .intermediate
      sources := [section2 "parameter invariance transports the calculable value"
        .normalizedStatement] },
    { id := .periodicIndexNonzero
      formula := .atom (.indexIsNonzero .finitePeriodicTheory)
      role := .intermediate
      sources := [section8 "nonzero index, p. 297"
        .directStatement] },
    { id := .periodicZeroEnergyState
      formula := .atom (.zeroEnergyStateExists .finitePeriodicTheory)
      role := .intermediate
      sources := [section2 "nonzero index forces a zero-energy state"
        .normalizedStatement] },
    { id := .periodicGroundEnergyEveryVolume
      formula := .atom .groundStateEnergyIsZeroAtEveryPeriodicVolume
      role := .intermediate
      sources := [section8 "ground-state energy exactly zero for any volume, p. 294"
        .directStatement] },
    { id := .infiniteVolumeSupersymmetryUnbroken
      formula := .atom (.supersymmetryIsUnbroken .infiniteVolumeTheory)
      role := .mainConclusion
      sources := [section8 "dynamical supersymmetry breaking does not occur, p. 297"
        .directStatement] },

    { id := .twistedFiniteVolumeIndexContract
      formula := .atom .twistedFiniteVolumeIndexSetup
      role := .setupPremise
      sources := [section7
        "retain the all-volume twisted finite-volume regulator as an explicit source input"
        .normalizedStatement] },
    { id := .twistedSectorCalculationContract
      formula := .atom (.twistedSectorRouteCalculationContract colors)
      role := .intermediate
      sources := [section7
        "retain zero-mode elimination, pure-gauge classification, one-state result, and fixed-theta sector counting as an explicit causal package"
        .normalizedStatement] },
    { id := .twistedSectorEvaluationContract
      formula := .atom .twistedSectorRouteEvaluationContract
      role := .intermediate
      sources := [section7
        "retain the deferred sector sum as an explicit checked calculation contract"
        .normalizedStatement] },
    { id := .twistedFiniteVolumeSetup
      formula := .conj
        (.atom .twistedFiniteVolumeIndexSetup)
        (.atom (.supersymmetricFiniteVolumeSetup
          .calculableTwistedTheory))
      role := .setupPremise
      sources := [section7 "twisted boundary conditions, eqs. (46)-(48)"
        .directStatement] },
    { id := .twistedHeatKernelRegularization
      formula := .atom .twistedHeatKernelIsBetaIndependentAtEveryVolume
      role := .intermediate
      sources := [section2
        "beta-independent regulated trace applied to the twisted index"
        .normalizedStatement] },
    { id := .twistedAdmissibleDeformationCriterion
      formula := .atom .admissibleTwistedDeformationToCalculation
      role := .setupPremise
      sources := [section2 "admissible parameter deformation applied to the twisted regulator"
        .normalizedStatement] },
    { id := .twistedIndexDefinition
      formula := .atom .twistedIndexRealizedAtEveryVolume
      role := .termDefinition
      sources := [section2 "the same finite-volume index logic"
        .normalizedStatement] },
    { id := .twistedZeroModeElimination
      formula := .atom
        (.zeroMomentumGaugeModeIsEliminated .calculableTwistedTheory)
      role := .intermediate
      sources := [section7 "zero-momentum mode cannot obey eq. (46), p. 285"
        .directStatement] },
    { id := .twistedPureGaugeClassification
      formula := .atom
        (.classicalZeroEnergyConfigurationsArePureGauge
          .calculableTwistedTheory)
      role := .intermediate
      sources := [section7 "classification culminating in eq. (62)"
        .directStatement] },
    { id := .twistedSectorGroundState
      formula := .atom
        (.perturbativeSectorHasOneBosonicGroundState
          .calculableTwistedTheory)
      role := .intermediate
      sources := [section7 "one spin-zero ground state per perturbative sector"
        .directStatement] },
    { id := .twistedSectorCount
      formula := .atom
        (.fixedThetaSectorCountEquals .calculableTwistedTheory colors)
      role := .intermediate
      sources := [section7 "N sectors at fixed theta, pp. 287-288"
        .directStatement] },
    { id := .calculatedTwistedIndex
      formula := .atom
        (.indexEquals .calculableTwistedTheory (Int.ofNat colors))
      role := .intermediate
      sources := [section7 "Tr(-1)^F=N"
        .directStatement] },
    { id := .twistedIndexAllVolumes
      formula := .atom
        (.indexEquals .finiteTwistedTheory (Int.ofNat colors))
      role := .intermediate
      sources := [section2 "admissible deformation invariance"
        .normalizedStatement] },
    { id := .twistedNonzeroIndexForcesZeroEnergyState
      formula := .atom
        (.nonzeroIndexForcesZeroEnergyState .finiteTwistedTheory)
      role := .intermediate
      sources := [section2 "property (ii) applied to the twisted finite-volume index"
        .normalizedStatement] },
    { id := .twistedZeroEnergyStateMeansFiniteVolumeUnbroken
      formula := .atom
        (.zeroEnergyStateMeansUnbrokenSupersymmetry .finiteTwistedTheory)
      role := .intermediate
      sources := [section2 "zero-energy state implies unbroken supersymmetry"
        .normalizedStatement] },
    { id := .twistedIndexNonzero
      formula := .atom (.indexIsNonzero .finiteTwistedTheory)
      role := .intermediate
      sources := [section7 "positive twisted index N, pp. 285-286"
        .normalizedStatement] },
    { id := .twistedZeroEnergyState
      formula := .atom (.zeroEnergyStateExists .finiteTwistedTheory)
      role := .intermediate
      sources := [section2 "nonzero index forces a zero-energy state"
        .normalizedStatement] },
    { id := .twistedFiniteVolumeUnbroken
      formula := .atom (.supersymmetryIsUnbroken .finiteTwistedTheory)
      role := .intermediate
      sources := [section7 "positive twisted index excludes breaking, pp. 285-286"
        .directStatement] },
    { id := .twistedGroundEnergyEveryVolume
      formula := .atom .groundStateEnergyIsZeroAtEveryTwistedVolume
      role := .intermediate
      sources := [section7 "twisted finite-volume ground energy is zero"
        .normalizedStatement] },
    { id := .everyTwistedFiniteVolumeImpliesInfiniteVolume
      formula := .atom
        .everyTwistedFiniteVolumeZeroEnergyImpliesTwistedInfiniteVolumeZero
      role := .intermediate
      sources := [section7 "large-volume limit of the twisted zero-energy states"
        .normalizedStatement] },
    { id := .boundaryConditionIndependence
      formula := .atom .infiniteVolumePhysicsIndependentOfBoundaryCondition
      role := .setupPremise
      sources := [section7 "expected large-volume boundary-condition independence, p. 285"
        .directStatement,
        section8 "finite-volume indices may depend on boundary conditions, p. 299"
          .directStatement] },
    { id := .commutingGlobalSymmetry
      formula := .atom
        .globalSymmetryCommutesWithSupersymmetryForTwistedVolumes
      role := .setupPremise
      sources := [section8 "global symmetry commuting with supersymmetry, p. 299"
        .directStatement] },
    { id := .spontaneouslyBrokenGlobalSymmetry
      formula := .atom
        .globalSymmetryIsSpontaneouslyBrokenForTwistedVolumes
      role := .setupPremise
      sources := [section8 "spontaneously broken global symmetry, p. 299"
        .directStatement] },
    { id := .brokenSymmetryTwistEnergyPrinciple
      formula := .atom .brokenGlobalSymmetryTwistEnergyPrinciple
      role := .setupPremise
      sources :=
        [section8
          "retain the commuting broken-symmetry twist-energy bridge as an explicit physical principle"
          .normalizedStatement] },
    { id := .brokenSymmetryTwistEnergy
      formula := .atom .brokenGlobalSymmetryTwistHasNonzeroGroundEnergy
      role := .intermediate
      sources :=
        [section8
          "a nonzero energy is associated with a twist in the fields, p. 299"
          .directStatement] },
    { id := .globalTwistedIndexDefinition
      formula := .atom .globalSymmetryTwistedIndexIsRealizedAtEveryVolume
      role := .setupPremise
      sources :=
        [section2 "finite-volume index as the zero-energy graded count"
          .normalizedStatement,
         section8 "periodic up to a global symmetry operation, p. 299"
          .directStatement] },
    { id := .nonzeroEnergyExcludesZeroStates
      formula := .atom .nonzeroGroundEnergyExcludesZeroEnergyStates
      role := .setupPremise
      sources :=
        [section8
          "nonzero twist energy removes zero-energy contributions, p. 299"
          .reconstructedStep] },
    { id := .globalTwistedIndexZero
      formula := .atom .globalSymmetryTwistedIndexIsZeroAtEveryVolume
      role := .intermediate
      sources :=
        [section8
          "with a broken-global-symmetry twist, Tr(-1)^F = 0, p. 299"
          .directStatement] },
    { id := .ordinaryPeriodicIndexCanRemainNonzero
      formula := .atom .ordinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume
      role := .setupPremise
      sources :=
        [section8
          "the same theory may have nonzero Tr(-1)^F with normal periodic boundary conditions, p. 299"
          .directStatement] },
    { id := .finiteBoundaryIndexDependence
      formula := .atom .finiteVolumeIndexCanDependOnBoundaryCondition
      role := .intermediate
      sources :=
        [section8 "in general Tr(-1)^F depends on boundary conditions, p. 299"
          .directStatement] },
    { id := .twistedRouteInfiniteVolumeUnbroken
      formula := .atom (.supersymmetryIsUnbroken .infiniteVolumeTheory)
      role := .intermediate
      sources := [section7 "conditional passage from twisted finite volume to infinite volume"
        .normalizedStatement] },

    { id := .fluxCalculationContract
      formula := .atom (.electricFluxRouteCalculationContract colors)
      role := .intermediate
      sources := [section8
        "retain flux commutation, ordinary shift and wavefunction bridges, and twisted transverse and parallel bridges as one causal package"
        .normalizedStatement] },
    { id := .ordinaryFluxEvaluationContract
      formula := .atom .ordinaryElectricFluxRouteEvaluationContract
      role := .intermediate
      sources := [section8
        "retain the deferred ordinary electric-flux sector evaluation as an explicit checked contract"
        .normalizedStatement] },
    { id := .twistedFluxEvaluationContract
      formula := .atom .twistedElectricFluxRouteEvaluationContract
      role := .intermediate
      sources := [section8
        "retain the deferred twisted electric-flux sector evaluation as an explicit checked contract"
        .normalizedStatement] },
    { id := .fluxSupersymmetryCommutation
      formula := .conj
        (.atom (.electricFluxCommutesWithSupersymmetry
          .periodicZeroModeTheory))
        (.atom (.electricFluxCommutesWithSupersymmetry
          .calculableTwistedTheory))
      role := .intermediate
      sources := [section8 "electric flux commutes with supersymmetry, p. 298"
        .directStatement,
        section7 "T_z electric-flux eigenspaces, footnote on p. 287"
          .directStatement] },
    { id := .ordinaryFluxShiftAction
      formula := .atom
        (.electricFluxOperatorsShiftCartanCoordinates
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "electric-flux operators shift the c_i by constants, p. 298"
        .directStatement] },
    { id := .periodicCartanIndependentWavefunctions
      formula := .atom
        (.periodicZeroModeWavefunctionsAreCartanIndependent
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "zero-energy wavefunctions are independent of the c_i, p. 298"
        .directStatement] },
    { id := .ordinaryZeroFluxSupport
      formula := .atom
        (.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
          .periodicZeroModeTheory)
      role := .intermediate
      sources := [section8 "all ordinary zero-energy states are in the zero electric-flux sector, p. 298"
        .directStatement] },
    { id := .ordinaryFluxSectorIndices
      formula := .atom
        (.ordinaryElectricFluxSectorsHaveCalculatedIndices
          .weakCouplingPeriodicTheory colors)
      role := .intermediate
      sources := [section8 "zero electric flux retains the periodic index while every other sector has Tr(-1)^F=0, p. 298"
        .normalizedStatement] },
    { id := .twistedTransverseFluxInvariance
      formula := .atom
        (.twistedZeroEnergyStatesAreTransverseFluxInvariant
          .calculableTwistedTheory)
      role := .intermediate
      sources := [section8 "twisted zero-energy states are invariant under T_x and T_y, p. 298"
        .directStatement] },
    { id := .twistedParallelFluxEigenstates
      formula := .atom
        (.twistedParallelFluxEigenstatesExistForEveryValue
          .calculableTwistedTheory colors)
      role := .intermediate
      sources := [section8 "linear combinations of the T_z orbit give every parallel electric-flux eigenvalue, p. 298"
        .directStatement] },
    { id := .twistedFluxSectorIndices
      formula := .atom
        (.twistedElectricFluxSectorsHaveCalculatedIndices
          .calculableTwistedTheory colors)
      role := .intermediate
      sources := [section8 "every nonparallel electric-flux sector has zero index and each parallel sector has index one, p. 298"
        .directStatement] },

    { id := .chiralCalculationContract
      formula := .atom (.chiralVacuumRouteCalculationContract colors)
      role := .intermediate
      sources := [section8
        "retain classical chiral symmetry, anomaly reduction, and condensate-to-residual-subgroup bridges as one causal package"
        .normalizedStatement] },
    { id := .chiralVacuumCountEvaluationContract
      formula := .atom .chiralVacuumCountRouteEvaluationContract
      role := .intermediate
      sources := [section8
        "retain the conditional N-vacuum count as an explicit checked contract"
        .normalizedStatement] },
    { id := .chiralBranchSelectionContract
      formula := .atom .chiralBranchSelectionRouteContract
      role := .intermediate
      sources := [section8
        "retain the true-invariant branch choice as an explicit author-qualified contract"
        .normalizedStatement] },
    { id := .chiralFourierEvaluationContract
      formula := .atom .chiralFourierRouteEvaluationContract
      role := .intermediate
      sources := [section8
        "retain the Fourier-vacuum construction as an explicit checked contract"
        .normalizedStatement] },
    { id := .chiralLargeVolumeIdentificationContract
      formula := .atom .chiralLargeVolumeIdentificationRouteContract
      role := .intermediate
      sources := [section8
        "retain the finite-to-infinite-volume vacuum identification as an explicit author-qualified contract"
        .normalizedStatement] },
    { id := .finiteVolumeGroundStateMultiplicity
      formula := .atom (.finiteVolumeGroundStateCountAtLeast colors)
      role := .intermediate
      sources := [section8 "at least N degenerate finite-volume ground states, p. 297"
        .directStatement] },
    { id := .classicalChiralSymmetry
      formula := .atom (.classicalUOneChiralSymmetry colors)
      role := .intermediate
      sources := [section8 "classical U(1) chiral symmetry, p. 297"
        .directStatement] },
    { id := .anomalyReducedChiralSymmetry
      formula := .atom (.chiralAnomalyCalculation colors)
      role := .intermediate
      sources := [
        originalPaper
          "sec. 3, p. 269, the naively conserved chiral current has an anomalous divergence proportional to the gauge-field topological density"
          .directStatement,
        section8
          "instanton and ABJ anomaly select the coefficient 2N; the transformations in eq. (74) preserve the quantum theory and form the maximal surviving 2N-fold subgroup"
          .normalizedStatement] },
    { id := .gluinoCondensateHypothesis
      formula := .atom (.gluinoBilinearCondensateIsNonzero colors)
      role := .setupPremise
      sources := [section8 "QCD-inspired guess that Tr psi psi has nonzero expectation"
        .directStatement] },
    { id := .residualTwofoldChiralSymmetry
      formula := .atom
        (.condensateLeavesDiscreteChiralSubgroupOfOrder colors 2)
      role := .intermediate
      sources := [section8 "2N-fold symmetry breaks to psi -> +/- psi"
        .directStatement] },
    { id := .chiralVacuumCount
      formula := .atom (.infiniteVolumeChiralVacuumCountEquals colors colors)
      role := .intermediate
      sources := [section8 "there would be N vacuum states"
        .directStatement] },
    { id := .trueInvariantBranchSelection
      formula := .atom
        (.trueInvariantBranchSelectedForChiralInterpretation colors)
      role := .setupPremise
      sources := [section8 "conditional use of the true-invariant Weyl branch"
        .normalizedStatement] },
    { id := .chiralChargeTower
      formula := .conj
        (.atom (.trueInvariantBranchSelectedForChiralInterpretation colors))
        (.atom (.zeroModeTowerHasComputedChiralChargeSequence colors))
      role := .evidence
      sources :=
        [section8 "computed charges combined with the selected invariant branch"
          .normalizedStatement] },
    { id := .chiralFourierVacua
      formula := .atom
        (.fourierCombinationsHaveVacuumTransformationLaw colors)
      role := .evidence
      sources := [section8 "Fourier combinations could be the N broken-symmetry vacua"
        .directStatement] },
    { id := .largeVolumeVacuumIdentification
      formula := .atom
        (.finiteVolumeGroundStatesApproachChiralVacua colors)
      role := .setupPremise
      sources := [section8 "quite plausible finite-volume to infinite-volume identification"
        .directStatement] },
    { id := .chiralVacuumInterpretation
      formula := .atom (.chiralVacuumInterpretationIsSupported colors)
      role := .interpretation
      sources := [section8 "suggestive but not rigorous chiral-vacuum interpretation"
        .directStatement] } ]

def stepSources : StepId → List SourceRef
  | .specifyTheory => [section7 "eqs. (43)-(44)" .reconstructedStep]
  | .choosePeriodicFiniteVolume => [section2 "finite-volume setup" .reconstructedStep]
  | .pairPositiveEnergyStates => [section2 "eqs. (1)-(3)" .reconstructedStep]
  | .regularizePeriodicTrace => [section2 "paragraph following eq. (4)" .reconstructedStep]
  | .definePeriodicIndex => [section2 "eq. (4)" .reconstructedStep]
  | .stateAdmissibilityCriterion => [section2 "pp. 259-260" .reconstructedStep]
  | .stateIndexDeformationInvariance => [section2 "index invariance under gentle changes" .reconstructedStep]
  | .connectPeriodicVolumesToCalculation => [section2 "convenient small-volume weak-coupling limit" .reconstructedStep]
  | .stateNonzeroIndexCriterion => [section2 "property (ii), p. 257" .reconstructedStep]
  | .stateZeroEnergyCriterion => [section2 "zero energy and unbroken supersymmetry" .reconstructedStep]
  | .stateInfiniteVolumeLimit => [section2 "large-volume limit of E(V)=0" .reconstructedStep]
  | .establishZeroIndexLimitation => [section2 "alternatives (A) and (B)" .reconstructedStep]
  | .supplyPeriodicReductionContract =>
      [section8 "weak-coupling zero-mode reduction package" .reconstructedStep]
  | .supplyPeriodicGaugeConstraintContract =>
      [section8 "Cartan gauge-constraint package" .reconstructedStep]
  | .supplyPeriodicCalculationContract =>
      [section8 "Cartan-Weyl zero-mode calculation package" .reconstructedStep]
  | .supplyPeriodicEvaluationContract =>
      [section8 "branch-valued zero-mode evaluation" .reconstructedStep]
  | .chooseWeakCouplingCalculationPoint => [section8 "g^2 << 1" .reconstructedStep]
  | .classifyPeriodicFlatConnections => [section8 "eqs. (63), (71), (75)-(77)" .reconstructedStep]
  | .identifyNonzeroMomentumScale => [section8 "1/L scale" .reconstructedStep]
  | .identifyZeroModeScale => [section8 "g^2/L scale" .reconstructedStep]
  | .reduceToPeriodicZeroModes => [section8 "Born-Oppenheimer reduction" .reconstructedStep]
  | .identifyPeriodicGaugeShifts => [section8 "eq. (66) shifts the c_i" .reconstructedStep]
  | .statePeriodicGaussLawConstraint => [section8 "Gauss' law on pp. 292-293" .reconstructedStep]
  | .inferPeriodicCartanVariables => [section8 "c_i are periodic variables, p. 292" .reconstructedStep]
  | .identifyWeylGaugeTransformations => [section8 "Weyl transformations as connected global gauge transformations, p. 295" .reconstructedStep]
  | .specializeSURank => [section8 "r=N-1" .reconstructedStep]
  | .computeBosonicZeroModeGroundState => [section8 "constant wavefunction below eq. (73)" .reconstructedStep]
  | .countFermionicCartanPairs => [section8 "fermion zero modes following eq. (73)" .reconstructedStep]
  | .imposeWeylInvariance => [section8 "Weyl-invariant states, pp. 295-296" .reconstructedStep]
  | .generateInvariantPairTower => [section8 "successive U action and terminal power" .reconstructedStep]
  | .selectTrueInvariantCandidateTower => [section8 "true-invariant U tower, p. 296" .reconstructedStep]
  | .determineCommonParity => [section8 "bosonic parity of the U-generated candidate tower" .reconstructedStep]
  | .constructPseudoInvariantMultiplet =>
      [section8 "V|Omega> multiplet with r+1 spin-r/2 components" .reconstructedStep]
  | .computeZeroModeChiralChargeSequence =>
      [section8 "chiralities 0,2,...,2N-2 of U^p|Omega>" .reconstructedStep]
  | .retainWeylSignAmbiguity => [section8 "unresolved representation of |Omega>" .reconstructedStep]
  | .evaluatePeriodicZeroModeIndex => [section8 "|Tr(-1)^F|=r+1" .reconstructedStep]
  | .takePeriodicIndexMagnitude => [section8 "both Weyl branches have magnitude r+1" .reconstructedStep]
  | .transportPeriodicIndex => [section2 "index invariance" .reconstructedStep]
  | .inferPeriodicIndexNonzero => [section8 "p. 297" .reconstructedStep]
  | .inferPeriodicZeroEnergyState => [section2 "nonzero-index criterion" .reconstructedStep]
  | .extendPeriodicZeroEnergyAcrossVolumes => [section8 "zero energy for any volume" .reconstructedStep]
  | .concludeInfiniteVolumeUnbroken => [section2 "large-volume limit" .reconstructedStep]
  | .supplyTwistedFiniteVolumeIndexContract =>
      [section7 "twisted finite-volume regulator, eqs. (46)-(48)"
        .normalizedStatement]
  | .supplyTwistedSectorCalculationContract =>
      [section7
        "zero-mode elimination, pure-gauge classification, one-state result, and fixed-theta sector count"
        .normalizedStatement]
  | .supplyTwistedSectorEvaluationContract =>
      [section7 "deferred sector sum Tr(-1)^F=N" .normalizedStatement]
  | .chooseTwistedFiniteVolume => [section7 "eqs. (46)-(48)" .reconstructedStep]
  | .connectTwistedVolumesToCalculation => [section2 "admissible deformation invariance" .reconstructedStep]
  | .regularizeTwistedTrace =>
      [section2
        "beta-independent regulated trace applied to the twisted index"
        .reconstructedStep]
  | .defineTwistedIndex => [section2 "same index definition" .reconstructedStep]
  | .eliminateTwistedZeroMode => [section7 "p. 285" .reconstructedStep]
  | .classifyTwistedZeroEnergyConfigurations => [section7 "eq. (62)" .reconstructedStep]
  | .computeOneTwistedSector => [section7 "one spin-zero state" .reconstructedStep]
  | .countFixedThetaSectors => [section7 "N sectors at fixed theta" .reconstructedStep]
  | .sumTwistedSectors => [section7 "Tr(-1)^F=N" .reconstructedStep]
  | .transportTwistedIndex => [section2 "deformation invariance" .reconstructedStep]
  | .stateTwistedNonzeroIndexCriterion =>
      [section2 "nonzero-index criterion for the twisted regulator" .reconstructedStep]
  | .stateTwistedZeroEnergyCriterion =>
      [section2 "zero-energy criterion for the twisted regulator" .reconstructedStep]
  | .inferTwistedIndexNonzero =>
      [section7 "N is nonzero for SU(N), pp. 285-286" .reconstructedStep]
  | .inferTwistedZeroEnergyState =>
      [section2 "nonzero index forces a zero-energy state" .reconstructedStep]
  | .inferTwistedFiniteVolumeUnbroken => [section7 "pp. 285-286" .reconstructedStep]
  | .extendTwistedZeroEnergyAcrossVolumes =>
      [section7 "zero ground energy in every twisted finite volume" .reconstructedStep]
  | .stateTwistedInfiniteVolumeLimit =>
      [section7 "twisted large-volume limit" .reconstructedStep]
  | .stateBoundaryConditionIndependence => [section7 "expected large-volume independence" .reconstructedStep]
  | .concludeByTwistedRoute => [section7 "conditional infinite-volume conclusion" .reconstructedStep]
  | .stateCommutingGlobalSymmetry =>
      [section8 "global symmetry commuting with supersymmetry, p. 299"
        .directStatement]
  | .stateSpontaneouslyBrokenGlobalSymmetry =>
      [section8 "spontaneously broken global symmetry, p. 299"
        .directStatement]
  | .supplyBrokenSymmetryTwistEnergyPrinciple =>
      [section8 "commuting broken-symmetry twist-energy bridge, p. 299"
        .normalizedStatement]
  | .inferBrokenSymmetryTwistEnergy =>
      [section8 "nonzero energy associated with a field twist, p. 299"
        .reconstructedStep]
  | .defineGlobalTwistedIndex =>
      [section2 "finite-volume zero-energy index definition"
        .reconstructedStep]
  | .stateNonzeroEnergyZeroStateCriterion =>
      [section8 "nonzero twist energy removes zero-energy states, p. 299"
        .reconstructedStep]
  | .deriveGlobalTwistedIndexZero =>
      [section8 "broken-global-symmetry twist gives Tr(-1)^F=0, p. 299"
        .reconstructedStep]
  | .stateOrdinaryPeriodicNonzeroPossibility =>
      [section8 "normal periodic boundary conditions can retain nonzero index, p. 299"
        .directStatement]
  | .deriveFiniteBoundaryIndexDependence =>
      [section8 "finite-volume index depends on boundary conditions, p. 299"
        .reconstructedStep]
  | .supplyFluxCalculationContract =>
      [section8
        "electric-flux commutation, ordinary shift/support, and twisted directional data"
        .normalizedStatement]
  | .supplyOrdinaryFluxEvaluationContract =>
      [section8 "ordinary electric-flux sector index evaluation, p. 298"
        .normalizedStatement]
  | .supplyTwistedFluxEvaluationContract =>
      [section8 "twisted electric-flux sector index evaluation, p. 298"
        .normalizedStatement]
  | .stateFluxSupersymmetryCommutation => [section8 "electric flux commutes with supersymmetry, p. 298" .reconstructedStep]
  | .identifyOrdinaryFluxShiftAction => [section8 "electric-flux shifts of c_i, p. 298" .reconstructedStep]
  | .identifyCartanIndependentZeroWavefunctions => [section8 "c_i-independent zero-energy wavefunctions, p. 298" .reconstructedStep]
  | .locateOrdinaryZeroFluxSupport => [section8 "ordinary zero-energy states lie at zero electric flux, p. 298" .reconstructedStep]
  | .evaluateOrdinaryFluxSectors => [section8 "ordinary electric-flux sector indices, p. 298" .reconstructedStep]
  | .identifyTwistedTransverseFluxInvariance => [section8 "T_x and T_y invariance, p. 298" .reconstructedStep]
  | .constructTwistedParallelFluxEigenstates => [section8 "T_z orbit eigenstates, p. 298" .reconstructedStep]
  | .evaluateTwistedFluxSectors => [section8 "twisted electric-flux sector indices, p. 298" .reconstructedStep]
  | .supplyChiralCalculationContract =>
      [section8 "classical symmetry, anomaly, and residual subgroup chain"
        .normalizedStatement]
  | .supplyChiralVacuumCountEvaluationContract =>
      [section8 "conditional N-vacuum count" .normalizedStatement]
  | .supplyChiralBranchSelectionContract =>
      [section8 "true-invariant branch selection" .normalizedStatement]
  | .supplyChiralFourierEvaluationContract =>
      [section8 "Fourier combinations of U^p|Omega>" .normalizedStatement]
  | .supplyChiralLargeVolumeIdentificationContract =>
      [section8 "quite plausible large-volume identification"
        .normalizedStatement]
  | .boundFiniteVolumeGroundStates => [section8 "at least N ground states" .reconstructedStep]
  | .identifyClassicalChiralSymmetry => [section8 "classical U(1)" .reconstructedStep]
  | .calculateChiralAnomaly =>
      [section8
        "instanton/ABJ phase calculation and maximal 2N-fold subgroup, eq. (74)"
        .reconstructedStep]
  | .hypothesizeGluinoCondensate => [section8 "nonzero Tr psi psi guess" .reconstructedStep]
  | .inferResidualTwofoldSymmetry => [section8 "breaking to the twofold subgroup" .reconstructedStep]
  | .countChiralVacua => [section8 "N cosets and N vacua" .reconstructedStep]
  | .selectTrueInvariantBranch =>
      [section8 "conditional true-invariant branch used in the chiral interpretation"
        .reconstructedStep]
  | .identifyZeroModeChiralCharges => [section8 "charges 0,2,...,2N-2" .reconstructedStep]
  | .formFourierVacuumCandidates => [section8 "Fourier combinations of U^p|Omega>" .reconstructedStep]
  | .stateLargeVolumeIdentification => [section8 "quite plausible identification" .reconstructedStep]
  | .interpretChiralVacua => [section8 "suggestive, not rigorous interpretation" .reconstructedStep]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifyTheory, premises := [], conclusion := .theoryScope,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .choosePeriodicFiniteVolume, premises := [],
      conclusion := .periodicFiniteVolumeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .pairPositiveEnergyStates,
      premises := [],
      conclusion := .positiveEnergyPairing,
      inference := .reduction, justification := .paperDerivation },
    { id := .regularizePeriodicTrace,
      premises := [.periodicFiniteVolumeSetup, .positiveEnergyPairing],
      conclusion := .heatKernelRegularization,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .definePeriodicIndex,
      premises := [.periodicFiniteVolumeSetup, .positiveEnergyPairing,
        .heatKernelRegularization],
      conclusion := .periodicIndexDefinition,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateAdmissibilityCriterion, premises := [],
      conclusion := .admissibleDeformationCriterion,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateIndexDeformationInvariance,
      premises := [],
      conclusion := .indexDeformationInvariance,
      inference := .deformation, justification := .deformationArgument },
    { id := .connectPeriodicVolumesToCalculation,
      premises := [.admissibleDeformationCriterion,
        .indexDeformationInvariance],
      conclusion := .periodicIndexTransport,
      inference := .deformation, justification := .deformationArgument },
    { id := .stateNonzeroIndexCriterion,
      premises := [.periodicIndexDefinition],
      conclusion := .nonzeroIndexForcesZeroEnergyState,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .stateZeroEnergyCriterion,
      premises := [],
      conclusion := .zeroEnergyStateMeansFiniteVolumeUnbroken,
      inference := .obstruction, justification := .paperDerivation },
    { id := .stateInfiniteVolumeLimit,
      premises := [],
      conclusion := .everyFiniteVolumeImpliesInfiniteVolume,
      inference := .transport, justification := .paperDerivation },
    { id := .establishZeroIndexLimitation,
      premises := [],
      conclusion := .zeroIndexInconclusive,
      inference := .interpretation, justification := .interpretiveInference },

    { id := .supplyPeriodicReductionContract, premises := [],
      conclusion := .periodicReductionContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .chooseWeakCouplingCalculationPoint,
      premises := [.periodicReductionContract],
      conclusion := .periodicWeakCoupling,
      inference := .deformation, justification := .deformationArgument },
    { id := .classifyPeriodicFlatConnections,
      premises := [.periodicReductionContract],
      conclusion := .periodicFlatConnections,
      inference := .reduction, justification := .paperDerivation },
    { id := .identifyNonzeroMomentumScale,
      premises := [.periodicReductionContract],
      conclusion := .periodicNonzeroMomentumScale,
      inference := .computation, justification := .paperDerivation },
    { id := .identifyZeroModeScale,
      premises := [.periodicReductionContract],
      conclusion := .periodicZeroModeScale,
      inference := .computation, justification := .paperDerivation },
    { id := .reduceToPeriodicZeroModes,
      premises := [.periodicReductionContract],
      conclusion := .periodicZeroModeReduction,
      inference := .approximation, justification := .controlledApproximation },
    { id := .supplyPeriodicGaugeConstraintContract, premises := [],
      conclusion := .periodicGaugeConstraintContract,
      inference := .introduce, justification := .paperDerivation },
    { id := .identifyPeriodicGaugeShifts,
      premises := [.periodicGaugeConstraintContract],
      conclusion := .periodicGaugeShifts,
      inference := .reduction, justification := .paperDerivation },
    { id := .statePeriodicGaussLawConstraint,
      premises := [.periodicGaugeConstraintContract],
      conclusion := .periodicGaussLawConstraint,
      inference := .introduce, justification := .paperDerivation },
    { id := .inferPeriodicCartanVariables,
      premises := [.periodicGaugeShifts, .periodicGaussLawConstraint,
        .periodicGaugeConstraintContract],
      conclusion := .periodicCartanVariables,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .identifyWeylGaugeTransformations,
      premises := [.periodicGaugeConstraintContract],
      conclusion := .periodicWeylTransformationsConnected,
      inference := .reduction, justification := .paperDerivation },
    { id := .supplyPeriodicCalculationContract, premises := [],
      conclusion := .periodicCalculationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .specializeSURank, premises := [.periodicCalculationContract],
      conclusion := .suRankRelation,
      inference := .computation, justification := .importedResult },
    { id := .computeBosonicZeroModeGroundState,
      premises := [.periodicCalculationContract],
      conclusion := .periodicBosonicGroundState,
      inference := .computation, justification := .deferredCalculation },
    { id := .countFermionicCartanPairs,
      premises := [.periodicCalculationContract],
      conclusion := .periodicFermionicPairCount,
      inference := .computation, justification := .deferredCalculation },
    { id := .generateInvariantPairTower,
      premises := [.periodicCalculationContract],
      conclusion := .periodicPairCreationTower,
      inference := .computation, justification := .paperDerivation },
    { id := .imposeWeylInvariance,
      premises := [.periodicWeylTransformationsConnected,
        .periodicGaussLawConstraint, .periodicGaugeConstraintContract],
      conclusion := .periodicPhysicalWeylInvariance,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .selectTrueInvariantCandidateTower,
      premises := [.periodicCalculationContract],
      conclusion := .periodicTrueInvariantCandidateCount,
      inference := .computation, justification := .deferredCalculation },
    { id := .determineCommonParity,
      premises := [.periodicCalculationContract],
      conclusion := .periodicCommonParity,
      inference := .computation, justification := .paperDerivation },
    { id := .constructPseudoInvariantMultiplet,
      premises := [.periodicCalculationContract],
      conclusion := .periodicPseudoInvariantMultiplet,
      inference := .computation, justification := .deferredCalculation },
    { id := .computeZeroModeChiralChargeSequence,
      premises := [.periodicCalculationContract],
      conclusion := .periodicChiralChargeSequence,
      inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .retainWeylSignAmbiguity,
      premises := [.periodicCalculationContract],
      conclusion := .periodicSignAmbiguity,
      inference := .introduce, justification := .openObligation },
    { id := .supplyPeriodicEvaluationContract, premises := [],
      conclusion := .periodicEvaluationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .evaluatePeriodicZeroModeIndex,
      premises := [.theoryScope, .periodicWeakCoupling,
        .periodicFlatConnections, .periodicNonzeroMomentumScale,
        .periodicZeroModeScale, .periodicZeroModeReduction,
        .periodicGaugeShifts, .periodicGaussLawConstraint,
        .periodicCartanVariables, .periodicWeylTransformationsConnected,
        .periodicPhysicalWeylInvariance, .suRankRelation,
        .periodicBosonicGroundState, .periodicFermionicPairCount,
        .periodicPairCreationTower, .periodicTrueInvariantCandidateCount,
        .periodicCommonParity, .periodicPseudoInvariantMultiplet,
        .periodicSignAmbiguity, .periodicEvaluationContract],
      conclusion := .calculatedPeriodicIndexBranches,
      inference := .computation, justification := .deferredCalculation },
    { id := .takePeriodicIndexMagnitude,
      premises := [.calculatedPeriodicIndexBranches],
      conclusion := .calculatedPeriodicIndexMagnitude,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .transportPeriodicIndex,
      premises := [.periodicFiniteVolumeSetup, .periodicWeakCoupling,
        .periodicIndexTransport, .calculatedPeriodicIndexBranches],
      conclusion := .periodicIndexMagnitudeAllVolumes,
      inference := .deformation, justification := .deformationArgument },
    { id := .inferPeriodicIndexNonzero,
      premises := [.theoryScope, .periodicIndexMagnitudeAllVolumes],
      conclusion := .periodicIndexNonzero,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .inferPeriodicZeroEnergyState,
      premises := [.nonzeroIndexForcesZeroEnergyState,
        .periodicIndexNonzero],
      conclusion := .periodicZeroEnergyState,
      inference := .obstruction, justification := .logicalRule },
    { id := .extendPeriodicZeroEnergyAcrossVolumes,
      premises := [.periodicZeroEnergyState,
        .zeroEnergyStateMeansFiniteVolumeUnbroken],
      conclusion := .periodicGroundEnergyEveryVolume,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .concludeInfiniteVolumeUnbroken,
      premises := [.periodicGroundEnergyEveryVolume,
        .everyFiniteVolumeImpliesInfiniteVolume],
      conclusion := .infiniteVolumeSupersymmetryUnbroken,
      inference := .transport, justification := .paperDerivation },

    { id := .supplyTwistedFiniteVolumeIndexContract, premises := [],
      conclusion := .twistedFiniteVolumeIndexContract,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyTwistedSectorCalculationContract, premises := [],
      conclusion := .twistedSectorCalculationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyTwistedSectorEvaluationContract, premises := [],
      conclusion := .twistedSectorEvaluationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .chooseTwistedFiniteVolume,
      premises := [.twistedFiniteVolumeIndexContract,
        .twistedSectorCalculationContract],
      conclusion := .twistedFiniteVolumeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .connectTwistedVolumesToCalculation,
      premises := [],
      conclusion := .twistedAdmissibleDeformationCriterion,
      inference := .deformation, justification := .deformationArgument },
    { id := .regularizeTwistedTrace,
      premises := [.twistedFiniteVolumeSetup, .positiveEnergyPairing],
      conclusion := .twistedHeatKernelRegularization,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .defineTwistedIndex,
      premises := [.twistedFiniteVolumeSetup, .positiveEnergyPairing,
        .twistedHeatKernelRegularization],
      conclusion := .twistedIndexDefinition,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .eliminateTwistedZeroMode,
      premises := [.twistedSectorCalculationContract],
      conclusion := .twistedZeroModeElimination,
      inference := .reduction, justification := .paperDerivation },
    { id := .classifyTwistedZeroEnergyConfigurations,
      premises := [.twistedZeroModeElimination,
        .twistedSectorCalculationContract],
      conclusion := .twistedPureGaugeClassification,
      inference := .reduction, justification := .paperDerivation },
    { id := .computeOneTwistedSector,
      premises := [.twistedZeroModeElimination,
        .twistedPureGaugeClassification,
        .twistedSectorCalculationContract],
      conclusion := .twistedSectorGroundState,
      inference := .computation, justification := .deferredCalculation },
    { id := .countFixedThetaSectors,
      premises := [.theoryScope, .twistedPureGaugeClassification,
        .twistedSectorCalculationContract],
      conclusion := .twistedSectorCount,
      inference := .computation, justification := .deferredCalculation },
    { id := .sumTwistedSectors,
      premises := [.theoryScope, .twistedFiniteVolumeSetup,
        .twistedZeroModeElimination, .twistedPureGaugeClassification,
        .twistedSectorGroundState, .twistedSectorCount,
        .twistedSectorEvaluationContract],
      conclusion := .calculatedTwistedIndex,
      inference := .computation, justification := .deferredCalculation },
    { id := .transportTwistedIndex,
      premises := [.twistedAdmissibleDeformationCriterion,
        .indexDeformationInvariance,
        .calculatedTwistedIndex],
      conclusion := .twistedIndexAllVolumes,
      inference := .deformation, justification := .deformationArgument },
    { id := .stateTwistedNonzeroIndexCriterion,
      premises := [.twistedIndexDefinition],
      conclusion := .twistedNonzeroIndexForcesZeroEnergyState,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .stateTwistedZeroEnergyCriterion,
      premises := [],
      conclusion := .twistedZeroEnergyStateMeansFiniteVolumeUnbroken,
      inference := .obstruction, justification := .paperDerivation },
    { id := .inferTwistedIndexNonzero,
      premises := [.theoryScope, .twistedIndexAllVolumes],
      conclusion := .twistedIndexNonzero,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .inferTwistedZeroEnergyState,
      premises := [.twistedNonzeroIndexForcesZeroEnergyState,
        .twistedIndexNonzero],
      conclusion := .twistedZeroEnergyState,
      inference := .obstruction, justification := .logicalRule },
    { id := .inferTwistedFiniteVolumeUnbroken,
      premises := [.twistedZeroEnergyState,
        .twistedZeroEnergyStateMeansFiniteVolumeUnbroken],
      conclusion := .twistedFiniteVolumeUnbroken,
      inference := .obstruction, justification := .logicalRule },
    { id := .extendTwistedZeroEnergyAcrossVolumes,
      premises := [.twistedZeroEnergyState,
        .twistedZeroEnergyStateMeansFiniteVolumeUnbroken],
      conclusion := .twistedGroundEnergyEveryVolume,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateTwistedInfiniteVolumeLimit,
      premises := [],
      conclusion := .everyTwistedFiniteVolumeImpliesInfiniteVolume,
      inference := .transport, justification := .paperDerivation },
    { id := .stateBoundaryConditionIndependence, premises := [],
      conclusion := .boundaryConditionIndependence,
      inference := .introduce, justification := .authorExpectation },
    { id := .concludeByTwistedRoute,
      premises := [.twistedGroundEnergyEveryVolume,
        .everyTwistedFiniteVolumeImpliesInfiniteVolume,
        .boundaryConditionIndependence],
      conclusion := .twistedRouteInfiniteVolumeUnbroken,
      inference := .transport, justification := .paperDerivation },

    { id := .stateCommutingGlobalSymmetry, premises := [],
      conclusion := .commutingGlobalSymmetry,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateSpontaneouslyBrokenGlobalSymmetry, premises := [],
      conclusion := .spontaneouslyBrokenGlobalSymmetry,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyBrokenSymmetryTwistEnergyPrinciple, premises := [],
      conclusion := .brokenSymmetryTwistEnergyPrinciple,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .inferBrokenSymmetryTwistEnergy,
      premises := [.commutingGlobalSymmetry,
        .spontaneouslyBrokenGlobalSymmetry,
        .brokenSymmetryTwistEnergyPrinciple],
      conclusion := .brokenSymmetryTwistEnergy,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .defineGlobalTwistedIndex, premises := [],
      conclusion := .globalTwistedIndexDefinition,
      inference := .introduce, justification := .paperDerivation },
    { id := .stateNonzeroEnergyZeroStateCriterion, premises := [],
      conclusion := .nonzeroEnergyExcludesZeroStates,
      inference := .introduce, justification := .importedResult },
    { id := .deriveGlobalTwistedIndexZero,
      premises := [.brokenSymmetryTwistEnergy,
        .globalTwistedIndexDefinition, .nonzeroEnergyExcludesZeroStates],
      conclusion := .globalTwistedIndexZero,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateOrdinaryPeriodicNonzeroPossibility, premises := [],
      conclusion := .ordinaryPeriodicIndexCanRemainNonzero,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveFiniteBoundaryIndexDependence,
      premises := [.globalTwistedIndexZero,
        .ordinaryPeriodicIndexCanRemainNonzero],
      conclusion := .finiteBoundaryIndexDependence,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyFluxCalculationContract, premises := [],
      conclusion := .fluxCalculationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyOrdinaryFluxEvaluationContract, premises := [],
      conclusion := .ordinaryFluxEvaluationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyTwistedFluxEvaluationContract, premises := [],
      conclusion := .twistedFluxEvaluationContract,
      inference := .computation, justification := .deferredCalculation },
    { id := .stateFluxSupersymmetryCommutation,
      premises := [.theoryScope, .fluxCalculationContract],
      conclusion := .fluxSupersymmetryCommutation,
      inference := .introduce, justification := .paperDerivation },
    { id := .identifyOrdinaryFluxShiftAction,
      premises := [.periodicGaugeShifts, .fluxCalculationContract],
      conclusion := .ordinaryFluxShiftAction,
      inference := .reduction, justification := .paperDerivation },
    { id := .identifyCartanIndependentZeroWavefunctions,
      premises := [.periodicBosonicGroundState, .fluxCalculationContract],
      conclusion := .periodicCartanIndependentWavefunctions,
      inference := .computation, justification := .deferredCalculation },
    { id := .locateOrdinaryZeroFluxSupport,
      premises := [.ordinaryFluxShiftAction,
        .periodicCartanIndependentWavefunctions,
        .fluxCalculationContract],
      conclusion := .ordinaryZeroFluxSupport,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .evaluateOrdinaryFluxSectors,
      premises := [.theoryScope, .calculatedPeriodicIndexBranches,
        .fluxSupersymmetryCommutation, .ordinaryFluxShiftAction,
        .periodicCartanIndependentWavefunctions, .ordinaryZeroFluxSupport,
        .ordinaryFluxEvaluationContract],
      conclusion := .ordinaryFluxSectorIndices,
      inference := .computation, justification := .deferredCalculation },
    { id := .identifyTwistedTransverseFluxInvariance,
      premises := [.calculatedTwistedIndex, .fluxCalculationContract],
      conclusion := .twistedTransverseFluxInvariance,
      inference := .computation, justification := .paperDerivation },
    { id := .constructTwistedParallelFluxEigenstates,
      premises := [.twistedSectorCount, .fluxCalculationContract],
      conclusion := .twistedParallelFluxEigenstates,
      inference := .computation, justification := .paperDerivation },
    { id := .evaluateTwistedFluxSectors,
      premises := [.theoryScope, .calculatedTwistedIndex,
        .fluxSupersymmetryCommutation, .twistedTransverseFluxInvariance,
        .twistedParallelFluxEigenstates, .twistedFluxEvaluationContract],
      conclusion := .twistedFluxSectorIndices,
      inference := .computation, justification := .deferredCalculation },

    { id := .supplyChiralCalculationContract, premises := [],
      conclusion := .chiralCalculationContract,
      inference := .computation, justification := .importedResult },
    { id := .supplyChiralVacuumCountEvaluationContract, premises := [],
      conclusion := .chiralVacuumCountEvaluationContract,
      inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyChiralBranchSelectionContract, premises := [],
      conclusion := .chiralBranchSelectionContract,
      inference := .introduce, justification := .authorExpectation },
    { id := .supplyChiralFourierEvaluationContract, premises := [],
      conclusion := .chiralFourierEvaluationContract,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyChiralLargeVolumeIdentificationContract, premises := [],
      conclusion := .chiralLargeVolumeIdentificationContract,
      inference := .introduce, justification := .authorExpectation },
    { id := .boundFiniteVolumeGroundStates,
      premises := [.periodicIndexDefinition,
        .periodicIndexMagnitudeAllVolumes],
      conclusion := .finiteVolumeGroundStateMultiplicity,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .identifyClassicalChiralSymmetry,
      premises := [.theoryScope, .chiralCalculationContract],
      conclusion := .classicalChiralSymmetry,
      inference := .introduce, justification := .paperDerivation },
    { id := .calculateChiralAnomaly,
      premises := [.classicalChiralSymmetry, .chiralCalculationContract],
      conclusion := .anomalyReducedChiralSymmetry,
      inference := .computation, justification := .importedResult },
    { id := .hypothesizeGluinoCondensate, premises := [],
      conclusion := .gluinoCondensateHypothesis,
      inference := .introduce, justification := .conjecture },
    { id := .inferResidualTwofoldSymmetry,
      premises := [.anomalyReducedChiralSymmetry,
        .gluinoCondensateHypothesis, .chiralCalculationContract],
      conclusion := .residualTwofoldChiralSymmetry,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .countChiralVacua,
      premises := [.theoryScope, .anomalyReducedChiralSymmetry,
        .residualTwofoldChiralSymmetry,
        .chiralVacuumCountEvaluationContract],
      conclusion := .chiralVacuumCount,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .selectTrueInvariantBranch,
      premises := [.periodicSignAmbiguity,
        .chiralBranchSelectionContract],
      conclusion := .trueInvariantBranchSelection,
      inference := .introduce, justification := .authorExpectation },
    { id := .identifyZeroModeChiralCharges,
      premises := [.periodicChiralChargeSequence,
        .trueInvariantBranchSelection],
      conclusion := .chiralChargeTower,
      inference := .evidentialSupport, justification := .logicalRule },
    { id := .formFourierVacuumCandidates,
      premises := [.chiralChargeTower, .chiralVacuumCount,
        .chiralFourierEvaluationContract],
      conclusion := .chiralFourierVacua,
      inference := .evidentialSupport, justification := .paperDerivation },
    { id := .stateLargeVolumeIdentification,
      premises := [.finiteVolumeGroundStateMultiplicity,
        .chiralVacuumCount,
        .chiralLargeVolumeIdentificationContract],
      conclusion := .largeVolumeVacuumIdentification,
      inference := .introduce, justification := .authorExpectation },
    { id := .interpretChiralVacua,
      premises := [.finiteVolumeGroundStateMultiplicity,
        .chiralVacuumCount, .chiralChargeTower, .chiralFourierVacua,
        .largeVolumeVacuumIdentification],
      conclusion := .chiralVacuumInterpretation,
      inference := .interpretation, justification := .interpretiveInference } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

set_option maxHeartbeats 400000 in
theorem declared_step_has_expected_conclusion
    (step : ArgumentStep StepId ClaimId)
    (declared : step ∈ steps) :
    step.conclusion = stepConclusion step.id := by
  simp [steps, rawSteps] at declared
  rcases declared with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

inductive RouteId where
  | finiteVolumeIndexLogic
  | ordinaryPeriodicComputation
  | twistedBoundaryComputation
  | finiteBoundaryConditionScope
  | electricFluxSectorRefinement
  | chiralVacuumInterpretation
deriving DecidableEq, Repr

inductive RouteKind where
  | foundationalLogic
  | primaryComputation
  | independentComputation
  | scopeQualification
  | interpretiveExtension
deriving DecidableEq, Repr

def finiteVolumeIndexLogicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteVolumeIndexLogic
    kind := .foundationalLogic
    dependsOn := []
    steps := [.specifyTheory, .choosePeriodicFiniteVolume,
      .pairPositiveEnergyStates, .regularizePeriodicTrace,
      .definePeriodicIndex, .stateAdmissibilityCriterion,
      .stateIndexDeformationInvariance,
      .connectPeriodicVolumesToCalculation,
      .stateNonzeroIndexCriterion, .stateZeroEnergyCriterion,
      .stateInfiniteVolumeLimit, .establishZeroIndexLimitation]
    outputs := [.theoryScope, .periodicFiniteVolumeSetup,
      .positiveEnergyPairing,
      .heatKernelRegularization, .periodicIndexDefinition,
      .indexDeformationInvariance,
      .periodicIndexTransport, .zeroEnergyStateMeansFiniteVolumeUnbroken,
      .nonzeroIndexForcesZeroEnergyState,
      .everyFiniteVolumeImpliesInfiniteVolume, .zeroIndexInconclusive] }

def ordinaryPeriodicComputationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ordinaryPeriodicComputation
    kind := .primaryComputation
    dependsOn := [.finiteVolumeIndexLogic]
    steps := [.supplyPeriodicReductionContract,
      .chooseWeakCouplingCalculationPoint,
      .classifyPeriodicFlatConnections, .identifyNonzeroMomentumScale,
      .identifyZeroModeScale, .reduceToPeriodicZeroModes,
      .supplyPeriodicGaugeConstraintContract,
      .identifyPeriodicGaugeShifts, .statePeriodicGaussLawConstraint,
      .inferPeriodicCartanVariables, .identifyWeylGaugeTransformations,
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
      .concludeInfiniteVolumeUnbroken]
    outputs := [.periodicReductionContract,
      .periodicGaugeConstraintContract,
      .periodicCalculationContract, .periodicEvaluationContract,
      .calculatedPeriodicIndexBranches,
      .periodicGaugeShifts, .periodicGaussLawConstraint,
      .periodicCartanVariables, .periodicWeylTransformationsConnected,
      .periodicPhysicalWeylInvariance,
      .periodicPairCreationTower,
      .periodicTrueInvariantCandidateCount,
      .periodicBosonicGroundState,
      .periodicPseudoInvariantMultiplet,
      .periodicChiralChargeSequence,
      .periodicSignAmbiguity,
      .calculatedPeriodicIndexMagnitude,
      .periodicIndexMagnitudeAllVolumes,
      .periodicGroundEnergyEveryVolume,
      .infiniteVolumeSupersymmetryUnbroken] }

def twistedBoundaryComputationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twistedBoundaryComputation
    kind := .independentComputation
    dependsOn := [.finiteVolumeIndexLogic]
    steps := [.supplyTwistedFiniteVolumeIndexContract,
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
      .stateBoundaryConditionIndependence, .concludeByTwistedRoute]
    outputs := [.twistedFiniteVolumeIndexContract,
      .twistedSectorCalculationContract,
      .twistedSectorEvaluationContract,
      .twistedHeatKernelRegularization,
      .calculatedTwistedIndex, .twistedIndexAllVolumes,
      .twistedSectorCount,
      .twistedIndexNonzero, .twistedZeroEnergyState,
      .twistedFiniteVolumeUnbroken, .twistedGroundEnergyEveryVolume,
      .twistedRouteInfiniteVolumeUnbroken] }

def finiteBoundaryConditionScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteBoundaryConditionScope
    kind := .scopeQualification
    dependsOn := []
    steps := [.stateCommutingGlobalSymmetry,
      .stateSpontaneouslyBrokenGlobalSymmetry,
      .supplyBrokenSymmetryTwistEnergyPrinciple,
      .inferBrokenSymmetryTwistEnergy, .defineGlobalTwistedIndex,
      .stateNonzeroEnergyZeroStateCriterion,
      .deriveGlobalTwistedIndexZero,
      .stateOrdinaryPeriodicNonzeroPossibility,
      .deriveFiniteBoundaryIndexDependence]
    outputs := [.brokenSymmetryTwistEnergyPrinciple,
      .globalTwistedIndexZero, .finiteBoundaryIndexDependence] }

def electricFluxSectorRefinementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electricFluxSectorRefinement
    kind := .primaryComputation
    dependsOn := [.finiteVolumeIndexLogic,
      .ordinaryPeriodicComputation, .twistedBoundaryComputation]
    steps := [.supplyFluxCalculationContract,
      .supplyOrdinaryFluxEvaluationContract,
      .supplyTwistedFluxEvaluationContract,
      .stateFluxSupersymmetryCommutation,
      .identifyOrdinaryFluxShiftAction,
      .identifyCartanIndependentZeroWavefunctions,
      .locateOrdinaryZeroFluxSupport,
      .evaluateOrdinaryFluxSectors,
      .identifyTwistedTransverseFluxInvariance,
      .constructTwistedParallelFluxEigenstates,
      .evaluateTwistedFluxSectors]
    outputs := [.fluxCalculationContract,
      .ordinaryFluxEvaluationContract,
      .twistedFluxEvaluationContract,
      .fluxSupersymmetryCommutation,
      .ordinaryZeroFluxSupport, .ordinaryFluxSectorIndices,
      .twistedTransverseFluxInvariance,
      .twistedParallelFluxEigenstates, .twistedFluxSectorIndices] }

def chiralVacuumInterpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chiralVacuumInterpretation
    kind := .interpretiveExtension
    dependsOn := [.ordinaryPeriodicComputation]
    steps := [.supplyChiralCalculationContract,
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
      .stateLargeVolumeIdentification, .interpretChiralVacua]
    outputs := [.chiralCalculationContract,
      .chiralVacuumCountEvaluationContract,
      .chiralBranchSelectionContract,
      .chiralFourierEvaluationContract,
      .chiralLargeVolumeIdentificationContract,
      .finiteVolumeGroundStateMultiplicity,
      .chiralVacuumCount, .chiralVacuumInterpretation] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteVolumeIndexLogicRoute, ordinaryPeriodicComputationRoute,
    twistedBoundaryComputationRoute, finiteBoundaryConditionScopeRoute,
    electricFluxSectorRefinementRoute,
    chiralVacuumInterpretationRoute]

def argument (colors : Nat) : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Witten's supersymmetric-index argument for pure 4D N=1 SU(N) Yang-Mills"
    sources := [originalPaper "complete original article, especially sections 2, 7, and 8"
      .directStatement]
    claims := claims colors
    steps := steps
    mainConclusion := .infiniteVolumeSupersymmetryUnbroken }

def routedArgument (colors : Nat) :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument colors
    routes := routes }

theorem argument_wellFormed (colors : Nat) :
    (argument colors).wellFormed = true := by
  rfl

theorem argument_auditable (colors : Nat) :
    (argument colors).auditable = true := by
  have invariant :
      (argument colors).auditable = (argument 0).auditable := by
    rfl
  have closed : (argument 0).auditable = true := by
    native_decide
  exact invariant.trans closed

theorem routes_wellFormed (colors : Nat) :
    (routedArgument colors).wellFormed = true := by
  have invariant :
      (routedArgument colors).wellFormed =
        (routedArgument 0).wellFormed := by
    rfl
  have closed : (routedArgument 0).wellFormed = true := by
    native_decide
  exact invariant.trans closed

theorem routes_have_exact_predecessor_graph :
    finiteVolumeIndexLogicRoute.dependsOn = [] ∧
      ordinaryPeriodicComputationRoute.dependsOn =
        [.finiteVolumeIndexLogic] ∧
      twistedBoundaryComputationRoute.dependsOn =
        [.finiteVolumeIndexLogic] ∧
      finiteBoundaryConditionScopeRoute.dependsOn = [] ∧
      electricFluxSectorRefinementRoute.dependsOn =
        [.finiteVolumeIndexLogic, .ordinaryPeriodicComputation,
          .twistedBoundaryComputation] ∧
      chiralVacuumInterpretationRoute.dependsOn =
        [.ordinaryPeriodicComputation] := by
  native_decide

private def periodic_and_twisted_step_rules_name_inherited_outputs
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .regularizePeriodicTrace =
      some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing],
        .heatKernelRegularization) ∧
    (argument colors).stepRule? .definePeriodicIndex =
      some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing,
        .heatKernelRegularization], .periodicIndexDefinition) ∧
    (argument colors).stepRule? .transportPeriodicIndex =
      some ([.periodicFiniteVolumeSetup, .periodicWeakCoupling,
        .periodicIndexTransport, .calculatedPeriodicIndexBranches],
        .periodicIndexMagnitudeAllVolumes) ∧
    (argument colors).stepRule? .inferPeriodicZeroEnergyState =
      some ([.nonzeroIndexForcesZeroEnergyState, .periodicIndexNonzero],
        .periodicZeroEnergyState) ∧
    (argument colors).stepRule? .concludeInfiniteVolumeUnbroken =
      some ([.periodicGroundEnergyEveryVolume,
        .everyFiniteVolumeImpliesInfiniteVolume],
        .infiniteVolumeSupersymmetryUnbroken) ∧
    (argument colors).stepRule? .regularizeTwistedTrace =
      some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing],
        .twistedHeatKernelRegularization) ∧
    (argument colors).stepRule? .defineTwistedIndex =
      some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing,
        .twistedHeatKernelRegularization],
        .twistedIndexDefinition) ∧
    (argument colors).stepRule? .transportTwistedIndex =
      some ([.twistedAdmissibleDeformationCriterion,
        .indexDeformationInvariance, .calculatedTwistedIndex],
        .twistedIndexAllVolumes) ∧
    (argument colors).stepRule? .concludeByTwistedRoute =
      some ([.twistedGroundEnergyEveryVolume,
        .everyTwistedFiniteVolumeImpliesInfiniteVolume,
        .boundaryConditionIndependence],
        .twistedRouteInfiniteVolumeUnbroken)

private def scope_and_flux_step_rules_name_inherited_outputs
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .deriveGlobalTwistedIndexZero =
      some ([.brokenSymmetryTwistEnergy, .globalTwistedIndexDefinition,
        .nonzeroEnergyExcludesZeroStates], .globalTwistedIndexZero) ∧
    (argument colors).stepRule? .deriveFiniteBoundaryIndexDependence =
      some ([.globalTwistedIndexZero,
        .ordinaryPeriodicIndexCanRemainNonzero],
        .finiteBoundaryIndexDependence) ∧
    (argument colors).stepRule? .identifyOrdinaryFluxShiftAction =
      some ([.periodicGaugeShifts, .fluxCalculationContract],
        .ordinaryFluxShiftAction) ∧
    (argument colors).stepRule? .identifyCartanIndependentZeroWavefunctions =
      some ([.periodicBosonicGroundState, .fluxCalculationContract],
        .periodicCartanIndependentWavefunctions) ∧
    (argument colors).stepRule? .evaluateOrdinaryFluxSectors =
      some ([.theoryScope, .calculatedPeriodicIndexBranches,
        .fluxSupersymmetryCommutation, .ordinaryFluxShiftAction,
        .periodicCartanIndependentWavefunctions, .ordinaryZeroFluxSupport,
        .ordinaryFluxEvaluationContract],
        .ordinaryFluxSectorIndices) ∧
    (argument colors).stepRule? .identifyTwistedTransverseFluxInvariance =
      some ([.calculatedTwistedIndex, .fluxCalculationContract],
        .twistedTransverseFluxInvariance) ∧
    (argument colors).stepRule? .constructTwistedParallelFluxEigenstates =
      some ([.twistedSectorCount, .fluxCalculationContract],
        .twistedParallelFluxEigenstates) ∧
    (argument colors).stepRule? .evaluateTwistedFluxSectors =
      some ([.theoryScope, .calculatedTwistedIndex,
        .fluxSupersymmetryCommutation, .twistedTransverseFluxInvariance,
        .twistedParallelFluxEigenstates, .twistedFluxEvaluationContract],
        .twistedFluxSectorIndices)

private def chiral_step_rules_name_inherited_outputs
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .boundFiniteVolumeGroundStates =
      some ([.periodicIndexDefinition, .periodicIndexMagnitudeAllVolumes],
        .finiteVolumeGroundStateMultiplicity) ∧
    (argument colors).stepRule? .identifyZeroModeChiralCharges =
      some ([.periodicChiralChargeSequence,
        .trueInvariantBranchSelection], .chiralChargeTower) ∧
    (argument colors).stepRule? .formFourierVacuumCandidates =
      some ([.chiralChargeTower, .chiralVacuumCount,
        .chiralFourierEvaluationContract],
        .chiralFourierVacua) ∧
    (argument colors).stepRule? .stateLargeVolumeIdentification =
      some ([.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
        .chiralLargeVolumeIdentificationContract],
        .largeVolumeVacuumIdentification) ∧
    (argument colors).stepRule? .interpretChiralVacua =
      some ([.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
        .chiralChargeTower, .chiralFourierVacua,
        .largeVolumeVacuumIdentification], .chiralVacuumInterpretation)

def dependent_step_rules_name_inherited_outputs (colors : Nat) : Prop :=
  periodic_and_twisted_step_rules_name_inherited_outputs colors ∧
    scope_and_flux_step_rules_name_inherited_outputs colors ∧
      chiral_step_rules_name_inherited_outputs colors

theorem dependent_steps_name_inherited_outputs (colors : Nat) :
    dependent_step_rules_name_inherited_outputs colors := by
  have invariant :
      dependent_step_rules_name_inherited_outputs colors =
        dependent_step_rules_name_inherited_outputs 0 := by
    rfl
  rw [invariant]
  unfold dependent_step_rules_name_inherited_outputs
  constructor
  · unfold periodic_and_twisted_step_rules_name_inherited_outputs
    native_decide
  constructor
  · unfold scope_and_flux_step_rules_name_inherited_outputs
    native_decide
  · unfold chiral_step_rules_name_inherited_outputs
    native_decide

/--
Both index-definition routes consume the beta-independent regulated trace
rather than treating regularization as an unused neighboring claim.
-/
theorem index_definition_routes_consume_beta_independent_regularization
    (colors : Nat) :
    (argument colors).stepRule? .definePeriodicIndex =
        some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing,
          .heatKernelRegularization], .periodicIndexDefinition) ∧
      (argument colors).stepRule? .defineTwistedIndex =
        some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing,
          .twistedHeatKernelRegularization], .twistedIndexDefinition) := by
  have invariant :
      ((argument colors).stepRule? .definePeriodicIndex =
          some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing,
            .heatKernelRegularization], .periodicIndexDefinition) ∧
        (argument colors).stepRule? .defineTwistedIndex =
          some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing,
            .twistedHeatKernelRegularization], .twistedIndexDefinition)) =
        ((argument 0).stepRule? .definePeriodicIndex =
          some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing,
            .heatKernelRegularization], .periodicIndexDefinition) ∧
        (argument 0).stepRule? .defineTwistedIndex =
          some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing,
            .twistedHeatKernelRegularization], .twistedIndexDefinition)) := by
    rfl
  rw [invariant]
  native_decide

/--
The beta-independent trace is derived through the positive-energy pairing
principle in both finite-volume branches.
-/
theorem regularization_routes_consume_positive_energy_pairing
    (colors : Nat) :
    (argument colors).stepRule? .regularizePeriodicTrace =
        some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing],
          .heatKernelRegularization) ∧
      (argument colors).stepRule? .regularizeTwistedTrace =
        some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing],
          .twistedHeatKernelRegularization) := by
  have invariant :
      ((argument colors).stepRule? .regularizePeriodicTrace =
          some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing],
            .heatKernelRegularization) ∧
        (argument colors).stepRule? .regularizeTwistedTrace =
          some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing],
            .twistedHeatKernelRegularization)) =
        ((argument 0).stepRule? .regularizePeriodicTrace =
          some ([.periodicFiniteVolumeSetup, .positiveEnergyPairing],
            .heatKernelRegularization) ∧
        (argument 0).stepRule? .regularizeTwistedTrace =
          some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing],
            .twistedHeatKernelRegularization)) := by
    rfl
  rw [invariant]
  native_decide

/--
The foundational route introduces paper-local setup, imported principles, and
scope qualifications as independent inputs. Only the later regularization,
index-definition, transport, and zero-energy steps apply those inputs.
-/
theorem foundational_raw_inputs_are_premise_free (colors : Nat) :
    (argument colors).stepRule? .specifyTheory =
        some ([], .theoryScope) ∧
      (argument colors).stepRule? .choosePeriodicFiniteVolume =
        some ([], .periodicFiniteVolumeSetup) ∧
      (argument colors).stepRule? .pairPositiveEnergyStates =
        some ([], .positiveEnergyPairing) ∧
      (argument colors).stepRule? .stateAdmissibilityCriterion =
        some ([], .admissibleDeformationCriterion) ∧
      (argument colors).stepRule? .stateIndexDeformationInvariance =
        some ([], .indexDeformationInvariance) ∧
      (argument colors).stepRule? .stateZeroEnergyCriterion =
        some ([], .zeroEnergyStateMeansFiniteVolumeUnbroken) ∧
      (argument colors).stepRule? .stateInfiniteVolumeLimit =
        some ([], .everyFiniteVolumeImpliesInfiniteVolume) ∧
      (argument colors).stepRule? .establishZeroIndexLimitation =
        some ([], .zeroIndexInconclusive) := by
  have invariant :
      ((argument colors).stepRule? .specifyTheory =
          some ([], .theoryScope) ∧
        (argument colors).stepRule? .choosePeriodicFiniteVolume =
          some ([], .periodicFiniteVolumeSetup) ∧
        (argument colors).stepRule? .pairPositiveEnergyStates =
          some ([], .positiveEnergyPairing) ∧
        (argument colors).stepRule? .stateAdmissibilityCriterion =
          some ([], .admissibleDeformationCriterion) ∧
        (argument colors).stepRule? .stateIndexDeformationInvariance =
          some ([], .indexDeformationInvariance) ∧
        (argument colors).stepRule? .stateZeroEnergyCriterion =
          some ([], .zeroEnergyStateMeansFiniteVolumeUnbroken) ∧
        (argument colors).stepRule? .stateInfiniteVolumeLimit =
          some ([], .everyFiniteVolumeImpliesInfiniteVolume) ∧
        (argument colors).stepRule? .establishZeroIndexLimitation =
          some ([], .zeroIndexInconclusive)) =
        ((argument 0).stepRule? .specifyTheory =
          some ([], .theoryScope) ∧
        (argument 0).stepRule? .choosePeriodicFiniteVolume =
          some ([], .periodicFiniteVolumeSetup) ∧
        (argument 0).stepRule? .pairPositiveEnergyStates =
          some ([], .positiveEnergyPairing) ∧
        (argument 0).stepRule? .stateAdmissibilityCriterion =
          some ([], .admissibleDeformationCriterion) ∧
        (argument 0).stepRule? .stateIndexDeformationInvariance =
          some ([], .indexDeformationInvariance) ∧
        (argument 0).stepRule? .stateZeroEnergyCriterion =
          some ([], .zeroEnergyStateMeansFiniteVolumeUnbroken) ∧
        (argument 0).stepRule? .stateInfiniteVolumeLimit =
          some ([], .everyFiniteVolumeImpliesInfiniteVolume) ∧
        (argument 0).stepRule? .establishZeroIndexLimitation =
          some ([], .zeroIndexInconclusive)) := by
    rfl
  rw [invariant]
  native_decide

private def ordinary_periodic_contract_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .supplyPeriodicReductionContract =
      some ([], .periodicReductionContract) ∧
    (argument colors).stepRule? .supplyPeriodicGaugeConstraintContract =
      some ([], .periodicGaugeConstraintContract) ∧
    (argument colors).stepRule? .supplyPeriodicCalculationContract =
      some ([], .periodicCalculationContract) ∧
    (argument colors).stepRule? .supplyPeriodicEvaluationContract =
      some ([], .periodicEvaluationContract)

/--
The section-8 weak-coupling, gauge, zero-mode, and branch-evaluation
packages are explicit source hypotheses rather than hidden theorem
parameters.
-/
theorem ordinary_periodic_contracts_are_independent_hypotheses
    (colors : Nat) :
    ordinary_periodic_contract_rules colors := by
  have invariant :
      ordinary_periodic_contract_rules colors =
        ordinary_periodic_contract_rules 0 := by
    rfl
  rw [invariant]
  unfold ordinary_periodic_contract_rules
  native_decide

private def ordinary_periodic_reduction_and_gauge_step_rules
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .chooseWeakCouplingCalculationPoint =
      some ([.periodicReductionContract], .periodicWeakCoupling) ∧
    (argument colors).stepRule? .classifyPeriodicFlatConnections =
      some ([.periodicReductionContract], .periodicFlatConnections) ∧
    (argument colors).stepRule? .identifyNonzeroMomentumScale =
      some ([.periodicReductionContract],
        .periodicNonzeroMomentumScale) ∧
    (argument colors).stepRule? .identifyZeroModeScale =
      some ([.periodicReductionContract], .periodicZeroModeScale) ∧
    (argument colors).stepRule? .reduceToPeriodicZeroModes =
      some ([.periodicReductionContract], .periodicZeroModeReduction) ∧
    (argument colors).stepRule? .identifyPeriodicGaugeShifts =
      some ([.periodicGaugeConstraintContract], .periodicGaugeShifts) ∧
    (argument colors).stepRule? .statePeriodicGaussLawConstraint =
      some ([.periodicGaugeConstraintContract],
        .periodicGaussLawConstraint) ∧
    (argument colors).stepRule? .inferPeriodicCartanVariables =
      some ([.periodicGaugeShifts, .periodicGaussLawConstraint,
        .periodicGaugeConstraintContract], .periodicCartanVariables) ∧
    (argument colors).stepRule? .identifyWeylGaugeTransformations =
      some ([.periodicGaugeConstraintContract],
        .periodicWeylTransformationsConnected) ∧
    (argument colors).stepRule? .imposeWeylInvariance =
      some ([.periodicWeylTransformationsConnected,
        .periodicGaussLawConstraint, .periodicGaugeConstraintContract],
        .periodicPhysicalWeylInvariance)

theorem ordinary_periodic_reduction_and_gauge_steps_apply_exact_contracts
    (colors : Nat) :
    ordinary_periodic_reduction_and_gauge_step_rules colors := by
  have invariant :
      ordinary_periodic_reduction_and_gauge_step_rules colors =
        ordinary_periodic_reduction_and_gauge_step_rules 0 := by
    rfl
  rw [invariant]
  unfold ordinary_periodic_reduction_and_gauge_step_rules
  native_decide

private def ordinary_periodic_zero_mode_step_rules
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .specializeSURank =
      some ([.periodicCalculationContract], .suRankRelation) ∧
    (argument colors).stepRule? .computeBosonicZeroModeGroundState =
      some ([.periodicCalculationContract],
        .periodicBosonicGroundState) ∧
    (argument colors).stepRule? .countFermionicCartanPairs =
      some ([.periodicCalculationContract],
        .periodicFermionicPairCount) ∧
    (argument colors).stepRule? .generateInvariantPairTower =
      some ([.periodicCalculationContract], .periodicPairCreationTower) ∧
    (argument colors).stepRule? .selectTrueInvariantCandidateTower =
      some ([.periodicCalculationContract],
        .periodicTrueInvariantCandidateCount) ∧
    (argument colors).stepRule? .determineCommonParity =
      some ([.periodicCalculationContract], .periodicCommonParity) ∧
    (argument colors).stepRule? .constructPseudoInvariantMultiplet =
      some ([.periodicCalculationContract],
        .periodicPseudoInvariantMultiplet) ∧
    (argument colors).stepRule? .computeZeroModeChiralChargeSequence =
      some ([.periodicCalculationContract],
        .periodicChiralChargeSequence) ∧
    (argument colors).stepRule? .retainWeylSignAmbiguity =
      some ([.periodicCalculationContract], .periodicSignAmbiguity) ∧
    (argument colors).stepRule? .evaluatePeriodicZeroModeIndex =
      some ([.theoryScope, .periodicWeakCoupling,
        .periodicFlatConnections, .periodicNonzeroMomentumScale,
        .periodicZeroModeScale, .periodicZeroModeReduction,
        .periodicGaugeShifts, .periodicGaussLawConstraint,
        .periodicCartanVariables, .periodicWeylTransformationsConnected,
        .periodicPhysicalWeylInvariance, .suRankRelation,
        .periodicBosonicGroundState, .periodicFermionicPairCount,
        .periodicPairCreationTower, .periodicTrueInvariantCandidateCount,
        .periodicCommonParity, .periodicPseudoInvariantMultiplet,
        .periodicSignAmbiguity, .periodicEvaluationContract],
        .calculatedPeriodicIndexBranches)

theorem ordinary_periodic_zero_mode_steps_apply_exact_contracts
    (colors : Nat) :
    ordinary_periodic_zero_mode_step_rules colors := by
  have invariant :
      ordinary_periodic_zero_mode_step_rules colors =
        ordinary_periodic_zero_mode_step_rules 0 := by
    rfl
  rw [invariant]
  unfold ordinary_periodic_zero_mode_step_rules
  native_decide

private def ordinary_periodic_transport_step_rules
    (colors : Nat) : Prop :=
  (argument colors).stepRule? .takePeriodicIndexMagnitude =
      some ([.calculatedPeriodicIndexBranches],
        .calculatedPeriodicIndexMagnitude) ∧
    (argument colors).stepRule? .transportPeriodicIndex =
      some ([.periodicFiniteVolumeSetup, .periodicWeakCoupling,
        .periodicIndexTransport, .calculatedPeriodicIndexBranches],
        .periodicIndexMagnitudeAllVolumes) ∧
    (argument colors).stepRule? .inferPeriodicIndexNonzero =
      some ([.theoryScope, .periodicIndexMagnitudeAllVolumes],
        .periodicIndexNonzero) ∧
    (argument colors).stepRule? .inferPeriodicZeroEnergyState =
      some ([.nonzeroIndexForcesZeroEnergyState, .periodicIndexNonzero],
        .periodicZeroEnergyState) ∧
    (argument colors).stepRule? .extendPeriodicZeroEnergyAcrossVolumes =
      some ([.periodicZeroEnergyState,
        .zeroEnergyStateMeansFiniteVolumeUnbroken],
        .periodicGroundEnergyEveryVolume) ∧
    (argument colors).stepRule? .concludeInfiniteVolumeUnbroken =
      some ([.periodicGroundEnergyEveryVolume,
        .everyFiniteVolumeImpliesInfiniteVolume],
        .infiniteVolumeSupersymmetryUnbroken)

theorem ordinary_periodic_transport_steps_apply_exact_semantic_inputs
    (colors : Nat) :
    ordinary_periodic_transport_step_rules colors := by
  have invariant :
      ordinary_periodic_transport_step_rules colors =
        ordinary_periodic_transport_step_rules 0 := by
    rfl
  rw [invariant]
  unfold ordinary_periodic_transport_step_rules
  native_decide

private def twisted_contract_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .supplyTwistedFiniteVolumeIndexContract =
      some ([], .twistedFiniteVolumeIndexContract) ∧
    (argument colors).stepRule? .supplyTwistedSectorCalculationContract =
      some ([], .twistedSectorCalculationContract) ∧
    (argument colors).stepRule? .supplyTwistedSectorEvaluationContract =
      some ([], .twistedSectorEvaluationContract)

/--
The all-volume regulator, section-7 classification package, and checked
sector-sum evaluation are explicit source hypotheses rather than hidden
coverage parameters.
-/
theorem twisted_contracts_are_independent_hypotheses
    (colors : Nat) :
    twisted_contract_rules colors := by
  have invariant :
      twisted_contract_rules colors =
        twisted_contract_rules 0 := by
    rfl
  rw [invariant]
  unfold twisted_contract_rules
  native_decide

private def twisted_sector_step_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .chooseTwistedFiniteVolume =
      some ([.twistedFiniteVolumeIndexContract,
        .twistedSectorCalculationContract], .twistedFiniteVolumeSetup) ∧
    (argument colors).stepRule? .connectTwistedVolumesToCalculation =
      some ([], .twistedAdmissibleDeformationCriterion) ∧
    (argument colors).stepRule? .eliminateTwistedZeroMode =
      some ([.twistedSectorCalculationContract],
        .twistedZeroModeElimination) ∧
    (argument colors).stepRule? .classifyTwistedZeroEnergyConfigurations =
      some ([.twistedZeroModeElimination,
        .twistedSectorCalculationContract],
        .twistedPureGaugeClassification) ∧
    (argument colors).stepRule? .computeOneTwistedSector =
      some ([.twistedZeroModeElimination,
        .twistedPureGaugeClassification,
        .twistedSectorCalculationContract],
        .twistedSectorGroundState) ∧
    (argument colors).stepRule? .countFixedThetaSectors =
      some ([.theoryScope, .twistedPureGaugeClassification,
        .twistedSectorCalculationContract], .twistedSectorCount) ∧
    (argument colors).stepRule? .sumTwistedSectors =
      some ([.theoryScope, .twistedFiniteVolumeSetup,
        .twistedZeroModeElimination, .twistedPureGaugeClassification,
        .twistedSectorGroundState, .twistedSectorCount,
        .twistedSectorEvaluationContract], .calculatedTwistedIndex)

theorem twisted_sector_steps_apply_exact_contracts
    (colors : Nat) :
    twisted_sector_step_rules colors := by
  have invariant :
      twisted_sector_step_rules colors =
        twisted_sector_step_rules 0 := by
    rfl
  rw [invariant]
  unfold twisted_sector_step_rules
  native_decide

private def twisted_transport_step_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .regularizeTwistedTrace =
      some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing],
        .twistedHeatKernelRegularization) ∧
    (argument colors).stepRule? .defineTwistedIndex =
      some ([.twistedFiniteVolumeSetup, .positiveEnergyPairing,
        .twistedHeatKernelRegularization], .twistedIndexDefinition) ∧
    (argument colors).stepRule? .transportTwistedIndex =
      some ([.twistedAdmissibleDeformationCriterion,
        .indexDeformationInvariance, .calculatedTwistedIndex],
        .twistedIndexAllVolumes) ∧
    (argument colors).stepRule? .stateTwistedNonzeroIndexCriterion =
      some ([.twistedIndexDefinition],
        .twistedNonzeroIndexForcesZeroEnergyState) ∧
    (argument colors).stepRule? .stateTwistedZeroEnergyCriterion =
      some ([], .twistedZeroEnergyStateMeansFiniteVolumeUnbroken) ∧
    (argument colors).stepRule? .inferTwistedIndexNonzero =
      some ([.theoryScope, .twistedIndexAllVolumes],
        .twistedIndexNonzero) ∧
    (argument colors).stepRule? .inferTwistedZeroEnergyState =
      some ([.twistedNonzeroIndexForcesZeroEnergyState,
        .twistedIndexNonzero], .twistedZeroEnergyState) ∧
    (argument colors).stepRule? .inferTwistedFiniteVolumeUnbroken =
      some ([.twistedZeroEnergyState,
        .twistedZeroEnergyStateMeansFiniteVolumeUnbroken],
        .twistedFiniteVolumeUnbroken) ∧
    (argument colors).stepRule? .extendTwistedZeroEnergyAcrossVolumes =
      some ([.twistedZeroEnergyState,
        .twistedZeroEnergyStateMeansFiniteVolumeUnbroken],
        .twistedGroundEnergyEveryVolume) ∧
    (argument colors).stepRule? .stateTwistedInfiniteVolumeLimit =
      some ([], .everyTwistedFiniteVolumeImpliesInfiniteVolume) ∧
    (argument colors).stepRule? .stateBoundaryConditionIndependence =
      some ([], .boundaryConditionIndependence) ∧
    (argument colors).stepRule? .concludeByTwistedRoute =
      some ([.twistedGroundEnergyEveryVolume,
        .everyTwistedFiniteVolumeImpliesInfiniteVolume,
        .boundaryConditionIndependence],
        .twistedRouteInfiniteVolumeUnbroken)

theorem twisted_transport_steps_apply_exact_semantic_inputs
    (colors : Nat) :
    twisted_transport_step_rules colors := by
  have invariant :
      twisted_transport_step_rules colors =
        twisted_transport_step_rules 0 := by
    rfl
  rw [invariant]
  unfold twisted_transport_step_rules
  native_decide

private def finite_boundary_scope_step_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .stateCommutingGlobalSymmetry =
      some ([], .commutingGlobalSymmetry) ∧
    (argument colors).stepRule? .stateSpontaneouslyBrokenGlobalSymmetry =
      some ([], .spontaneouslyBrokenGlobalSymmetry) ∧
    (argument colors).stepRule?
        .supplyBrokenSymmetryTwistEnergyPrinciple =
      some ([], .brokenSymmetryTwistEnergyPrinciple) ∧
    (argument colors).stepRule? .inferBrokenSymmetryTwistEnergy =
      some ([.commutingGlobalSymmetry,
        .spontaneouslyBrokenGlobalSymmetry,
        .brokenSymmetryTwistEnergyPrinciple],
        .brokenSymmetryTwistEnergy) ∧
    (argument colors).stepRule? .defineGlobalTwistedIndex =
      some ([], .globalTwistedIndexDefinition) ∧
    (argument colors).stepRule? .stateNonzeroEnergyZeroStateCriterion =
      some ([], .nonzeroEnergyExcludesZeroStates) ∧
    (argument colors).stepRule? .deriveGlobalTwistedIndexZero =
      some ([.brokenSymmetryTwistEnergy, .globalTwistedIndexDefinition,
        .nonzeroEnergyExcludesZeroStates], .globalTwistedIndexZero) ∧
    (argument colors).stepRule?
        .stateOrdinaryPeriodicNonzeroPossibility =
      some ([], .ordinaryPeriodicIndexCanRemainNonzero) ∧
    (argument colors).stepRule? .deriveFiniteBoundaryIndexDependence =
      some ([.globalTwistedIndexZero,
        .ordinaryPeriodicIndexCanRemainNonzero],
        .finiteBoundaryIndexDependence)

/--
The finite-boundary warning keeps the broken-symmetry twist-energy bridge as
an explicit source contract and applies every later step to its declared
premises.
-/
theorem finite_boundary_scope_steps_apply_exact_contract
    (colors : Nat) :
    finite_boundary_scope_step_rules colors := by
  have invariant :
      finite_boundary_scope_step_rules colors =
        finite_boundary_scope_step_rules 0 := by
    rfl
  rw [invariant]
  unfold finite_boundary_scope_step_rules
  native_decide

private def flux_contract_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .supplyFluxCalculationContract =
      some ([], .fluxCalculationContract) ∧
    (argument colors).stepRule? .supplyOrdinaryFluxEvaluationContract =
      some ([], .ordinaryFluxEvaluationContract) ∧
    (argument colors).stepRule? .supplyTwistedFluxEvaluationContract =
      some ([], .twistedFluxEvaluationContract)

/--
The section-8 flux bridges and the two branch-specific sector evaluations
enter as explicit source hypotheses.
-/
theorem flux_contracts_are_independent_hypotheses
    (colors : Nat) :
    flux_contract_rules colors := by
  have invariant :
      flux_contract_rules colors =
        flux_contract_rules 0 := by
    rfl
  rw [invariant]
  unfold flux_contract_rules
  native_decide

private def flux_step_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .stateFluxSupersymmetryCommutation =
      some ([.theoryScope, .fluxCalculationContract],
        .fluxSupersymmetryCommutation) ∧
    (argument colors).stepRule? .identifyOrdinaryFluxShiftAction =
      some ([.periodicGaugeShifts, .fluxCalculationContract],
        .ordinaryFluxShiftAction) ∧
    (argument colors).stepRule?
        .identifyCartanIndependentZeroWavefunctions =
      some ([.periodicBosonicGroundState, .fluxCalculationContract],
        .periodicCartanIndependentWavefunctions) ∧
    (argument colors).stepRule? .locateOrdinaryZeroFluxSupport =
      some ([.ordinaryFluxShiftAction,
        .periodicCartanIndependentWavefunctions,
        .fluxCalculationContract], .ordinaryZeroFluxSupport) ∧
    (argument colors).stepRule? .evaluateOrdinaryFluxSectors =
      some ([.theoryScope, .calculatedPeriodicIndexBranches,
        .fluxSupersymmetryCommutation, .ordinaryFluxShiftAction,
        .periodicCartanIndependentWavefunctions, .ordinaryZeroFluxSupport,
        .ordinaryFluxEvaluationContract], .ordinaryFluxSectorIndices) ∧
    (argument colors).stepRule? .identifyTwistedTransverseFluxInvariance =
      some ([.calculatedTwistedIndex, .fluxCalculationContract],
        .twistedTransverseFluxInvariance) ∧
    (argument colors).stepRule? .constructTwistedParallelFluxEigenstates =
      some ([.twistedSectorCount, .fluxCalculationContract],
        .twistedParallelFluxEigenstates) ∧
    (argument colors).stepRule? .evaluateTwistedFluxSectors =
      some ([.theoryScope, .calculatedTwistedIndex,
        .fluxSupersymmetryCommutation, .twistedTransverseFluxInvariance,
        .twistedParallelFluxEigenstates, .twistedFluxEvaluationContract],
        .twistedFluxSectorIndices)

theorem flux_steps_apply_exact_contracts
    (colors : Nat) :
    flux_step_rules colors := by
  have invariant :
      flux_step_rules colors =
        flux_step_rules 0 := by
    rfl
  rw [invariant]
  unfold flux_step_rules
  native_decide

private def chiral_contract_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .supplyChiralCalculationContract =
      some ([], .chiralCalculationContract) ∧
    (argument colors).stepRule?
        .supplyChiralVacuumCountEvaluationContract =
      some ([], .chiralVacuumCountEvaluationContract) ∧
    (argument colors).stepRule? .supplyChiralBranchSelectionContract =
      some ([], .chiralBranchSelectionContract) ∧
    (argument colors).stepRule? .supplyChiralFourierEvaluationContract =
      some ([], .chiralFourierEvaluationContract) ∧
    (argument colors).stepRule?
        .supplyChiralLargeVolumeIdentificationContract =
      some ([], .chiralLargeVolumeIdentificationContract)

/--
Section 8's anomaly, branch-selection, Fourier, and large-volume bridges
enter as explicit source hypotheses rather than consequences of route
certificates.
-/
theorem chiral_contracts_are_independent_hypotheses
    (colors : Nat) :
    chiral_contract_rules colors := by
  have invariant :
      chiral_contract_rules colors =
        chiral_contract_rules 0 := by
    rfl
  rw [invariant]
  unfold chiral_contract_rules
  native_decide

private def chiral_step_rules (colors : Nat) : Prop :=
  (argument colors).stepRule? .boundFiniteVolumeGroundStates =
      some ([.periodicIndexDefinition, .periodicIndexMagnitudeAllVolumes],
        .finiteVolumeGroundStateMultiplicity) ∧
    (argument colors).stepRule? .identifyClassicalChiralSymmetry =
      some ([.theoryScope, .chiralCalculationContract],
        .classicalChiralSymmetry) ∧
    (argument colors).stepRule? .calculateChiralAnomaly =
      some ([.classicalChiralSymmetry, .chiralCalculationContract],
        .anomalyReducedChiralSymmetry) ∧
    (argument colors).stepRule? .hypothesizeGluinoCondensate =
      some ([], .gluinoCondensateHypothesis) ∧
    (argument colors).stepRule? .inferResidualTwofoldSymmetry =
      some ([.anomalyReducedChiralSymmetry,
        .gluinoCondensateHypothesis, .chiralCalculationContract],
        .residualTwofoldChiralSymmetry) ∧
    (argument colors).stepRule? .countChiralVacua =
      some ([.theoryScope, .anomalyReducedChiralSymmetry,
        .residualTwofoldChiralSymmetry,
        .chiralVacuumCountEvaluationContract], .chiralVacuumCount) ∧
    (argument colors).stepRule? .selectTrueInvariantBranch =
      some ([.periodicSignAmbiguity, .chiralBranchSelectionContract],
        .trueInvariantBranchSelection) ∧
    (argument colors).stepRule? .identifyZeroModeChiralCharges =
      some ([.periodicChiralChargeSequence,
        .trueInvariantBranchSelection], .chiralChargeTower) ∧
    (argument colors).stepRule? .formFourierVacuumCandidates =
      some ([.chiralChargeTower, .chiralVacuumCount,
        .chiralFourierEvaluationContract], .chiralFourierVacua) ∧
    (argument colors).stepRule? .stateLargeVolumeIdentification =
      some ([.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
        .chiralLargeVolumeIdentificationContract],
        .largeVolumeVacuumIdentification) ∧
    (argument colors).stepRule? .interpretChiralVacua =
      some ([.finiteVolumeGroundStateMultiplicity, .chiralVacuumCount,
        .chiralChargeTower, .chiralFourierVacua,
        .largeVolumeVacuumIdentification], .chiralVacuumInterpretation)

theorem chiral_steps_apply_exact_contracts
    (colors : Nat) :
    chiral_step_rules colors := by
  have invariant :
      chiral_step_rules colors =
        chiral_step_rules 0 := by
    rfl
  rw [invariant]
  unfold chiral_step_rules
  native_decide

def dependent_routes_consume_certified_predecessor_outputs_property
    (colors : Nat) : Prop :=
  (argument colors).ClaimReliesOnStep
      .infiniteVolumeSupersymmetryUnbroken
      .connectPeriodicVolumesToCalculation ∧
    (argument colors).ClaimReliesOnStep
      .infiniteVolumeSupersymmetryUnbroken
      .evaluatePeriodicZeroModeIndex ∧
    (argument colors).ClaimReliesOnStep
      .infiniteVolumeSupersymmetryUnbroken
      .stateNonzeroIndexCriterion ∧
    (argument colors).ClaimReliesOnStep
      .infiniteVolumeSupersymmetryUnbroken
      .regularizePeriodicTrace ∧
    (argument colors).ClaimReliesOnStep
      .twistedRouteInfiniteVolumeUnbroken
      .pairPositiveEnergyStates ∧
    (argument colors).ClaimReliesOnStep
      .twistedRouteInfiniteVolumeUnbroken
      .regularizeTwistedTrace ∧
    (argument colors).ClaimReliesOnStep
      .twistedRouteInfiniteVolumeUnbroken
      .sumTwistedSectors ∧
    (argument colors).ClaimReliesOnStep
      .twistedRouteInfiniteVolumeUnbroken
      .stateBoundaryConditionIndependence ∧
    (argument colors).ClaimReliesOnStep
      .ordinaryFluxSectorIndices .evaluatePeriodicZeroModeIndex ∧
    (argument colors).ClaimReliesOnStep
      .twistedFluxSectorIndices .sumTwistedSectors ∧
    (argument colors).ClaimReliesOnStep
      .finiteBoundaryIndexDependence .inferBrokenSymmetryTwistEnergy ∧
    (argument colors).ClaimReliesOnStep
      .finiteBoundaryIndexDependence
      .stateOrdinaryPeriodicNonzeroPossibility ∧
    (argument colors).ClaimReliesOnStep
      .chiralVacuumInterpretation .evaluatePeriodicZeroModeIndex ∧
    (argument colors).ClaimReliesOnStep
      .chiralVacuumInterpretation .calculateChiralAnomaly ∧
    (argument colors).ClaimReliesOnStep
      .chiralVacuumInterpretation .hypothesizeGluinoCondensate ∧
    (argument colors).ClaimReliesOnStep
      .chiralVacuumInterpretation .selectTrueInvariantBranch ∧
    (argument colors).ClaimReliesOnStep
      .chiralVacuumInterpretation .stateLargeVolumeIdentification

theorem dependent_routes_consume_certified_predecessor_outputs
    (colors : Nat) :
    dependent_routes_consume_certified_predecessor_outputs_property colors := by
  have invariant :
      dependent_routes_consume_certified_predecessor_outputs_property colors =
        dependent_routes_consume_certified_predecessor_outputs_property 0 := by
    rfl
  rw [invariant]
  unfold dependent_routes_consume_certified_predecessor_outputs_property
  native_decide

/--
Section 8's general boundary-condition warning is not a consequence of the
particular SU(N) periodic or magnetic-flux index calculations.
-/
theorem finite_boundary_scope_does_not_inherit_su_index_computations
    (colors : Nat) :
    (argument colors).ClaimIndependentOfStep
        .finiteBoundaryIndexDependence .evaluatePeriodicZeroModeIndex ∧
      (argument colors).ClaimIndependentOfStep
        .finiteBoundaryIndexDependence .sumTwistedSectors := by
  have invariant :
      ((argument colors).ClaimIndependentOfStep
          .finiteBoundaryIndexDependence .evaluatePeriodicZeroModeIndex ∧
        (argument colors).ClaimIndependentOfStep
          .finiteBoundaryIndexDependence .sumTwistedSectors) =
        ((argument 0).ClaimIndependentOfStep
          .finiteBoundaryIndexDependence .evaluatePeriodicZeroModeIndex ∧
        (argument 0).ClaimIndependentOfStep
          .finiteBoundaryIndexDependence .sumTwistedSectors) := by
    rfl
  rw [invariant]
  native_decide

/--
The section-8 flux refinement and qualified chiral interpretation are
downstream of the ordinary index result; neither feeds the main no-breaking
conclusion back upstream.
-/
theorem main_nonbreaking_conclusion_does_not_consume_later_extensions
    (colors : Nat) :
    (argument colors).ClaimIndependentOfStep
        .infiniteVolumeSupersymmetryUnbroken .evaluateTwistedFluxSectors ∧
      (argument colors).ClaimIndependentOfStep
        .infiniteVolumeSupersymmetryUnbroken .interpretChiralVacua ∧
      (argument colors).ClaimIndependentOfStep
        .infiniteVolumeSupersymmetryUnbroken
        .deriveFiniteBoundaryIndexDependence := by
  have invariant :
      ((argument colors).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken
          .evaluateTwistedFluxSectors ∧
        (argument colors).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken .interpretChiralVacua ∧
        (argument colors).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken
          .deriveFiniteBoundaryIndexDependence) =
        ((argument 0).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken
          .evaluateTwistedFluxSectors ∧
        (argument 0).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken .interpretChiralVacua ∧
        (argument 0).ClaimIndependentOfStep
          .infiniteVolumeSupersymmetryUnbroken
          .deriveFiniteBoundaryIndexDependence) := by
    rfl
  rw [invariant]
  native_decide

theorem twisted_infinite_volume_conclusion_records_boundary_expectation
    (colors : Nat) :
    (argument colors).ClaimReliesOnJustificationOrigin
      .twistedRouteInfiniteVolumeUnbroken
      .stateBoundaryConditionIndependence .authorExpectation := by
  rfl

theorem twisted_finite_volume_ground_energy_is_independent_of_boundary_expectation
    (colors : Nat) :
    (argument colors).ClaimIndependentOfJustification
      .twistedGroundEnergyEveryVolume .authorExpectation := by
  rfl

theorem chiral_vacuum_interpretation_retains_epistemic_qualifiers
    (colors : Nat) :
    (argument colors).ClaimReliesOnJustification
        .chiralVacuumInterpretation .conjecture ∧
      (argument colors).ClaimReliesOnJustification
        .chiralVacuumInterpretation .authorExpectation ∧
      (argument colors).ClaimReliesOnJustification
        .chiralVacuumInterpretation .interpretiveInference := by
  constructor
  · rfl
  · constructor <;> rfl

theorem chiral_vacuum_interpretation_records_exact_epistemic_origins
    (colors : Nat) :
    (argument colors).ClaimReliesOnJustificationOrigin
        .chiralVacuumInterpretation
        .hypothesizeGluinoCondensate .conjecture ∧
      (argument colors).ClaimReliesOnJustificationOrigin
        .chiralVacuumInterpretation
        .stateLargeVolumeIdentification .authorExpectation ∧
      (argument colors).ClaimReliesOnJustificationOrigin
        .chiralVacuumInterpretation
        .interpretChiralVacua .interpretiveInference := by
  constructor
  · rfl
  · constructor <;> rfl

theorem chiral_vacuum_interpretation_records_branch_selection_origin
    (colors : Nat) :
    (argument colors).ClaimReliesOnJustificationOrigin
      .chiralVacuumInterpretation
      .selectTrueInvariantBranch .authorExpectation := by
  rfl

theorem index_nonbreaking_conclusion_is_independent_of_condensate_conjecture
    (colors : Nat) :
    (argument colors).ClaimIndependentOfJustification
      .infiniteVolumeSupersymmetryUnbroken .conjecture := by
  rfl

theorem finite_boundary_dependence_retains_broken_symmetry_twist_chain :
    ∃ step ∈ steps,
      step.id = .deriveGlobalTwistedIndexZero ∧
        step.premises =
          [.brokenSymmetryTwistEnergy, .globalTwistedIndexDefinition,
           .nonzeroEnergyExcludesZeroStates] ∧
          step.conclusion = .globalTwistedIndexZero := by
  native_decide

end PhysicsLogic.Papers.WittenIndex1982
