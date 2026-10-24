import PhysicsLogic.Papers.WittenIndex1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Fidelity Certificate for Witten's 1982 Index Argument

This module audits the paper-facing logical outline independently of the
source-map computation it checks. The selected ledgers cover the ordinary
periodic calculation, Witten's independent twisted-boundary route, the
finite-boundary-condition warning, both electric-flux refinements, and the
conditional chiral-vacuum interpretation.

The certificate does not turn deferred physics into proved mathematics. In
particular, it keeps the open Weyl-sign issue, the author-qualified
large-volume claims, the gluino-condensate conjecture, and the imported or
deferred calculations visible in the epistemic ledgers.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Logic

namespace Fidelity

open PhysicsLogic.Framework.SupersymmetricOperator
open MomentumRotationCountermodels
open FourChargeOperatorModels

universe u v w

/--
The ordinary periodic route to the paper's main no-breaking conclusion.
This hand-written ledger is intentionally independent of rawSteps.
-/
def ordinaryNonbreakingDependencySteps : List StepId :=
  [
    .concludeInfiniteVolumeUnbroken,
    .extendPeriodicZeroEnergyAcrossVolumes,
    .inferPeriodicZeroEnergyState,
    .stateNonzeroIndexCriterion,
    .definePeriodicIndex,
    .choosePeriodicFiniteVolume,
    .specifyTheory,
    .pairPositiveEnergyStates,
    .regularizePeriodicTrace,
    .inferPeriodicIndexNonzero,
    .transportPeriodicIndex,
    .chooseWeakCouplingCalculationPoint,
    .supplyPeriodicReductionContract,
    .connectPeriodicVolumesToCalculation,
    .stateAdmissibilityCriterion,
    .stateIndexDeformationInvariance,
    .evaluatePeriodicZeroModeIndex,
    .reduceToPeriodicZeroModes,
    .classifyPeriodicFlatConnections,
    .identifyNonzeroMomentumScale,
    .identifyZeroModeScale,
    .identifyPeriodicGaugeShifts,
    .supplyPeriodicGaugeConstraintContract,
    .statePeriodicGaussLawConstraint,
    .inferPeriodicCartanVariables,
    .identifyWeylGaugeTransformations,
    .imposeWeylInvariance,
    .specializeSURank,
    .supplyPeriodicCalculationContract,
    .computeBosonicZeroModeGroundState,
    .countFermionicCartanPairs,
    .generateInvariantPairTower,
    .selectTrueInvariantCandidateTower,
    .determineCommonParity,
    .constructPseudoInvariantMultiplet,
    .retainWeylSignAmbiguity,
    .supplyPeriodicEvaluationContract,
    .stateZeroEnergyCriterion,
    .stateInfiniteVolumeLimit
  ]

/--
The independent twisted-boundary route retains Witten's explicit
boundary-condition-independence expectation at the final infinite-volume
step, rather than smuggling it into the finite-volume calculation.
-/
def twistedNonbreakingDependencySteps : List StepId :=
  [
    .concludeByTwistedRoute,
    .extendTwistedZeroEnergyAcrossVolumes,
    .inferTwistedZeroEnergyState,
    .stateTwistedNonzeroIndexCriterion,
    .defineTwistedIndex,
    .chooseTwistedFiniteVolume,
    .supplyTwistedFiniteVolumeIndexContract,
    .supplyTwistedSectorCalculationContract,
    .specifyTheory,
    .pairPositiveEnergyStates,
    .regularizeTwistedTrace,
    .inferTwistedIndexNonzero,
    .transportTwistedIndex,
    .connectTwistedVolumesToCalculation,
    .stateIndexDeformationInvariance,
    .sumTwistedSectors,
    .supplyTwistedSectorEvaluationContract,
    .computeOneTwistedSector,
    .eliminateTwistedZeroMode,
    .classifyTwistedZeroEnergyConfigurations,
    .countFixedThetaSectors,
    .stateTwistedZeroEnergyCriterion,
    .stateTwistedInfiniteVolumeLimit,
    .stateBoundaryConditionIndependence
  ]

/--
The general finite-volume boundary-condition warning is intentionally
independent of the specific magnetic-flux computation.
-/
def finiteBoundaryScopeDependencySteps : List StepId :=
  [
    .deriveFiniteBoundaryIndexDependence,
    .deriveGlobalTwistedIndexZero,
    .inferBrokenSymmetryTwistEnergy,
    .supplyBrokenSymmetryTwistEnergyPrinciple,
    .stateCommutingGlobalSymmetry,
    .stateSpontaneouslyBrokenGlobalSymmetry,
    .defineGlobalTwistedIndex,
    .stateNonzeroEnergyZeroStateCriterion,
    .stateOrdinaryPeriodicNonzeroPossibility
  ]

/-- The ordinary electric-flux refinement inherits the periodic calculation. -/
def ordinaryFluxDependencySteps : List StepId :=
  [
    .evaluateOrdinaryFluxSectors,
    .evaluatePeriodicZeroModeIndex,
    .chooseWeakCouplingCalculationPoint,
    .supplyPeriodicReductionContract,
    .specifyTheory,
    .reduceToPeriodicZeroModes,
    .classifyPeriodicFlatConnections,
    .identifyNonzeroMomentumScale,
    .identifyZeroModeScale,
    .identifyPeriodicGaugeShifts,
    .supplyPeriodicGaugeConstraintContract,
    .statePeriodicGaussLawConstraint,
    .inferPeriodicCartanVariables,
    .identifyWeylGaugeTransformations,
    .imposeWeylInvariance,
    .specializeSURank,
    .supplyPeriodicCalculationContract,
    .computeBosonicZeroModeGroundState,
    .countFermionicCartanPairs,
    .generateInvariantPairTower,
    .selectTrueInvariantCandidateTower,
    .determineCommonParity,
    .constructPseudoInvariantMultiplet,
    .retainWeylSignAmbiguity,
    .supplyPeriodicEvaluationContract,
    .supplyFluxCalculationContract,
    .supplyOrdinaryFluxEvaluationContract,
    .stateFluxSupersymmetryCommutation,
    .locateOrdinaryZeroFluxSupport,
    .identifyOrdinaryFluxShiftAction,
    .identifyCartanIndependentZeroWavefunctions
  ]

/-- The twisted electric-flux refinement inherits the sector calculation. -/
def twistedFluxDependencySteps : List StepId :=
  [
    .evaluateTwistedFluxSectors,
    .sumTwistedSectors,
    .supplyTwistedSectorEvaluationContract,
    .computeOneTwistedSector,
    .eliminateTwistedZeroMode,
    .chooseTwistedFiniteVolume,
    .supplyTwistedFiniteVolumeIndexContract,
    .supplyTwistedSectorCalculationContract,
    .specifyTheory,
    .classifyTwistedZeroEnergyConfigurations,
    .countFixedThetaSectors,
    .supplyFluxCalculationContract,
    .supplyTwistedFluxEvaluationContract,
    .stateFluxSupersymmetryCommutation,
    .identifyTwistedTransverseFluxInvariance,
    .constructTwistedParallelFluxEigenstates
  ]

/--
The chiral-vacuum interpretation remains downstream of the ordinary
calculation and retains its conjectural and author-qualified ingredients.
-/
def chiralInterpretationDependencySteps : List StepId :=
  [
    .interpretChiralVacua,
    .boundFiniteVolumeGroundStates,
    .definePeriodicIndex,
    .choosePeriodicFiniteVolume,
    .specifyTheory,
    .pairPositiveEnergyStates,
    .regularizePeriodicTrace,
    .transportPeriodicIndex,
    .chooseWeakCouplingCalculationPoint,
    .supplyPeriodicReductionContract,
    .connectPeriodicVolumesToCalculation,
    .stateAdmissibilityCriterion,
    .stateIndexDeformationInvariance,
    .evaluatePeriodicZeroModeIndex,
    .reduceToPeriodicZeroModes,
    .classifyPeriodicFlatConnections,
    .identifyNonzeroMomentumScale,
    .identifyZeroModeScale,
    .identifyPeriodicGaugeShifts,
    .supplyPeriodicGaugeConstraintContract,
    .statePeriodicGaussLawConstraint,
    .inferPeriodicCartanVariables,
    .identifyWeylGaugeTransformations,
    .imposeWeylInvariance,
    .specializeSURank,
    .supplyPeriodicCalculationContract,
    .computeBosonicZeroModeGroundState,
    .countFermionicCartanPairs,
    .generateInvariantPairTower,
    .selectTrueInvariantCandidateTower,
    .determineCommonParity,
    .constructPseudoInvariantMultiplet,
    .retainWeylSignAmbiguity,
    .supplyPeriodicEvaluationContract,
    .supplyChiralCalculationContract,
    .supplyChiralVacuumCountEvaluationContract,
    .supplyChiralBranchSelectionContract,
    .supplyChiralFourierEvaluationContract,
    .supplyChiralLargeVolumeIdentificationContract,
    .countChiralVacua,
    .calculateChiralAnomaly,
    .identifyClassicalChiralSymmetry,
    .inferResidualTwofoldSymmetry,
    .hypothesizeGluinoCondensate,
    .identifyZeroModeChiralCharges,
    .computeZeroModeChiralChargeSequence,
    .selectTrueInvariantBranch,
    .formFourierVacuumCandidates,
    .stateLargeVolumeIdentification
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .infiniteVolumeSupersymmetryUnbroken,
      expectedSteps := ordinaryNonbreakingDependencySteps },
    { claim := .twistedRouteInfiniteVolumeUnbroken,
      expectedSteps := twistedNonbreakingDependencySteps },
    { claim := .finiteBoundaryIndexDependence,
      expectedSteps := finiteBoundaryScopeDependencySteps },
    { claim := .ordinaryFluxSectorIndices,
      expectedSteps := ordinaryFluxDependencySteps },
    { claim := .twistedFluxSectorIndices,
      expectedSteps := twistedFluxDependencySteps },
    { claim := .chiralVacuumInterpretation,
      expectedSteps := chiralInterpretationDependencySteps }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .infiniteVolumeSupersymmetryUnbroken,
      expectedStatuses :=
        [.paperDerivation, .logicalRule, .physicalPrinciple,
          .deformationArgument, .deferredCalculation,
          .controlledApproximation, .importedResult, .openObligation] },
    { claim := .twistedRouteInfiniteVolumeUnbroken,
      expectedStatuses :=
        [.paperDerivation, .logicalRule, .physicalPrinciple,
          .deformationArgument, .deferredCalculation,
          .authorExpectation] },
    { claim := .finiteBoundaryIndexDependence,
      expectedStatuses :=
        [.paperDerivation, .physicalPrinciple, .importedResult] },
    { claim := .ordinaryFluxSectorIndices,
      expectedStatuses :=
        [.deferredCalculation, .deformationArgument, .physicalPrinciple,
          .paperDerivation, .controlledApproximation, .importedResult,
          .openObligation] },
    { claim := .twistedFluxSectorIndices,
      expectedStatuses :=
        [.deferredCalculation, .paperDerivation, .physicalPrinciple] },
    { claim := .chiralVacuumInterpretation,
      expectedStatuses :=
        [.interpretiveInference, .logicalRule, .paperDerivation,
          .physicalPrinciple, .deformationArgument, .deferredCalculation,
          .controlledApproximation, .importedResult, .openObligation,
          .conjecture, .authorExpectation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .finiteVolumeIndexLogic, expectedRoutes := [] },
    { route := .ordinaryPeriodicComputation,
      expectedRoutes := [.finiteVolumeIndexLogic] },
    { route := .twistedBoundaryComputation,
      expectedRoutes := [.finiteVolumeIndexLogic] },
    { route := .finiteBoundaryConditionScope, expectedRoutes := [] },
    { route := .electricFluxSectorRefinement,
      expectedRoutes :=
        [.finiteVolumeIndexLogic, .ordinaryPeriodicComputation,
          .twistedBoundaryComputation] },
    { route := .chiralVacuumInterpretation,
      expectedRoutes := [.ordinaryPeriodicComputation] }
  ]

/--
Each row blocks a tempting but invalid strengthening of Witten's argument:
zero index is not a breaking diagnosis, spectral data do not manufacture
regularization, supersymmetry alone does not control large-field
deformations, gauge translations require quotienting, the actual `U,V`
operator algebra cannot be weakened, the periodic Weyl branches retain their
parity-dependent signs, fixed-theta magnetic sectors require unit winding,
and finite-volume or one-sector statements cannot be silently universalized.
-/
inductive BoundaryId where
  | fourRepeatedChargesNotRestSuperalgebra
  | unrescaledChargeSumNotRestHamiltonian
  | momentumCovarianceNotHamiltonianSymmetry
  | vacuumOrbitNotPointwiseInvariance
  | zeroMeanMomentumNotActualRestSector
  | nonnegativeEnergyNotRelativisticRestReduction
  | spinCoverNotFourQuarterTurnIdentity
  | algebraicGradingSignNotPhysicalRotation
  | zeroModePreservationNotFullHeatTracePreservation
  | pairwiseCancellationNotUnregulatedTrace
  | oneConvergentRegulatorNotAllPositiveRegulators
  | betaIndependentIndexNotNormalizedThermalParity
  | zeroIndexNotBreakingDiagnosis
  | zeroIndexNotAbsenceOfPairedZeroModes
  | zeroEnergyCountNotRegularization
  | positiveEnergyPairingNotRegularization
  | pointwiseGradedDeformationNotKernelIndexProtection
  | pointwisePotentialContinuityNotUniformFieldContainment
  | formalDifferentialZeroModeNotSquareIntegrability
  | gaugeTranslationNotGaugeOrbitIdentification
  | physicalGaugePeriodNotZero
  | nonzeroPairNotUntruncatedTower
  | nonzeroComponentsNotNonzeroMixedProducts
  | twoSpinModesNotNonzeroCubicWord
  | nonzeroPseudoComponentNotNonzeroSelfSquare
  | oddPseudoBranchNotPositive
  | evenPseudoBranchNotNegative
  | sourceTwistPowerNotTopologicallyTrivial
  | correctSectorCountNotUnitWinding
  | oneUnitSectorNotTotalTwistedIndex
  | infiniteAgreementNotFiniteIndexAgreement
  | finiteBreakingNotInfiniteBreaking
  | oneParallelSectorNotUniversal
  | oneColorOrbitNotBroken
deriving DecidableEq, Repr

def countermodelMatrix
    {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (system : IndexSystem Volume Regime Energy) :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .fourRepeatedChargesNotRestSuperalgebra =>
      PaperFidelity.Separates
        (duplicatedChargeFamily.averagedEnergyData.SymmetricChargesAt ∧
          duplicatedChargeFamily.CommonHamiltonianAt cliffordOperators ∧
          duplicatedChargeFamily.OddChargeFamilyAt cliffordOperators ∧
          duplicatedChargeFamily.SelectedChargeAt cliffordOperators ∧
          ∀ index, (duplicatedChargeFamily.chargeView cliffordOperators index).NonvacuousPositivePairAt
            1 (FiniteDiagonal.ket 1))
        duplicatedChargeFamily.OffDiagonalAnticommutationAt
  | .unrescaledChargeSumNotRestHamiltonian =>
      PaperFidelity.Separates
        (cliffordFamily.RestSuperalgebraAt cliffordOperators ∧
          NormalizedAt (FiniteDiagonal.ket (1 : Fin 5)) ∧
          cliffordOperators.hamiltonian (FiniteDiagonal.ket 1) = FiniteDiagonal.ket 1 ∧
          cliffordFamily.averagedEnergyData.hamiltonian (FiniteDiagonal.ket 1) = FiniteDiagonal.ket 1 ∧
          cliffordFamily.sumSquareConvention.hamiltonian (FiniteDiagonal.ket 1) = FiniteDiagonal.ket 1 ∧
          unrescaledChargeSum.hamiltonian (FiniteDiagonal.ket 1) = (4 : Complex) • FiniteDiagonal.ket 1)
        (unrescaledChargeSum.hamiltonian = cliffordOperators.hamiltonian)
  | .momentumCovarianceNotHamiltonianSymmetry =>
      PaperFidelity.Separates
        (cliffordFullKinematics.RepresentsJointSpectrumAt ∧
          cliffordFullKinematics.RelativisticSpectralBoundAt ∧
          kinematicOnlySector.RepresentsRestSectorAt ∧
          kinematicOnlySector.FourChargeSourceSpectrumAt cliffordFamily ∧
          kinematicOnlyRotation.SpinCoverAt ∧
          cliffordFullKinematics.SpatialQuarterTurnCovarianceAt kinematicOnlyRotation ∧
          cliffordFullKinematics.NormalizedZeroEnergyStateAt (FiniteDiagonal.ket (.inl 0)))
        (cliffordFullKinematics.HamiltonianRotationInvariantAt kinematicOnlyRotation)
  | .vacuumOrbitNotPointwiseInvariance =>
      PaperFidelity.Separates
        (degenerateVacuumKinematics.RepresentsJointSpectrumAt ∧
          degenerateVacuumKinematics.RelativisticSpectralBoundAt ∧
          degenerateVacuumKinematics.HamiltonianRotationInvariantAt degenerateVacuumRotation ∧
          degenerateVacuumKinematics.NormalizedZeroEnergyStateAt (FiniteDiagonal.ket 0) ∧
          degenerateVacuumKinematics.NormalizedZeroEnergyStateAt
            (degenerateVacuumRotation.quarterTurn (FiniteDiagonal.ket 0)))
        (degenerateVacuumRotation.quarterTurn (FiniteDiagonal.ket 0) = FiniteDiagonal.ket 0)
  | .zeroMeanMomentumNotActualRestSector =>
      PaperFidelity.Separates
        (oppositeMovingStates.RepresentsJointSpectrumAt ∧
          oppositeMovingStates.RelativisticSpectralBoundAt ∧ NormalizedAt balancedMovingState ∧
          ∀ axis, (inner Complex balancedMovingState
            (oppositeMovingStates.momentum axis balancedMovingState)).re = 0)
        (balancedMovingState ∈ oppositeMovingStates.zeroMomentumSector)
  | .nonnegativeEnergyNotRelativisticRestReduction =>
      PaperFidelity.Separates
        (nonrelativisticZeroEnergyMovingStates.RepresentsJointSpectrumAt ∧
          (∀ state : nonrelativisticZeroEnergyMovingStates.domain,
            nonrelativisticZeroEnergyMovingStates.physicalEnergy state = 0) ∧
          nonrelativisticZeroEnergyMovingStates.NormalizedZeroEnergyStateAt
            (FiniteDiagonal.ket (0 : Fin 2)))
        (FiniteDiagonal.ket (0 : Fin 2) ∈ nonrelativisticZeroEnergyMovingStates.zeroMomentumSector)
  | .spinCoverNotFourQuarterTurnIdentity =>
      PaperFidelity.Separates
        (spinorialRotation.SpinCoverAt ∧ NormalizedAt (FiniteDiagonal.ket (0 : Fin 1)) ∧
          spinorialRotation.FermionicAt (FiniteDiagonal.ket 0))
        (spinorialRotation.BosonicAt (FiniteDiagonal.ket 0))
  | .algebraicGradingSignNotPhysicalRotation =>
      PaperFidelity.Separates
        (ProperRestSector.restOperators.AlgebraAt ∧ ProperRestSector.reversedRestOperators.AlgebraAt ∧
          NormalizedAt (FiniteDiagonal.ket ProperRestSector.restVacuum) ∧
          ProperRestSector.fullRotation.BosonicAt
            (ProperRestSector.sector.embed (FiniteDiagonal.ket ProperRestSector.restVacuum)) ∧
          ProperRestSector.reversedRestOperators.OddAt (FiniteDiagonal.ket ProperRestSector.restVacuum))
        (ProperRestSector.fullRotation.rotationGrading
          (ProperRestSector.sector.embed (FiniteDiagonal.ket ProperRestSector.restVacuum)) =
          ProperRestSector.sector.embed
            (ProperRestSector.reversedRestOperators.grading (FiniteDiagonal.ket ProperRestSector.restVacuum)))
  | .zeroModePreservationNotFullHeatTracePreservation =>
      PaperFidelity.Separates
        (ProperRestSector.fullKinematics.RepresentsJointSpectrumAt ∧
          ProperRestSector.fullKinematics.RelativisticSpectralBoundAt ∧
          ProperRestSector.sector.RepresentsRestSectorAt ∧
          (∀ state : ProperRestSector.fullKinematics.domain,
            ProperRestSector.fullKinematics.hamiltonian state = 0 ->
              state ∈ ProperRestSector.fullKinematics.zeroMomentumSector) ∧
          ∃ state : ProperRestSector.restRealization.domain,
            ProperRestSector.sector.PhysicalFullZeroModeAt state)
        (ProperRestSector.fullHeatTrace (Real.log 2) = ProperRestSector.restSpectrum.heatTrace (Real.log 2))
  | .pairwiseCancellationNotUnregulatedTrace =>
      PaperFidelity.Separates
        (SpectralTraceCountermodels.logarithmicTower.PositivePairsAt ∧
          SpectralTraceCountermodels.logarithmicTower.FiniteEnergySublevelsAt ∧
          ∀ level : Nat,
            SpectralTraceCountermodels.logarithmicTower.parity (.inr (.inl level)) +
              SpectralTraceCountermodels.logarithmicTower.parity (.inr (.inr level)) = 0)
        (Summable SpectralTraceCountermodels.logarithmicTower.parity)
  | .oneConvergentRegulatorNotAllPositiveRegulators =>
      PaperFidelity.Separates
        (SpectralTraceCountermodels.logarithmicTower.HeatTraceDefinedAt 2 ∧
          SpectralTraceCountermodels.logarithmicTower.supertrace 2 = 1)
        (SpectralTraceCountermodels.logarithmicTower.AllPositiveBetaTracesDefinedAt)
  | .betaIndependentIndexNotNormalizedThermalParity =>
      PaperFidelity.Separates
        (SpectralTraceCountermodels.ActualBasis.realization.RepresentsSpectrumAt ∧
          SpectralTraceCountermodels.oneVacuumAndOnePair.BetaIndependentRegularizationAt ∧
          0 < Real.log 2)
        (SpectralTraceCountermodels.oneVacuumAndOnePair.normalizedThermalParity (Real.log 2) =
          SpectralTraceCountermodels.oneVacuumAndOnePair.normalizedThermalParity (2 * Real.log 2))
  | .zeroIndexNotBreakingDiagnosis =>
      PaperFidelity.Separates
        ZeroIndexIsLogicallyInconclusive
        (∀ bosons fermions,
          indexFromZeroEnergyCounts bosons fermions = 0 →
            ¬countsContainZeroEnergyState bosons fermions)
  | .zeroIndexNotAbsenceOfPairedZeroModes =>
      PaperFidelity.Separates
        (indexFromZeroEnergyCounts 1 1 = 0)
        (¬countsContainZeroEnergyState 1 1)
  | .zeroEnergyCountNotRegularization =>
      PaperFidelity.Separates
        (RegularizationCountermodels.zeroEnergyDifferenceWithoutBetaIndependence
          .zeroEnergyDifference)
        (RegularizationCountermodels.zeroEnergyDifferenceWithoutBetaIndependence
          .betaIndependentRegularization)
  | .positiveEnergyPairingNotRegularization =>
      PaperFidelity.Separates
        (RegularizationCountermodels.zeroEnergyDifferenceWithoutBetaIndependence
          .positiveEnergyPairing)
        (RegularizationCountermodels.zeroEnergyDifferenceWithoutBetaIndependence
          .betaIndependentRegularization)
  | .pointwiseGradedDeformationNotKernelIndexProtection =>
      PaperFidelity.Separates
        (DeformationCountermodels.PointwiseContinuousGradedFamilyAt 1 ∧
          (DeformationCountermodels.quantumMechanics 1 0).NormalizableZeroModeAt (-1)
            ((DeformationCountermodels.quantumMechanics 1 0).profile (-1)) ∧
          ¬DeformationCountermodels.UniformLowEnergyContainmentNearZeroAt 1 0 1)
        (∀ coupling : Real, 0 < coupling ->
          (DeformationCountermodels.quantumMechanics 1 coupling).gradedKernelIndex =
            (DeformationCountermodels.quantumMechanics 1 0).gradedKernelIndex)
  | .pointwisePotentialContinuityNotUniformFieldContainment =>
      PaperFidelity.Separates
        (∀ position : Real,
          Continuous (fun coupling => DeformationCountermodels.classicalPotential 1 coupling position))
        (DeformationCountermodels.UniformLowEnergyContainmentNearZeroAt 1 0 1)
  | .formalDifferentialZeroModeNotSquareIntegrability =>
      PaperFidelity.Separates
        ((DeformationCountermodels.quantumMechanics 1 1).ZeroEquationAt (-1)
          ((DeformationCountermodels.quantumMechanics 1 1).profile (-1)) ∧
          (DeformationCountermodels.quantumMechanics 1 1).profile (-1) 0 = 1)
        (MeasureTheory.MemLp ((DeformationCountermodels.quantumMechanics 1 1).profile (-1))
          2 MeasureTheory.volume)
  | .gaugeTranslationNotGaugeOrbitIdentification =>
      PaperFidelity.Separates
        (PeriodicCartanGaugeReadout.HasSourceGaugeTranslation
          PeriodicCartanGaugeReadout.unquotientedCoordinateWitness)
        (PeriodicCartanGaugeReadout.IdentifiesPhysicalGaugeOrbit
          PeriodicCartanGaugeReadout.unquotientedCoordinateWitness)
  | .physicalGaugePeriodNotZero =>
      PaperFidelity.Separates
        (0 < PeriodicCartanGaugeReadout.periodicCoordinateWitness.gaugePeriod)
        (PeriodicCartanGaugeReadout.periodicCoordinateWitness.gaugePeriod = 0)
  -- These boundaries use actual operators in the independent two-mode CAR
  -- representation. They do not establish general-rank classification.
  | .nonzeroPairNotUntruncatedTower =>
      PaperFidelity.Separates
        (RankOneCartan.pairOperator ≠ 0)
        (RankOneCartan.pairOperator ^ 2 ≠ 0)
  | .nonzeroComponentsNotNonzeroMixedProducts =>
      PaperFidelity.Separates
        (RankOneCartan.pairOperator ≠ 0 ∧ ∀ spin, RankOneCartan.creator spin ≠ 0)
        (∃ spin, RankOneCartan.pairOperator * RankOneCartan.creator spin ≠ 0 ∨
          RankOneCartan.creator spin * RankOneCartan.pairOperator ≠ 0)
  | .twoSpinModesNotNonzeroCubicWord =>
      PaperFidelity.Separates
        (∀ spin, RankOneCartan.creator spin ≠ 0)
        (∃ spins : Fin 3 → Fin 2,
          RankOneCartan.creator (spins 0) * RankOneCartan.creator (spins 1) *
            RankOneCartan.creator (spins 2) ≠ 0)
  | .nonzeroPseudoComponentNotNonzeroSelfSquare =>
      PaperFidelity.Separates
        (RankOneCartan.creator 0 ≠ 0 ∧
          RankOneCartan.creator 0 * RankOneCartan.creator 1 =
            (1 / 2 : Complex) • RankOneCartan.pairOperator ∧ RankOneCartan.pairOperator ≠ 0)
        (RankOneCartan.creator 0 * RankOneCartan.creator 0 ≠ 0)
  -- These two cases check the literal p. 296 print, not its physical spin identification.
  | .oddPseudoBranchNotPositive =>
      PaperFidelity.Separates
        (pseudoInvariantBranchIndex 3 = -3)
        (pseudoInvariantBranchIndex 3 = 3)
  | .evenPseudoBranchNotNegative =>
      PaperFidelity.Separates
        (pseudoInvariantBranchIndex 2 = 2)
        (pseudoInvariantBranchIndex 2 = -2)
  | .sourceTwistPowerNotTopologicallyTrivial =>
      PaperFidelity.Separates
        (TwistedGaugeOrbitReadout.twoColorOrbitWitness.nthPowerWinding = 1)
        (TwistedGaugeOrbitReadout.twoColorOrbitWitness.nthPowerWinding = 0)
  | .correctSectorCountNotUnitWinding =>
      PaperFidelity.Separates
        (TwistedGaugeOrbitReadout.triviallyWoundTwoColorOrbit.perturbativeSectorCount = 2)
        (TwistedGaugeOrbitReadout.RealizesSourceMagneticOrbit
          TwistedGaugeOrbitReadout.triviallyWoundTwoColorOrbit 2)
  | .oneUnitSectorNotTotalTwistedIndex =>
      PaperFidelity.Separates
        (TwistedGaugeOrbitReadout.twoColorOrbitWitness.parallelSectorIndex
          (0 : Fin 2) = 1)
        (TwistedGaugeOrbitReadout.totalParallelSectorIndex
          TwistedGaugeOrbitReadout.twoColorOrbitWitness = 1)
  | .infiniteAgreementNotFiniteIndexAgreement =>
      PaperFidelity.Separates
        (IndexSystem.BoundaryConditionCountermodels.infiniteGroundEnergy
            .ordinaryPeriodic =
          IndexSystem.BoundaryConditionCountermodels.infiniteGroundEnergy
            .globalSymmetryTwisted)
        (IndexSystem.BoundaryConditionCountermodels.finiteIndex
            .ordinaryPeriodic =
          IndexSystem.BoundaryConditionCountermodels.finiteIndex
            .globalSymmetryTwisted)
  | .finiteBreakingNotInfiniteBreaking =>
      PaperFidelity.Separates
        (IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.ThermodynamicTransferSetupAt
          true)
        (IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored.DirectInfinitePropertyAt
          true)
  | .oneParallelSectorNotUniversal =>
      PaperFidelity.Separates
        (∃ value : Fin 2,
          IndexSystem.Countermodels.twoTwistedFluxSectorIndices
              (.parallelToMagnetic value) = 1)
        (∀ value : Fin 2,
          IndexSystem.Countermodels.twoTwistedFluxSectorIndices
              (.parallelToMagnetic value) = 1)
  | .oneColorOrbitNotBroken =>
      let invariant :=
        system.chiralSymmetryContext.StateInvariant
          .generator { colors := 1, phase := 0 }
      PaperFidelity.Separates invariant (¬invariant)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass (colors : Nat) :
    PaperFidelity.staticChecks (routedArgument colors)
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger =
        true := by
  have invariant :
      PaperFidelity.staticChecks (routedArgument colors)
          claimDependencyLedger claimEpistemicLedger routeDependencyLedger =
        PaperFidelity.staticChecks (routedArgument 0)
          claimDependencyLedger claimEpistemicLedger routeDependencyLedger := by
    rfl
  rw [invariant]
  decide +kernel

theorem countermodel_matrix_is_realized
    {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (system : IndexSystem Volume Regime Energy) :
    PaperFidelity.CountermodelMatrixRealized
      (countermodelMatrix system) := by
  intro boundaryId
  cases boundaryId with
  | fourRepeatedChargesNotRestSuperalgebra =>
      obtain ⟨symmetric, squares, odd, selected, pairs, notAnticommuting⟩ :=
        duplicating_one_valid_charge_does_not_realize_four_supercharges
      exact ⟨⟨symmetric, squares, odd, selected, pairs⟩, notAnticommuting⟩
  | unrescaledChargeSumNotRestHamiltonian =>
      obtain ⟨normalized, energy, averaged, rescaled, unrescaled, different⟩ :=
        omitting_the_four_charge_normalization_multiplies_actual_energy_by_four
      exact ⟨⟨the_clifford_model_realizes_the_full_four_charge_rest_algebra,
        normalized, energy, averaged, rescaled, unrescaled⟩, different⟩
  | momentumCovarianceNotHamiltonianSymmetry =>
      obtain ⟨joint, bound, represented, fourCharges, cover, covariance, vacuum, notInvariant⟩ :=
        spin_cover_physical_grading_and_momentum_covariance_do_not_supply_energy_symmetry
      exact ⟨⟨joint, bound, represented, fourCharges, cover, covariance, vacuum⟩, notInvariant⟩
  | vacuumOrbitNotPointwiseInvariance =>
      obtain ⟨joint, bound, invariant, vacuum, rotatedVacuum, notFixed⟩ :=
        a_rotation_can_preserve_the_vacuum_sector_without_fixing_each_vacuum
      exact ⟨⟨joint, bound, invariant, vacuum, rotatedVacuum⟩, notFixed⟩
  | zeroMeanMomentumNotActualRestSector =>
      obtain ⟨joint, bound, normalized, meanZero, notRest⟩ :=
        zero_expected_momentum_is_not_the_actual_zero_momentum_sector
      exact ⟨⟨joint, bound, normalized, meanZero⟩, notRest⟩
  | nonnegativeEnergyNotRelativisticRestReduction =>
      obtain ⟨joint, energyZero, vacuum, notRest, _⟩ :=
        nonnegative_energy_alone_does_not_allow_zero_momentum_restriction
      exact ⟨⟨joint, energyZero, vacuum⟩, notRest⟩
  | spinCoverNotFourQuarterTurnIdentity =>
      obtain ⟨cover, normalized, fermionic, notBosonic⟩ :=
        a_physical_quarter_turn_need_not_have_fourth_power_identity
      exact ⟨⟨cover, normalized, fermionic⟩, notBosonic⟩
  | algebraicGradingSignNotPhysicalRotation =>
      obtain ⟨original, reversed, normalized, bosonic, odd, notIdentified⟩ :=
        ProperRestSector.the_abstract_grading_sign_is_not_the_physical_rotation_convention
      exact ⟨⟨original, reversed, normalized, bosonic, odd⟩, notIdentified⟩
  | zeroModePreservationNotFullHeatTracePreservation =>
      obtain ⟨joint, bound, represented, _, _, _, ⟨state, _, physical⟩, _⟩ :=
        ProperRestSector.the_constructed_rest_sector_is_proper_and_has_an_actual_physical_vacuum
      obtain ⟨zeroModes, fullTrace, restTrace⟩ :=
        ProperRestSector.preserving_all_zero_modes_does_not_preserve_the_full_heat_trace
      refine ⟨⟨joint, bound, represented, zeroModes, state, physical⟩, ?_⟩
      intro equal
      rw [fullTrace, restTrace] at equal
      norm_num at equal
  | pairwiseCancellationNotUnregulatedTrace =>
      have cancellation :=
        SpectralTraceCountermodels.logarithmicTower.infinitely_many_parity_pairs_do_not_define_an_unregulated_trace
      exact ⟨⟨SpectralTraceCountermodels.logarithmic_tower_has_strictly_positive_paired_energies,
        SpectralTraceCountermodels.logarithmic_tower_has_finitely_many_levels_below_every_energy,
        cancellation.1⟩, cancellation.2⟩
  | oneConvergentRegulatorNotAllPositiveRegulators =>
      refine ⟨SpectralTraceCountermodels.the_logarithmic_tower_has_a_valid_index_on_its_trace_domain
        2 (by norm_num), ?_⟩
      intro allPositive
      exact SpectralTraceCountermodels.finite_energy_sublevels_and_positive_pairing_do_not_supply_every_heat_trace.2.2.2
        (allPositive 1 (by norm_num))
  | betaIndependentIndexNotNormalizedThermalParity =>
      refine ⟨⟨SpectralTraceCountermodels.ActualBasis.the_complete_spectral_basis_and_common_domain_are_actually_realized,
        SpectralTraceCountermodels.oneVacuumAndOnePair.all_positive_beta_convergence_supplies_beta_independent_regularization
        SpectralTraceCountermodels.finite_three_state_heat_trace_exists_at_positive_beta,
        Real.log_pos (by norm_num)⟩, ?_⟩
      intro equal
      have values :=
        SpectralTraceCountermodels.a_normalized_thermal_parity_expectation_is_not_the_regulated_index
      rw [values.2.2.1, values.2.2.2] at equal
      norm_num at equal
  | zeroIndexNotBreakingDiagnosis =>
      refine ⟨zero_index_is_logically_inconclusive, ?_⟩
      intro diagnosesBreaking
      have noState :=
        diagnosesBreaking 1 1 (by
          simp [indexFromZeroEnergyCounts])
      simp [countsContainZeroEnergyState] at noState
  | zeroIndexNotAbsenceOfPairedZeroModes =>
      constructor
      · decide
      · simp [countsContainZeroEnergyState]
  | zeroEnergyCountNotRegularization =>
      exact
        RegularizationCountermodels.zero_energy_difference_does_not_supply_beta_independent_regularization
  | positiveEnergyPairingNotRegularization =>
      exact
        RegularizationCountermodels.positive_energy_pairing_without_principle_does_not_supply_beta_independence
  | pointwiseGradedDeformationNotKernelIndexProtection =>
      obtain ⟨family, normalizable, escapes, indexChanges⟩ :=
        DeformationCountermodels.pointwise_factorized_deformation_does_not_protect_the_normalizable_kernel_index
          1 (by norm_num)
      exact ⟨⟨family, normalizable, escapes 1 (by norm_num)⟩,
        fun invariant => indexChanges 1 (by norm_num) (invariant 1 (by norm_num))⟩
  | pointwisePotentialContinuityNotUniformFieldContainment =>
      exact ⟨DeformationCountermodels.the_printed_potential_is_pointwise_continuous_in_the_coupling 1,
        DeformationCountermodels.low_energy_field_support_is_not_uniformly_bounded_near_zero_coupling
          1 0 1 (by norm_num) (by norm_num) (by norm_num)⟩
  | formalDifferentialZeroModeNotSquareIntegrability =>
      have obstruction :=
        DeformationCountermodels.nonzero_coupling_makes_the_negative_profile_fail_on_the_actual_positive_tail
          1 1 (by norm_num) (by norm_num)
      exact ⟨⟨obstruction.2.1, obstruction.2.2.1⟩, obstruction.2.2.2.1⟩
  | gaugeTranslationNotGaugeOrbitIdentification =>
      exact
        PeriodicCartanGaugeReadout.periodic_gauge_translation_does_not_identify_an_unquotiented_wavefunction
  | physicalGaugePeriodNotZero =>
      have positive :=
        PeriodicCartanGaugeReadout.source_gauge_period_is_strictly_positive
          PeriodicCartanGaugeReadout.periodicCoordinateWitness
          PeriodicCartanGaugeReadout.periodic_coordinate_witness_realizes_source_identification.1
      exact ⟨positive, ne_of_gt positive⟩
  | nonzeroPairNotUntruncatedTower =>
      exact ⟨RankOneCartan.the_pair_is_nonzero_but_its_second_power_vanishes.1,
        fun nonzero => nonzero RankOneCartan.the_pair_is_nonzero_but_its_second_power_vanishes.2⟩
  | nonzeroComponentsNotNonzeroMixedProducts =>
      refine ⟨⟨RankOneCartan.the_pair_is_nonzero_but_its_second_power_vanishes.1,
        RankOneCartan.nonzero_components_have_zero_mixed_products.1⟩, ?_⟩
      rintro ⟨spin, left | right⟩
      · exact left (RankOneCartan.nonzero_components_have_zero_mixed_products.2 spin).1
      · exact right (RankOneCartan.nonzero_components_have_zero_mixed_products.2 spin).2
  | twoSpinModesNotNonzeroCubicWord =>
      refine ⟨RankOneCartan.every_three_creator_word_vanishes_in_the_two_mode_sector.1, ?_⟩
      rintro ⟨spins, nonzero⟩
      exact nonzero (RankOneCartan.every_three_creator_word_vanishes_in_the_two_mode_sector.2 spins)
  | nonzeroPseudoComponentNotNonzeroSelfSquare =>
      exact ⟨⟨RankOneCartan.nonzero_components_have_zero_mixed_products.1 0,
          RankOneCartan.v_products_depend_on_both_spin_components.1,
          RankOneCartan.the_pair_is_nonzero_but_its_second_power_vanishes.1⟩,
        fun nonzero => nonzero (RankOneCartan.v_products_depend_on_both_spin_components.2.2 0)⟩
  | oddPseudoBranchNotPositive =>
      change pseudoInvariantBranchIndex 3 = -3 ∧
        ¬pseudoInvariantBranchIndex 3 = 3
      norm_num [pseudoInvariantBranchIndex]
  | evenPseudoBranchNotNegative =>
      change pseudoInvariantBranchIndex 2 = 2 ∧
        ¬pseudoInvariantBranchIndex 2 = -2
      norm_num [pseudoInvariantBranchIndex]
  | sourceTwistPowerNotTopologicallyTrivial =>
      change TwistedGaugeOrbitReadout.twoColorOrbitWitness.nthPowerWinding = 1 ∧
        ¬TwistedGaugeOrbitReadout.twoColorOrbitWitness.nthPowerWinding = 0
      norm_num [TwistedGaugeOrbitReadout.twoColorOrbitWitness]
  | correctSectorCountNotUnitWinding =>
      exact
        TwistedGaugeOrbitReadout.correct_sector_count_without_unit_winding_is_not_the_source_orbit
  | oneUnitSectorNotTotalTwistedIndex =>
      exact
        TwistedGaugeOrbitReadout.one_unit_parallel_sector_is_not_the_total_two_color_index
  | infiniteAgreementNotFiniteIndexAgreement =>
      exact
        IndexSystem.BoundaryConditionCountermodels.infinite_volume_energy_agreement_does_not_force_finite_index_agreement
  | finiteBreakingNotInfiniteBreaking =>
      obtain ⟨finiteSetup, _restored, notBroken, _noBridge⟩ :=
        IndexSystem.ThermodynamicCountermodels.finite_volume_breaking_can_be_restored_at_infinite_volume
      exact ⟨finiteSetup, notBroken⟩
  | oneParallelSectorNotUniversal =>
      exact
        IndexSystem.Countermodels.one_parallel_sector_unit_index_does_not_supply_every_parallel_sector_unit_index
  | oneColorOrbitNotBroken =>
      have invariant :=
        IndexSystem.Countermodels.one_color_phase_orbit_is_invariant system
      exact ⟨invariant, fun notInvariant => notInvariant invariant⟩

/--
Given the thirty-two raw paper-local inputs, the Witten source map,
independent ledgers, complete semantic coverage, and typed boundary matrix
form one checked fidelity certificate. The route graph is reconstructed from
those inputs here; no completed route certificate is assumed.
-/
theorem fidelity_certificate
    {Volume : Type u} {Regime : Type v} {Energy : Type w}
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
    PaperFidelity.Certificate (routedArgument colors) context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      (countermodelMatrix context.system) := by
  refine ⟨static_fidelity_checks_pass colors, ?_,
    countermodel_matrix_is_realized context.system⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive colors theoryScope
      periodicSetup periodicCancellation periodicConnected periodicInvariant
        zeroStateSetsEnergy periodicLargeVolume periodicReduction
          periodicGaugeData periodicCalculationData periodicEvaluation
            twistedSetup twistedSectorData twistedEvaluation
              twistedConnected twistedLargeVolume boundaryIndependence
                globalCommutes globalBroken twistEnergy globalTwistedRealized
                  noZeroStates periodicNonzero fluxData ordinaryFluxEvaluation
                    twistedFluxEvaluation chiralData condensate
                      vacuumCountEvaluation branchSelection fourierEvaluation
                        largeVolumeEvaluation route.id

end Fidelity

end PhysicsLogic.Papers.WittenIndex1982
