import PhysicsLogic.Papers.LandauSuperfluidity1941.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Landau's 1941 Superfluid Theory

The reviewed ledgers retain the assumed potential-vortex ordering, the
actual phonon-roton dispersion formulas, low-temperature thermodynamics,
the roton minimum derived from the quadratic spectrum, selected-wall
critical-velocity reasoning, rotating-vessel statistics,
two-velocity hydrodynamics, and unresolved physical scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauSuperfluidity1941

open PhysicsLogic.Logic
open Filter
open scoped Topology

namespace Fidelity

def quantumLiquidSpectrumDependencySteps : List StepId :=
  [.deriveQuantumLiquidSpectrum, .stateQuantumLiquidSetup,
    .statePotentialVortexOrdering, .calculateQuantumLiquidSpectrum]

def phononRotonDispersionFormulaDependencySteps : List StepId :=
  [.retainSpectrumDispersionFormulas, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum]

def excitationThermodynamicsDependencySteps : List StepId :=
  [.deriveExcitationThermodynamics, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum, .calculateExcitationThermodynamics]

def attainedRotonCriticalVelocityMinimumDependencySteps : List StepId :=
  [.deriveRotonMinimum, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum, .calculateSubthresholdFlow]

def selectedWallSubthresholdFlowDependencySteps : List StepId :=
  [.deriveSubthresholdFlow, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum, .calculateSubthresholdFlow,
    .deriveRotonMinimum]

def rotatingVesselTwoMotionDependencySteps : List StepId :=
  [.deriveTwoMotionStatistics, .deriveExcitationThermodynamics,
    .deriveQuantumLiquidSpectrum, .stateQuantumLiquidSetup,
    .statePotentialVortexOrdering, .calculateQuantumLiquidSpectrum,
    .calculateExcitationThermodynamics, .calculateTwoMotionStatistics]

def twoVelocityHydrodynamicsDependencySteps : List StepId :=
  [.deriveHydrodynamics, .deriveTwoMotionStatistics,
    .deriveExcitationThermodynamics, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum, .calculateExcitationThermodynamics,
    .calculateTwoMotionStatistics, .calculateHydrodynamics]

def qualifiedSuperfluidScopeDependencySteps : List StepId :=
  [.retainQualifiedScope]

def completeScopedSuperfluidPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveQuantumLiquidSpectrum,
    .stateQuantumLiquidSetup, .statePotentialVortexOrdering,
    .calculateQuantumLiquidSpectrum, .deriveExcitationThermodynamics,
    .calculateExcitationThermodynamics, .deriveSubthresholdFlow,
    .calculateSubthresholdFlow, .deriveRotonMinimum,
    .deriveTwoMotionStatistics,
    .calculateTwoMotionStatistics, .deriveHydrodynamics,
    .calculateHydrodynamics, .retainQualifiedScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .spectrumResult,
     expectedSteps := quantumLiquidSpectrumDependencySteps },
   { claim := .spectrumFormula,
     expectedSteps := phononRotonDispersionFormulaDependencySteps },
   { claim := .thermodynamicResult,
     expectedSteps := excitationThermodynamicsDependencySteps },
   { claim := .rotonMinimum,
     expectedSteps := attainedRotonCriticalVelocityMinimumDependencySteps },
   { claim := .flowResult,
     expectedSteps := selectedWallSubthresholdFlowDependencySteps },
   { claim := .statisticsResult,
     expectedSteps := rotatingVesselTwoMotionDependencySteps },
   { claim := .hydrodynamicResult,
     expectedSteps := twoVelocityHydrodynamicsDependencySteps },
   { claim := .scope,
     expectedSteps := qualifiedSuperfluidScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedSuperfluidPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .spectrumResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .spectrumFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .thermodynamicResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .rotonMinimum,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .flowResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .statisticsResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .hydrodynamicResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .quantumLiquidSpectrum, expectedRoutes := [] },
   { route := .excitationThermodynamics,
     expectedRoutes := [.quantumLiquidSpectrum] },
   { route := .subthresholdFlow,
     expectedRoutes := [.quantumLiquidSpectrum] },
   { route := .twoMotionStatistics,
     expectedRoutes := [.excitationThermodynamics] },
   { route := .hydrodynamics,
     expectedRoutes := [.twoMotionStatistics] },
   { route := .qualifiedScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.quantumLiquidSpectrum,
       .excitationThermodynamics, .subthresholdFlow,
       .twoMotionStatistics, .hydrodynamics, .qualifiedScope] }]

inductive BoundaryId where
  | potentialVortexGapNotDerivedOrdering
  | conservedSeparatedMotionSectorsNotEnergyGap
  | operatorConservationNotPotentialStateExistence
  | hamiltonianCommutationNotZeroVorticity
  | zeroVorticityExpectationNotPotentialSector
  | stationaryVorticitySeparationNotAllSuperpositions
  | symmetrizedVelocityNotOneSidedQuotient
  | microscopicVelocityNotRatioOfMeans
  | namedElementarySpectrumNotPhononRotonFormulas
  | excitationThermodynamicsNotWallEquilibration
  | phononRotonSpectrumNotTwoVelocityHydrodynamics
  | selectedWallChannelStabilityNotAllDissipationAbsence
  | positiveQuadraticRotonMomentumNotAttainedMinimum
  | namedCriticalVelocityNotBranchThresholdFormulas
  | positiveSoundSpeedNotPhononEnergy
  | phononDispersionNotQuadraticRotonEnergy
  | rotonEnergyMinimumNotVelocityMinimum
  | quadraticRotonEnergyNotThresholdMinimizer
  | phononThresholdNotRotonThreshold
  | phononSubthresholdNotRotonSubthreshold
  | lowTemperatureGapNotDebyeHeatCapacity
  | completeThermodynamicsNotIndependentWallThreshold
  | debyeHeatCapacityNotThreeDimensionalRotonPopulation
  | literalQuarticHeatAndEnergyNotThermodynamicConsistency
  | weakGapNotOnePercentResponseAccuracy
  | measuredGapNotMeasuredEffectiveMass
  | twoMotionDensityNotParticleSpeciesPartition
  | integerResponseNotAbsenceOfEveryExactPartition
  | heatCurrentNotEntropyCurrent
  | rotatingResponseNotAxialCounterflow
  | wallFrameHeatlessNotEveryFrame
  | wallFrameHeatlessNotMassFrameHeatless
  | zeroMassCurrentNotZeroEntropyTransport
  | heatlessSuperflowNotHeatlessNormalMotion
  | wallCarriedNormalMotionNotWholeLiquidRotation
  | reducedInertiaNotStationarySuperflow
  | zeroTemperatureFractionNotLambdaEndpoint
  | firstSoundSpeedNotSecondSoundSpeed
  | finiteTemperatureSecondSoundNotZeroTemperatureLimit
  | lambdaPointSilenceNotFiniteTemperatureSilence
  | omittedNormalViscosityNotVanishingPhysicalViscosity
  | constantWaveProfileNotPropagationBalance
  | onePotentialNotIdenticalHeldVariableConventions
  | coupledWavesNotDecoupledSoundEstimates
  | vanishingSuperfluidDensityNotZeroSoundWithoutRegularity
  | idealSoundWaveNotPositiveViscositySolution
deriving DecidableEq, Repr

open HeliumTwoMotionFramework.Countermodels
open OriginalPhononRotonThermodynamicReadout
open OriginalTwoMotionCounterflowReadout
open OriginalTwoSoundHydrodynamicReadout
open MicroscopicMotion
open MicroscopicMotion.FiniteDiagonalModel
open MicroscopicMotion.OperatorCountermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .potentialVortexGapNotDerivedOrdering =>
      PaperFidelity.Separates
        (ConservedStationarySectorModelAt reversedSectorLevels /\
          reversedSectorLevels.NonzeroEnergyIntervalAt)
        reversedSectorLevels.PotentialLevelBelowVortexAt
  | .conservedSeparatedMotionSectorsNotEnergyGap =>
      PaperFidelity.Separates
        (ConservedStationarySectorModelAt coincidentSectorLevels /\
          (twoLevelDynamics 0 0).SeparatedVorticityStatesAt .pureMotionSectors (fun _ => 1))
        coincidentSectorLevels.NonzeroEnergyIntervalAt
  | .operatorConservationNotPotentialStateExistence =>
      PaperFidelity.Separates
        (emptyPotentialDynamics.CurlCommutatorClosureAt /\
          emptyPotentialDynamics.PreservesPotentialMotionAt /\
          emptyPotentialDynamics.StationaryAt 0 (ket 0))
        (∃ state, emptyPotentialDynamics.NormalizedPotentialStateAt state)
  | .hamiltonianCommutationNotZeroVorticity =>
      PaperFidelity.Separates
        ((twoLevelDynamics 0 1).StationaryAt 1 (ket 1) /\
          commutator ((twoLevelDynamics 0 1).vorticity ()) (twoLevelDynamics 0 1).hamiltonian = 0)
        (ket 1 ∈ (twoLevelDynamics 0 1).potentialSector)
  | .zeroVorticityExpectationNotPotentialSector =>
      PaperFidelity.Separates
        (balancedCurlDynamics.StationaryAt 1 balancedCurlState /\
          inner Complex balancedCurlState (balancedCurlDynamics.vorticity () balancedCurlState) = 0)
        (balancedCurlState ∈ balancedCurlDynamics.potentialSector)
  | .stationaryVorticitySeparationNotAllSuperpositions =>
      PaperFidelity.Separates
        (ConservedStationarySectorModelAt (twoLevelLevels 0 1) /\
          (twoLevelDynamics 0 1).SeparatedVorticityStatesAt .stationaryEigenstates (fun _ => 1))
        ((twoLevelDynamics 0 1).SeparatedVorticityStatesAt .normalizedStates (fun _ => 1))
  | .symmetrizedVelocityNotOneSidedQuotient =>
      PaperFidelity.Separates
        (positionInverseDensity * positionDensity = 1 /\ positionDensity * positionInverseDensity = 1)
        (positionVelocity = positionInverseDensity * positionCurrent)
  | .microscopicVelocityNotRatioOfMeans =>
      PaperFidelity.Separates
        (‖expectationState‖ = 1 /\
          (expectationInverseDensity * expectationDensity = 1 /\
            expectationDensity * expectationInverseDensity = 1) /\
          0 < observableExpectation expectationState expectationDensity)
        (observableExpectation expectationState expectationVelocity =
          observableExpectation expectationState expectationCurrent /
            observableExpectation expectationState expectationDensity)
  | .namedElementarySpectrumNotPhononRotonFormulas =>
      PaperFidelity.Separates
        (hasNamedElementarySpectrum wrongNamedElementarySpectrum)
        (retainsPhononRotonDispersionFormulas
          wrongNamedElementarySpectrum)
  | .excitationThermodynamicsNotWallEquilibration =>
      PaperFidelity.Separates
        (ExcitationThermodynamicsAvailable excitationThermodynamicsWithoutRotationStatistics /\
          0 < excitationThermodynamicsWithoutRotationStatistics.vesselAngularVelocityValue)
        (RotatingExcitationGasEquilibriumAt
          excitationThermodynamicsWithoutRotationStatistics)
  | .phononRotonSpectrumNotTwoVelocityHydrodynamics =>
      PaperFidelity.Separates
        (retainsPhononRotonDispersionFormulas
          elementarySpectrumWithoutHydrodynamics.spectrum)
        (TwoVelocityHydrodynamicsAvailable
          elementarySpectrumWithoutHydrodynamics)
  | .selectedWallChannelStabilityNotAllDissipationAbsence =>
      PaperFidelity.Separates
        (SelectedWallChannelStable stableWallWithVortexDissipation)
        (AllBoundaryAndVortexDissipationAbsent
          stableWallWithVortexDissipation)
  | .positiveQuadraticRotonMomentumNotAttainedMinimum =>
      PaperFidelity.Separates
        (PositiveQuadraticRotonMomentumAvailable
          quadraticRotonAtNonminimalMomentum)
        (SelectedRotonMomentumAttainsMinimum
          quadraticRotonAtNonminimalMomentum)
  | .namedCriticalVelocityNotBranchThresholdFormulas =>
      PaperFidelity.Separates
        (PositiveCriticalVelocityAvailable
          positiveCriticalVelocityWithoutRotonThreshold)
        (RetainsBranchThresholdFormulas
          positiveCriticalVelocityWithoutRotonThreshold)
  | .positiveSoundSpeedNotPhononEnergy =>
      PaperFidelity.Separates
        (0 < positiveSoundWithoutPhononEnergy.soundSpeedValue)
        (positiveSoundWithoutPhononEnergy.phononEnergyValue =
          positiveSoundWithoutPhononEnergy.soundSpeedValue *
            positiveSoundWithoutPhononEnergy.phononMomentumValue)
  | .phononDispersionNotQuadraticRotonEnergy =>
      PaperFidelity.Separates
        (phononDispersionWithoutRotonEnergy.phononEnergyValue =
          phononDispersionWithoutRotonEnergy.soundSpeedValue *
            phononDispersionWithoutRotonEnergy.phononMomentumValue)
        (phononDispersionWithoutRotonEnergy.rotonEnergyValue =
          phononDispersionWithoutRotonEnergy.rotonGapValue +
            phononDispersionWithoutRotonEnergy.rotonMomentumValue ^ 2 /
              (2 * phononDispersionWithoutRotonEnergy.rotonEffectiveMassValue))
  | .rotonEnergyMinimumNotVelocityMinimum =>
      PaperFidelity.Separates
        (physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonEnergyMinimumMomentumValue = 0)
        (physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonEnergyMinimumMomentumValue =
          physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonMomentumValue)
  | .quadraticRotonEnergyNotThresholdMinimizer =>
      PaperFidelity.Separates
        (quadraticRotonAwayFromWallThreshold.rotonEnergyValue =
          quadraticRotonAwayFromWallThreshold.rotonGapValue +
            quadraticRotonAwayFromWallThreshold.rotonMomentumValue ^ 2 /
              (2 * quadraticRotonAwayFromWallThreshold.rotonEffectiveMassValue))
        (quadraticRotonAwayFromWallThreshold.rotonEnergyValue /
          quadraticRotonAwayFromWallThreshold.rotonMomentumValue =
            quadraticRotonAwayFromWallThreshold.rotonThresholdValue)
  | .phononThresholdNotRotonThreshold =>
      PaperFidelity.Separates
        (physicalOriginalQuadraticRotonAndLowTemperatureGas.phononThresholdValue =
          physicalOriginalQuadraticRotonAndLowTemperatureGas.soundSpeedValue)
        (physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonThresholdValue =
          physicalOriginalQuadraticRotonAndLowTemperatureGas.soundSpeedValue)
  | .phononSubthresholdNotRotonSubthreshold =>
      PaperFidelity.Separates
        (phononSubthresholdFlowAboveRotonThreshold.selectedFlowSpeedValue <
          phononSubthresholdFlowAboveRotonThreshold.phononThresholdValue)
        (phononSubthresholdFlowAboveRotonThreshold.selectedFlowSpeedValue <
          phononSubthresholdFlowAboveRotonThreshold.rotonThresholdValue)
  | .lowTemperatureGapNotDebyeHeatCapacity =>
      PaperFidelity.Separates
        (lowTemperatureWithoutDebyeHeatLaw.boltzmannConstantValue *
          lowTemperatureWithoutDebyeHeatLaw.temperatureValue <
            lowTemperatureWithoutDebyeHeatLaw.rotonGapValue)
        (lowTemperatureWithoutDebyeHeatLaw.phononHeatCapacityValue =
          lowTemperatureWithoutDebyeHeatLaw.phononHeatCoefficientValue *
            lowTemperatureWithoutDebyeHeatLaw.temperatureValue ^ 3)
  | .completeThermodynamicsNotIndependentWallThreshold =>
      PaperFidelity.Separates
        (completeThermodynamicsWithoutCorrectWallThreshold
          |>.RetainsOriginalSpectrumAndLowTemperatureThermodynamics)
        (completeThermodynamicsWithoutCorrectWallThreshold
          |>.HasOriginalAttainedPhononAndRotonWallThresholds)
  | .debyeHeatCapacityNotThreeDimensionalRotonPopulation =>
      PaperFidelity.Separates
        (debyeHeatWithoutThreeDimensionalRotons.phononHeatCapacityValue =
          debyeHeatWithoutThreeDimensionalRotons.phononHeatCoefficientValue *
            debyeHeatWithoutThreeDimensionalRotons.temperatureValue ^ 3)
        (∀ temperature, 0 < temperature ->
          debyeHeatWithoutThreeDimensionalRotons.thermalState.rotonNumberPerMassAt temperature =
            debyeHeatWithoutThreeDimensionalRotons.thermalState.parameters.classicalRotonNumberPerMass temperature)
  | .literalQuarticHeatAndEnergyNotThermodynamicConsistency =>
      PaperFidelity.Separates
        (PhononRotonThermalReadout.Countermodels.originalThermalSample.ThermalCalculationInputsAt /\
          PhononRotonThermalReadout.PrintedQuarticHeatFamilyAt PhononRotonThermalReadout.Countermodels.literalQuarticHeat 1)
        (PhononRotonThermalReadout.Countermodels.originalThermalSample.PrintedHeatHasThermodynamicMeaningAt
          PhononRotonThermalReadout.Countermodels.literalQuarticHeat 1)
  | .weakGapNotOnePercentResponseAccuracy =>
      PaperFidelity.Separates
        (PhononRotonGasData.Countermodels.originalContinuousGas.parameters.boltzmannConstant * (4 : Real) <
          PhononRotonGasData.Countermodels.originalContinuousGas.parameters.rotonGap /\
          0 < PhononRotonGasData.Countermodels.originalContinuousGas.momentumSquared PhononRotonGasData.Countermodels.nonzeroTestMomentum)
        (|(PhononRotonGasData.Countermodels.originalContinuousGas.quantumRotonData .bose 4).responseWeight
            PhononRotonGasData.Countermodels.nonzeroTestMomentum -
          (PhononRotonGasData.Countermodels.originalContinuousGas.rotonData 4).responseWeight
            PhononRotonGasData.Countermodels.nonzeroTestMomentum| ≤
          (1 / 100 : Real) * (PhononRotonGasData.Countermodels.originalContinuousGas.rotonData 4).responseWeight
            PhononRotonGasData.Countermodels.nonzeroTestMomentum)
  | .measuredGapNotMeasuredEffectiveMass =>
      PaperFidelity.Separates
        (experimentalGapWithoutExperimentalEffectiveMass.rotonGapValue /
          experimentalGapWithoutExperimentalEffectiveMass.boltzmannConstantValue = 8)
        (7 ≤ experimentalGapWithoutExperimentalEffectiveMass.rotonEffectiveMassValue /
          experimentalGapWithoutExperimentalEffectiveMass.heliumAtomMassValue)
  | .twoMotionDensityNotParticleSpeciesPartition =>
      PaperFidelity.Separates
        (fractionalPhononResponse.HasTwoMotionMassFractions /\
          ∀ axis driftAxis, HasDerivAt (phononMassCurrentAt axis driftAxis)
            (if axis = driftAxis then fractionalPhononResponse.normalDensityValue else 0) 0)
        (fractionalPhononResponse.ExactAtomPartitionAt 100 1 1)
  | .integerResponseNotAbsenceOfEveryExactPartition =>
      PaperFidelity.Separates
        physicalTwoMotionCounterflow.HasTwoMotionMassFractions
        (Not (physicalTwoMotionCounterflow.ExactAtomPartitionAt 4 1 1))
  | .heatCurrentNotEntropyCurrent =>
      PaperFidelity.Separates
        physicalTwoMotionCounterflow.TransportDomainAt
        (physicalTwoMotionCounterflow.normalHeatCurrentValue = physicalTwoMotionCounterflow.entropyCurrentValue)
  | .rotatingResponseNotAxialCounterflow =>
      PaperFidelity.Separates
        (stationaryAxialTransport.RotatingVesselSetupAt /\
          stationaryAxialTransport.RotatingResponseAt /\ stationaryAxialTransport.TemperatureEndpointsAt)
        (0 < stationaryAxialTransport.normalHeatCurrentValue)
  | .wallFrameHeatlessNotEveryFrame =>
      PaperFidelity.Separates
        (clampedNormalMotion.normalHeatCurrentValue = 0)
        ((clampedNormalMotion.boosted 1).normalHeatCurrentValue = 0)
  | .wallFrameHeatlessNotMassFrameHeatless =>
      PaperFidelity.Separates
        (clampedNormalMotion.normalHeatCurrentValue = 0)
        (clampedNormalMotion.heatCurrentRelativeToMassFlowValue = 0)
  | .zeroMassCurrentNotZeroEntropyTransport =>
      PaperFidelity.Separates
        (physicalTwoMotionCounterflow.massCurrentValue = 0)
        (physicalTwoMotionCounterflow.entropyCurrentValue = 0)
  | .heatlessSuperflowNotHeatlessNormalMotion =>
      PaperFidelity.Separates
        (physicalTwoMotionCounterflow.superfluidHeatCurrentValue = 0)
        (physicalTwoMotionCounterflow.normalHeatCurrentValue = 0)
  | .wallCarriedNormalMotionNotWholeLiquidRotation =>
      PaperFidelity.Separates
        (physicalTwoMotionCounterflow.normalAngularVelocityValue =
          physicalTwoMotionCounterflow.wallAngularVelocityValue)
        (physicalTwoMotionCounterflow.carriedMomentOfInertiaValue =
          physicalTwoMotionCounterflow.fullMomentOfInertiaValue)
  | .reducedInertiaNotStationarySuperflow =>
      PaperFidelity.Separates
        (reducedInertiaWithMovingSuperfluid.carriedMomentOfInertiaValue <
          reducedInertiaWithMovingSuperfluid.fullMomentOfInertiaValue)
        (reducedInertiaWithMovingSuperfluid.superfluidAngularVelocityValue = 0)
  | .zeroTemperatureFractionNotLambdaEndpoint =>
      PaperFidelity.Separates
        (zeroTemperatureFractionWithoutLambdaEndpoint.absoluteZeroNormalDensityValue = 0)
        (zeroTemperatureFractionWithoutLambdaEndpoint.lambdaPointNormalDensityValue =
          zeroTemperatureFractionWithoutLambdaEndpoint.lambdaPointTotalDensityValue)
  | .firstSoundSpeedNotSecondSoundSpeed =>
      PaperFidelity.Separates
        (physicalOriginalTwoSoundModes.firstSoundSpeedValue ^ 2 =
          physicalOriginalTwoSoundModes.pressureDensityDerivativeValue)
        (physicalOriginalTwoSoundModes.secondSoundSpeedValue =
          physicalOriginalTwoSoundModes.firstSoundSpeedValue)
  | .finiteTemperatureSecondSoundNotZeroTemperatureLimit =>
      PaperFidelity.Separates
        (secondSoundWithoutItsLowTemperatureLimit.secondSoundSpeedValue ^ 2 =
          secondSoundWithoutItsLowTemperatureLimit.temperatureValue *
            secondSoundWithoutItsLowTemperatureLimit.entropyPerMassValue ^ 2 *
              secondSoundWithoutItsLowTemperatureLimit.superfluidDensityValue /
                (secondSoundWithoutItsLowTemperatureLimit.specificHeatValue *
                  secondSoundWithoutItsLowTemperatureLimit.normalDensityValue))
        (Tendsto (fun temperature => (secondSoundWithoutItsLowTemperatureLimit.soundFamily.secondModeAt temperature).speed)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (secondSoundWithoutItsLowTemperatureLimit.soundVelocityValue / Real.sqrt 3)))
  | .lambdaPointSilenceNotFiniteTemperatureSilence =>
      PaperFidelity.Separates
        (Tendsto (fun temperature => (physicalOriginalTwoSoundModes.soundFamily.secondModeAt temperature).speed)
          (nhdsWithin physicalOriginalTwoSoundModes.lambdaTemperatureValue (Set.Iio physicalOriginalTwoSoundModes.lambdaTemperatureValue)) (nhds 0))
        (physicalOriginalTwoSoundModes.secondSoundSpeedValue = 0)
  | .omittedNormalViscosityNotVanishingPhysicalViscosity =>
      PaperFidelity.Separates
        ((physicalOriginalTwoSoundModes.soundFamily.firstModeAt physicalOriginalTwoSoundModes.temperatureValue).LinearWaveEquationsAt
          physicalOriginalTwoSoundModes.selectedState physicalOriginalTwoSoundModes.waveNumberValue)
        (physicalOriginalTwoSoundModes.physicalNormalViscosityValue = 0)
  | .constantWaveProfileNotPropagationBalance =>
      PaperFidelity.Separates
        ((SoundPropagation.Countermodels.leadingPhononFamily.stateAt 2).PhysicalDomainAt /\
          SoundPropagation.Countermodels.constantProfileWithWrongSpeed.LinearWaveEquationsAt
            (SoundPropagation.Countermodels.leadingPhononFamily.stateAt 2) 0)
        (SoundPropagation.Countermodels.constantProfileWithWrongSpeed.LinearizedBalancesAt
          (SoundPropagation.Countermodels.leadingPhononFamily.stateAt 2))
  | .onePotentialNotIdenticalHeldVariableConventions =>
      PaperFidelity.Separates
        SoundPropagation.Countermodels.coupledState.PhysicalDomainAt
        (SoundPropagation.Countermodels.coupledState.pressureDensityDerivative =
            SoundPropagation.Countermodels.coupledState.adiabaticPressureDensityDerivative /\
          SoundPropagation.Countermodels.coupledState.heatPerMass =
            SoundPropagation.Countermodels.coupledState.isobaricHeatPerMass)
  | .coupledWavesNotDecoupledSoundEstimates =>
      PaperFidelity.Separates
        (SoundPropagation.Countermodels.coupledFirstMode.PropagatingWaveAt SoundPropagation.Countermodels.coupledState 1 /\
          SoundPropagation.Countermodels.coupledSecondMode.PropagatingWaveAt SoundPropagation.Countermodels.coupledState 1)
        (SoundPropagation.Countermodels.coupledFirstMode.speed ^ 2 = SoundPropagation.Countermodels.coupledState.pressureDensityDerivative /\
          SoundPropagation.Countermodels.coupledSecondMode.speed ^ 2 = SoundPropagation.Countermodels.coupledState.secondSoundEstimateSquared)
  | .vanishingSuperfluidDensityNotZeroSoundWithoutRegularity =>
      PaperFidelity.Separates
        ((∀ᶠ temperature in nhdsWithin (1 : Real) (Set.Iio 1),
            SoundPropagation.Countermodels.singularPrefactorFamily.PhysicalModesAt temperature) /\
          Tendsto (fun temperature => (SoundPropagation.Countermodels.singularPrefactorFamily.stateAt temperature).superfluidDensity)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
        (Tendsto (fun temperature => (SoundPropagation.Countermodels.singularPrefactorFamily.secondModeAt temperature).speed)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
  | .idealSoundWaveNotPositiveViscositySolution =>
      PaperFidelity.Separates
        ((SoundPropagation.Countermodels.leadingPhononFamily.firstModeAt 2).LinearWaveEquationsAt
          (SoundPropagation.Countermodels.leadingPhononFamily.stateAt 2) 1)
        (∀ time position, (SoundPropagation.Countermodels.leadingPhononFamily.firstModeAt 2).viscousMomentumResidual
          (SoundPropagation.Countermodels.leadingPhononFamily.stateAt 2) 1 1 time position = 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | potentialVortexGapNotDerivedOrdering =>
      exact a_potential_vortex_gap_does_not_derive_the_spectrum_ordering
  | conservedSeparatedMotionSectorsNotEnergyGap =>
      obtain ⟨model, separation, noGap⟩ :=
        conserved_separated_motion_sectors_do_not_supply_an_energy_interval
      exact ⟨⟨model, separation⟩, noGap⟩
  | operatorConservationNotPotentialStateExistence =>
      obtain ⟨closure, conservation, stationary, absent⟩ :=
        actual_commutation_and_conservation_do_not_supply_a_potential_state
      exact ⟨⟨closure, conservation, stationary⟩, absent⟩
  | hamiltonianCommutationNotZeroVorticity =>
      obtain ⟨stationary, commutes, nonzero⟩ :=
        commutation_with_the_hamiltonian_does_not_imply_zero_vorticity
      exact ⟨⟨stationary, commutes⟩, nonzero⟩
  | zeroVorticityExpectationNotPotentialSector =>
      obtain ⟨stationary, expectation, nonzero⟩ :=
        a_zero_vorticity_expectation_does_not_put_the_state_in_the_potential_sector
      exact ⟨⟨stationary, expectation⟩, nonzero⟩
  | stationaryVorticitySeparationNotAllSuperpositions =>
      obtain ⟨model, separated, superpositions⟩ :=
        stationary_vorticity_separation_does_not_exclude_arbitrary_quantum_superpositions
      exact ⟨⟨model, separated⟩, superpositions⟩
  | symmetrizedVelocityNotOneSidedQuotient =>
      exact the_symmetrized_velocity_is_not_the_one_sided_density_quotient
  | microscopicVelocityNotRatioOfMeans =>
      obtain ⟨normalized, inverse, density, distinct⟩ :=
        microscopic_velocity_does_not_mean_current_divided_by_mean_density
      exact ⟨⟨normalized, inverse, density⟩, distinct⟩
  | namedElementarySpectrumNotPhononRotonFormulas =>
      exact named_elementary_spectrum_does_not_supply_phonon_roton_dispersion_formulas
  | excitationThermodynamicsNotWallEquilibration =>
      exact excitation_thermodynamics_does_not_supply_rotating_wall_equilibrium
  | phononRotonSpectrumNotTwoVelocityHydrodynamics =>
      exact an_elementary_spectrum_does_not_supply_two_velocity_hydrodynamics
  | selectedWallChannelStabilityNotAllDissipationAbsence =>
      exact selected_wall_channel_stability_does_not_exclude_every_dissipation_mechanism
  | positiveQuadraticRotonMomentumNotAttainedMinimum =>
      exact one_quadratic_roton_momentum_does_not_attain_critical_threshold
  | namedCriticalVelocityNotBranchThresholdFormulas =>
      exact a_critical_velocity_label_does_not_supply_branch_threshold_formulas
  | positiveSoundSpeedNotPhononEnergy =>
      exact positive_sound_speed_does_not_fix_the_phonon_energy
  | phononDispersionNotQuadraticRotonEnergy =>
      exact phonon_dispersion_does_not_fix_the_quadratic_roton_energy
  | rotonEnergyMinimumNotVelocityMinimum =>
      exact the_original_roton_energy_minimum_is_not_the_velocity_minimizing_momentum
  | quadraticRotonEnergyNotThresholdMinimizer =>
      exact a_quadratic_roton_energy_does_not_select_the_threshold_minimizer
  | phononThresholdNotRotonThreshold =>
      exact the_phonon_wall_threshold_does_not_equal_the_roton_threshold
  | phononSubthresholdNotRotonSubthreshold =>
      exact the_phonon_speed_bound_does_not_exclude_roton_creation
  | lowTemperatureGapNotDebyeHeatCapacity =>
      exact the_low_temperature_gap_regime_does_not_supply_debye_heat_capacity
  | completeThermodynamicsNotIndependentWallThreshold =>
      exact complete_low_temperature_thermodynamics_does_not_supply_the_independent_wall_threshold
  | debyeHeatCapacityNotThreeDimensionalRotonPopulation =>
      exact debye_heat_capacity_does_not_supply_the_three_dimensional_roton_population
  | literalQuarticHeatAndEnergyNotThermodynamicConsistency =>
      exact PhononRotonThermalReadout.Countermodels.the_literal_heat_and_energy_families_do_not_supply_thermodynamic_consistency
  | weakGapNotOnePercentResponseAccuracy =>
      exact PhononRotonGasData.Countermodels.the_weak_gap_inequality_does_not_give_one_percent_actual_response_accuracy
  | measuredGapNotMeasuredEffectiveMass =>
      exact the_measured_gap_does_not_fix_the_measured_effective_mass_ratio
  | twoMotionDensityNotParticleSpeciesPartition =>
      exact a_two_motion_density_decomposition_is_not_a_partition_of_helium_atoms
  | integerResponseNotAbsenceOfEveryExactPartition =>
      obtain ⟨fractions, partition⟩ := integral_mass_fractions_can_admit_an_exact_atom_partition
      exact ⟨fractions, fun exclusion => exclusion partition⟩
  | heatCurrentNotEntropyCurrent => exact heat_current_is_not_entropy_current
  | rotatingResponseNotAxialCounterflow => exact rotating_statistics_does_not_supply_axial_counterflow
  | wallFrameHeatlessNotEveryFrame => exact heatless_transport_in_the_wall_frame_is_not_heatless_in_every_frame
  | wallFrameHeatlessNotMassFrameHeatless =>
      obtain ⟨_mass, _entropy, noThermal, relative⟩ :=
        a_clamped_normal_motion_can_transport_mass_without_entropy_or_thermal_flux
      refine ⟨noThermal, ?_⟩
      rw [relative]
      norm_num
  | zeroMassCurrentNotZeroEntropyTransport =>
      exact zero_total_mass_current_does_not_mean_zero_entropy_transport
  | heatlessSuperflowNotHeatlessNormalMotion =>
      exact a_heatless_superfluid_motion_does_not_eliminate_normal_heat_transport
  | wallCarriedNormalMotionNotWholeLiquidRotation =>
      exact wall_carried_normal_motion_does_not_rotate_the_whole_liquid
  | reducedInertiaNotStationarySuperflow =>
      exact reduced_carried_inertia_does_not_by_itself_make_superflow_stationary
  | zeroTemperatureFractionNotLambdaEndpoint =>
      exact the_absolute_zero_normal_fraction_does_not_fix_the_lambda_point_endpoint
  | firstSoundSpeedNotSecondSoundSpeed =>
      exact the_first_sound_speed_does_not_equal_the_second_sound_speed
  | finiteTemperatureSecondSoundNotZeroTemperatureLimit =>
      exact finite_temperature_second_sound_does_not_fix_its_zero_temperature_limit
  | lambdaPointSilenceNotFiniteTemperatureSilence =>
      exact vanishing_lambda_point_sound_does_not_erase_finite_temperature_second_sound
  | omittedNormalViscosityNotVanishingPhysicalViscosity =>
      exact omitting_normal_viscosity_from_the_displayed_equations_does_not_make_it_zero
  | constantWaveProfileNotPropagationBalance =>
      obtain ⟨domain, wave, notBalance⟩ := SoundPropagation.Countermodels.a_zero_wave_number_does_not_enforce_the_propagation_balances
      exact ⟨⟨domain, wave⟩, notBalance⟩
  | onePotentialNotIdenticalHeldVariableConventions =>
      exact SoundPropagation.Countermodels.the_same_potential_does_not_identify_different_held_variable_conventions
  | coupledWavesNotDecoupledSoundEstimates =>
      obtain ⟨first, second, notDecoupled⟩ := SoundPropagation.Countermodels.actual_coupled_modes_do_not_have_the_decoupled_sound_speeds
      exact ⟨⟨first, second⟩, notDecoupled⟩
  | vanishingSuperfluidDensityNotZeroSoundWithoutRegularity =>
      obtain ⟨modes, density, notZero⟩ := SoundPropagation.Countermodels.vanishing_superfluid_density_does_not_alone_force_zero_second_sound
      exact ⟨⟨modes, density⟩, notZero⟩
  | idealSoundWaveNotPositiveViscositySolution =>
      exact SoundPropagation.Countermodels.an_ideal_sound_wave_does_not_solve_the_positive_viscosity_equation

theorem fidelity_certificate
    {T : LandauTypes}
    (context : SemanticContext T)
    (spectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumLiquidSpectrum)
    (thermodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationThermodynamics)
    (flow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .subthresholdFlow)
    (statistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoMotionStatistics)
    (hydrodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamics)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | quantumLiquidSpectrum => exact spectrum
  | excitationThermodynamics => exact thermodynamics
  | subthresholdFlow => exact flow
  | twoMotionStatistics => exact statistics
  | hydrodynamics => exact hydrodynamics
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.LandauSuperfluidity1941
