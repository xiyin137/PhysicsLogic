import PhysicsLogic.Papers.CallenWelton1951.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Callen and Welton's 1951 Noise Relation

The independently reviewed ledgers distinguish perturbative dissipation,
equilibrium fluctuation, the printed generalized quantum Nyquist formulas,
classical Brownian, vacuum-radiation and acoustic specializations, coherent
source interpretation, and the explicitly unfinished irreversibility program.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallenWelton1951

open PhysicsLogic.Logic

namespace Fidelity

def perturbativeDissipationDependencySteps : List StepId :=
  [.deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation]

def equilibriumFluctuationDependencySteps : List StepId :=
  [.deriveFluctuationResult, .deriveDissipationResult,
    .stateDissipationSetup, .supplyDissipationCalculation,
    .stateFluctuationSetup, .supplyFluctuationCalculation]

def printedGeneralizedNyquistFormulaDependencySteps : List StepId :=
  [.retainRelationFormulaPackage, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation]

def generalizedQuantumNoiseDissipationDependencySteps : List StepId :=
  [.deriveRelationResult, .deriveDissipationResult,
    .stateDissipationSetup, .supplyDissipationCalculation,
    .deriveFluctuationResult, .stateFluctuationSetup,
    .supplyFluctuationCalculation, .supplyRelationCalculation]

def sharedNoiseDissipationRealizationDependencySteps : List StepId :=
  [.realizeSharedResult, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation]

def brownianMotionSpecializationDependencySteps : List StepId :=
  [.deriveBrownianResult, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation, .stateBrownianSetup,
    .supplyBrownianCalculation]

def vacuumRadiationSpecializationDependencySteps : List StepId :=
  [.deriveVacuumResult, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation, .stateVacuumSetup,
    .supplyVacuumCalculation]

def acousticPressureSpecializationDependencySteps : List StepId :=
  [.deriveAcousticResult, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation, .stateAcousticSetup,
    .supplyAcousticCalculation]

def futureIrreversibilityObligationDependencySteps : List StepId :=
  [.stateFutureAssessment]

def qualifiedCoherenceInterpretationDependencySteps : List StepId :=
  [.deriveInterpretationResult, .deriveRelationResult,
    .deriveDissipationResult, .stateDissipationSetup,
    .supplyDissipationCalculation, .deriveFluctuationResult,
    .stateFluctuationSetup, .supplyFluctuationCalculation,
    .supplyRelationCalculation, .stateCoherentSource, .stateCoupling,
    .supplyInterpretationCalculation, .stateFutureAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dissipationResult,
     expectedSteps := perturbativeDissipationDependencySteps },
   { claim := .fluctuationResult,
     expectedSteps := equilibriumFluctuationDependencySteps },
   { claim := .relationFormula,
     expectedSteps := printedGeneralizedNyquistFormulaDependencySteps },
   { claim := .relationResult,
     expectedSteps := generalizedQuantumNoiseDissipationDependencySteps },
   { claim := .sharedResult,
     expectedSteps := sharedNoiseDissipationRealizationDependencySteps },
   { claim := .brownianResult,
     expectedSteps := brownianMotionSpecializationDependencySteps },
   { claim := .vacuumResult,
     expectedSteps := vacuumRadiationSpecializationDependencySteps },
   { claim := .acousticResult,
     expectedSteps := acousticPressureSpecializationDependencySteps },
   { claim := .futureAssessment,
     expectedSteps := futureIrreversibilityObligationDependencySteps },
   { claim := .interpretationResult,
     expectedSteps := qualifiedCoherenceInterpretationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dissipationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .fluctuationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .relationFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .relationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .brownianResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .vacuumResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .acousticResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .futureAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .interpretationResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .perturbativeDissipation, expectedRoutes := [] },
   { route := .equilibriumFluctuation,
     expectedRoutes := [.perturbativeDissipation] },
   { route := .generalizedNoiseDissipation,
     expectedRoutes := [.equilibriumFluctuation] },
   { route := .brownianMotion,
     expectedRoutes := [.generalizedNoiseDissipation] },
   { route := .vacuumRadiation,
     expectedRoutes := [.generalizedNoiseDissipation] },
   { route := .acousticPressure,
     expectedRoutes := [.generalizedNoiseDissipation] },
   { route := .interpretationScope,
     expectedRoutes := [.generalizedNoiseDissipation] }]

inductive BoundaryId where
  | zeroDriveNotNoiseResistance
  | reactiveModulusNotDissipation
  | peakAmplitudeNotRmsPowerCoefficient
  | exactQuantumFormulaNotClassicalRegime
  | finiteBinNotContinuumAngularMeasure
  | selectedFrequencyNotIntegratedClassicalControl
  | pointwiseQuantumRelationNotFiniteNoise
  | finitePositiveLineNotOrdinarySourceDensity
  | fixedSystemLocalFDTNotCanonicalSpectralMultiplicity
  | pointwiseThermalFDTNotSameCoordinateAtOppositeFrequencies
  | fullTransitionSumNotSymmetrizedHalfSum
  | namedGeneralizedRelationNotPrintedQuantumNoiseFormula
  | generalizedForceLabelNotExtensiveConjugacy
  | equilibriumDissipativeSetupNotNoiseCalculation
  | separateNoiseAndDissipationNotRelationBridge
  | oneFrequencyRelationNotFullSectorRelation
  | numericalEqualityNotPhysicalDissipationReadout
  | numericalEqualityNotPhysicalNoiseReadout
  | positiveTemperatureNotBoltzmannDetailedBalance
  | detailedBalanceNotDissipativeDifference
  | dissipativeDifferenceNotFluctuationSum
  | fluctuationSumNotDetailedBalance
  | spectralSumsNotZeroPointEnergy
  | zeroPointEnergyNotPlanckOccupation
  | planckOccupationNotZeroPointEnergy
  | positiveResistanceNotQuantumNoiseSpectrum
  | quantumNoiseNotClassicalNoise
  | classicalRegimeNotExactEquipartition
  | positiveFrictionNotBrownianNoise
  | lowFrequencyBrownianNoiseNotHighFrequencyWhiteNoise
  | brownianNoiseNotDipoleRadiationResistance
  | dipoleResistanceNotElectricFieldVariance
  | electricFieldVarianceNotIsotropicEnergyDensity
  | vacuumZeroPointNotPlanckDensity
  | vacuumPlanckNotZeroPointDensity
  | volumePressureNotDoubleWallPressure
  | doubleWallPressureNotVelocityNode
  | wallVelocityNodeNotAdiabaticSound
  | distinctSystemsNotInitialIsolation
  | initialCoherenceNotLaterCoupling
  | laterCouplingNotFluctuationBackreaction
  | fluctuationBackreactionNotCoherenceLoss
  | coherenceLossNotEnergyTransferBalance
  | transferredEnergyNotThermalRemainder
  | proposedIrreversibilityNotCompletedTheory
deriving DecidableEq, Repr

open GeneralizedNoiseFramework
open QuantumResponse.Countermodels
open OriginalSpectralBalanceReadout
open OriginalBrownianRadiationAcousticReadout
open OriginalTwoSystemCoherenceReadout
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .zeroDriveNotNoiseResistance =>
      PaperFidelity.Separates
        (unprobedDoubleImpedance.PhysicalAt ∧ unprobedDoubleImpedance.PowerCorrespondenceAt)
        (unprobedDoubleImpedance.forceNoiseDensity = (2 / Real.pi) *
          unprobedDoubleImpedance.drive.impedance.re *
            QuantumResponse.oscillatorEnergy unprobedDoubleImpedance.thermalScale unprobedDoubleImpedance.gap)
  | .reactiveModulusNotDissipation =>
      PaperFidelity.Separates
        (Complex.normSq Complex.I = 1 ∧ QuantumResponse.cyclePower Complex.I 1 = 0)
        (QuantumResponse.cyclePower Complex.I 1 = Complex.normSq Complex.I / 2)
  | .peakAmplitudeNotRmsPowerCoefficient =>
      PaperFidelity.Separates
        (QuantumResponse.cyclePower 1 1 = 1 / 2)
        (QuantumResponse.cyclePower 1 1 = 1)
  | .exactQuantumFormulaNotClassicalRegime =>
      PaperFidelity.Separates
        ((oneBinReadout (1 / 2) (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt)
        ((oneBinReadout (1 / 2) (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt ())
  | .finiteBinNotContinuumAngularMeasure =>
      PaperFidelity.Separates
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt)
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).toSpectralReadout.AngularFrequencyRepresentationAt)
  | .selectedFrequencyNotIntegratedClassicalControl =>
      PaperFidelity.Separates
        (twoBandReadout.PhysicalAt ∧ twoBandReadout.FiniteAt ∧ twoBandReadout.QuantumRelationAt ∧
          twoBandReadout.reducedPlanck * twoBandReadout.frequency false ≤
            2 * (1 / 2 : Real) * twoBandReadout.thermalScale)
        (|twoBandReadout.totalNoise - twoBandReadout.classicalTotal| ≤
          (1 / 2 : Real) * twoBandReadout.classicalTotal)
  | .pointwiseQuantumRelationNotFiniteNoise =>
      PaperFidelity.Separates
        (unfilteredQuantumContinuum.PhysicalAt ∧ unfilteredQuantumContinuum.QuantumRelationAt ∧
          unfilteredQuantumContinuum.AngularFrequencyRepresentationAt)
        (MeasureTheory.Integrable unfilteredQuantumContinuum.forceNoise unfilteredQuantumContinuum.frequencyMeasure)
  | .finitePositiveLineNotOrdinarySourceDensity =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2))
        (twoFrequencyFamily.HasOrdinaryEnergyGapDensityOn (Set.Ioi 0))
  | .fixedSystemLocalFDTNotCanonicalSpectralMultiplicity =>
      PaperFidelity.Separates
        (twoFrequencyFamily.canonicalPairResolution.NonvacuousBandAt Set.univ Set.univ ∧
          doubledPairResolution.forwardBand Set.univ = 2 ∧
          ∀ states : Fin 2 × Fin 2, twoFrequencyFamily.pairEnergyGap states ≠ 0 →
            (twoFrequencyFamily.canonicalPairFamily.sliceAt states).symmetrizedSpectrum =
              (oscillatorEnergy 1 (twoFrequencyFamily.pairEnergyGap states) : Complex) *
                (twoFrequencyFamily.canonicalPairFamily.sliceAt states).relaxationSpectrum
                  (twoFrequencyFamily.pairEnergyGap states))
        (doubledPairResolution.ReconstructsCanonicalOn Set.univ)
  | .pointwiseThermalFDTNotSameCoordinateAtOppositeFrequencies =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
          changedObservableReverseSlice.NonvacuousAt (-Real.log 2) ∧
          changedObservableReverseSlice.symmetrizedSpectrum =
            (oscillatorEnergy 1 (-Real.log 2) : Complex) *
              changedObservableReverseSlice.relaxationSpectrum (-Real.log 2))
        (changedObservableReverseSlice.forwardSpectrum = twoLevelSelfSlice.backwardSpectrum)
  | .fullTransitionSumNotSymmetrizedHalfSum =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels.twoLevelSelfSlice
          |>.NonvacuousSelfAt (Real.log 2))
        (PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels.twoLevelSelfSlice.forwardSpectrum +
            PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels.twoLevelSelfSlice.backwardSpectrum =
          PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels.twoLevelSelfSlice.symmetrizedSpectrum)
  | .namedGeneralizedRelationNotPrintedQuantumNoiseFormula =>
      PaperFidelity.Separates
        (GeneralizedNyquistFormulaReadout.Countermodels.NamedGeneralizedNyquistOutputAt
          GeneralizedNyquistFormulaReadout.Countermodels.wrongNamedGeneralizedNyquistReadout)
        (GeneralizedNyquistFormulaReadout.Countermodels.wrongNamedGeneralizedNyquistReadout.SourceFormulaAt)
  | .generalizedForceLabelNotExtensiveConjugacy =>
      PaperFidelity.Separates
        (Countermodels.hasGeneralizedForceLabel
          Countermodels.forceWithoutExtensiveConjugacy)
        (Countermodels.hasExtensiveCoordinateConjugacy
          Countermodels.forceWithoutExtensiveConjugacy)
  | .equilibriumDissipativeSetupNotNoiseCalculation =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.Setup
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.equilibriumNoiseCalculation
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.system)
  | .separateNoiseAndDissipationNotRelationBridge =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.dissipationCalculation () ∧
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.equilibriumNoiseCalculation () ∧
            PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.noiseDissipationRelationCalculation ())
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.NoiseDissipationRelationBridge
  | .oneFrequencyRelationNotFullSectorRelation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.noiseValueAt
            .target .drive .low =
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.noisePredictedFromDissipationAt
            .selected .low
              (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.dissipationValueAt
                .target .low))
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.NoiseDissipationRelationBridge
  | .numericalEqualityNotPhysicalDissipationReadout =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.NoiseDissipationRelationBridge
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.DissipationReadoutBridge
  | .numericalEqualityNotPhysicalNoiseReadout =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.NoiseDissipationRelationBridge
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.NoiseReadoutBridge
  | .positiveTemperatureNotBoltzmannDetailedBalance =>
      PaperFidelity.Separates
        (0 < Countermodels.positiveTemperatureWithoutDetailedBalance.temperatureValue)
        (Countermodels.positiveTemperatureWithoutDetailedBalance.detailedBalanceRatioValue =
          Countermodels.positiveTemperatureWithoutDetailedBalance.upwardTransitionWeightValue /
            Countermodels.positiveTemperatureWithoutDetailedBalance.downwardTransitionWeightValue)
  | .detailedBalanceNotDissipativeDifference =>
      PaperFidelity.Separates
        (Countermodels.detailedBalanceWithoutDissipativeDifference.detailedBalanceRatioValue =
          Countermodels.detailedBalanceWithoutDissipativeDifference.upwardTransitionWeightValue /
            Countermodels.detailedBalanceWithoutDissipativeDifference.downwardTransitionWeightValue)
        (Countermodels.detailedBalanceWithoutDissipativeDifference.dissipativeSpectralDifferenceValue =
          Countermodels.detailedBalanceWithoutDissipativeDifference.downwardTransitionWeightValue -
            Countermodels.detailedBalanceWithoutDissipativeDifference.upwardTransitionWeightValue)
  | .dissipativeDifferenceNotFluctuationSum =>
      PaperFidelity.Separates
        (Countermodels.dissipativeDifferenceWithoutFluctuationSum.dissipativeSpectralDifferenceValue =
          Countermodels.dissipativeDifferenceWithoutFluctuationSum.downwardTransitionWeightValue -
            Countermodels.dissipativeDifferenceWithoutFluctuationSum.upwardTransitionWeightValue)
        (Countermodels.dissipativeDifferenceWithoutFluctuationSum.fluctuationSpectralSumValue =
          Countermodels.dissipativeDifferenceWithoutFluctuationSum.downwardTransitionWeightValue +
            Countermodels.dissipativeDifferenceWithoutFluctuationSum.upwardTransitionWeightValue)
  | .fluctuationSumNotDetailedBalance =>
      PaperFidelity.Separates
        (Countermodels.fluctuationSumWithoutDetailedBalance.fluctuationSpectralSumValue =
          Countermodels.fluctuationSumWithoutDetailedBalance.downwardTransitionWeightValue +
            Countermodels.fluctuationSumWithoutDetailedBalance.upwardTransitionWeightValue)
        (Countermodels.fluctuationSumWithoutDetailedBalance.detailedBalanceRatioValue =
          Countermodels.fluctuationSumWithoutDetailedBalance.upwardTransitionWeightValue /
            Countermodels.fluctuationSumWithoutDetailedBalance.downwardTransitionWeightValue)
  | .spectralSumsNotZeroPointEnergy =>
      PaperFidelity.Separates
        (Countermodels.spectralSumsWithoutZeroPoint.fluctuationSpectralSumValue =
          Countermodels.spectralSumsWithoutZeroPoint.downwardTransitionWeightValue +
            Countermodels.spectralSumsWithoutZeroPoint.upwardTransitionWeightValue)
        (0 < Countermodels.spectralSumsWithoutZeroPoint.zeroPointEnergyValue)
  | .zeroPointEnergyNotPlanckOccupation =>
      PaperFidelity.Separates
        (0 < Countermodels.zeroPointWithoutPlanckOccupation.zeroPointEnergyValue)
        (0 < Countermodels.zeroPointWithoutPlanckOccupation.planckOccupationEnergyValue)
  | .planckOccupationNotZeroPointEnergy =>
      PaperFidelity.Separates
        (0 < Countermodels.spectralSumsWithoutZeroPoint.planckOccupationEnergyValue)
        (0 < Countermodels.spectralSumsWithoutZeroPoint.zeroPointEnergyValue)
  | .positiveResistanceNotQuantumNoiseSpectrum =>
      PaperFidelity.Separates
        (0 < Countermodels.positiveResistanceWithoutQuantumNoise.dissipativeResistanceValue)
        (Countermodels.positiveResistanceWithoutQuantumNoise.quantumForceNoiseSpectrumValue =
          (2 / Real.pi) *
            Countermodels.positiveResistanceWithoutQuantumNoise.dissipativeResistanceValue *
              Countermodels.positiveResistanceWithoutQuantumNoise.oscillatorMeanEnergyValue)
  | .quantumNoiseNotClassicalNoise =>
      PaperFidelity.Separates
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
          (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt ())
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedMeanSquareForceValue =
          (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedClassicalMeanSquareForceValue)
  | .classicalRegimeNotExactEquipartition =>
      PaperFidelity.Separates
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).SourceFormulaAt ∧
          (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).highTemperatureOrLowFrequencyAt ())
        ((oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).oscillatorMeanEnergyValueAt () =
          (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).boltzmannConstantValue *
            (oneBinReadout 1 (Real.log 2) Real.pi (1 / 2)).selectedTemperatureValue)
  | .positiveFrictionNotBrownianNoise =>
      PaperFidelity.Separates
        (0 < Countermodels.positiveFrictionWithoutBrownianNoise.frictionValue)
        (0 < Countermodels.positiveFrictionWithoutBrownianNoise.lowBrownianNoiseValue)
  | .lowFrequencyBrownianNoiseNotHighFrequencyWhiteNoise =>
      PaperFidelity.Separates
        (physicalOriginalBrownianVacuumAndWallNoise.lowBrownianNoiseValue =
          (2 / Real.pi) * physicalOriginalBrownianVacuumAndWallNoise.frictionValue *
            physicalOriginalBrownianVacuumAndWallNoise.lowOscillatorEnergyValue)
        (physicalOriginalBrownianVacuumAndWallNoise.highBrownianNoiseValue =
          physicalOriginalBrownianVacuumAndWallNoise.lowBrownianNoiseValue)
  | .brownianNoiseNotDipoleRadiationResistance =>
      PaperFidelity.Separates
        (0 < Countermodels.brownianNoiseWithoutDipoleResistance.lowBrownianNoiseValue)
        (0 < Countermodels.brownianNoiseWithoutDipoleResistance.dipoleRadiationResistanceValue)
  | .dipoleResistanceNotElectricFieldVariance =>
      PaperFidelity.Separates
        (0 < Countermodels.dipoleResistanceWithoutElectricFieldVariance.dipoleRadiationResistanceValue)
        (0 < Countermodels.dipoleResistanceWithoutElectricFieldVariance.electricFieldComponentVarianceValue)
  | .electricFieldVarianceNotIsotropicEnergyDensity =>
      PaperFidelity.Separates
        (0 < Countermodels.electricFieldVarianceWithoutIsotropicDensity.electricFieldComponentVarianceValue)
        (Countermodels.electricFieldVarianceWithoutIsotropicDensity.isotropicVacuumEnergyDensityValue =
          3 * Countermodels.electricFieldVarianceWithoutIsotropicDensity.electricFieldComponentVarianceValue /
            (4 * Real.pi))
  | .vacuumZeroPointNotPlanckDensity =>
      PaperFidelity.Separates
        (0 < Countermodels.vacuumZeroPointWithoutPlanckDensity.vacuumZeroPointDensityValue)
        (0 < Countermodels.vacuumZeroPointWithoutPlanckDensity.vacuumPlanckDensityValue)
  | .vacuumPlanckNotZeroPointDensity =>
      PaperFidelity.Separates
        (0 < Countermodels.vacuumPlanckWithoutZeroPointDensity.vacuumPlanckDensityValue)
        (0 < Countermodels.vacuumPlanckWithoutZeroPointDensity.vacuumZeroPointDensityValue)
  | .volumePressureNotDoubleWallPressure =>
      PaperFidelity.Separates
        (0 < Countermodels.volumePressureWithoutDoubleWallPressure.volumePressureVarianceValue)
        (Countermodels.volumePressureWithoutDoubleWallPressure.wallPressureVarianceValue =
          2 * Countermodels.volumePressureWithoutDoubleWallPressure.volumePressureVarianceValue)
  | .doubleWallPressureNotVelocityNode =>
      PaperFidelity.Separates
        (Countermodels.doubledWallPressureWithoutVelocityNode.wallPressureVarianceValue =
          2 * Countermodels.doubledWallPressureWithoutVelocityNode.volumePressureVarianceValue)
        (Countermodels.doubledWallPressureWithoutVelocityNode.wallNormalVelocityValue = 0)
  | .wallVelocityNodeNotAdiabaticSound =>
      PaperFidelity.Separates
        (Countermodels.rigidWallNodeWithoutAdiabaticSound.wallNormalVelocityValue = 0)
        (Countermodels.rigidWallNodeWithoutAdiabaticSound.soundSpeedValue ^ 2 =
          Countermodels.rigidWallNodeWithoutAdiabaticSound.specificHeatPressureValue /
            (Countermodels.rigidWallNodeWithoutAdiabaticSound.gasDensityValue *
              Countermodels.rigidWallNodeWithoutAdiabaticSound.specificHeatVolumeValue *
                Countermodels.rigidWallNodeWithoutAdiabaticSound.isothermalCompressibilityValue))
  | .distinctSystemsNotInitialIsolation =>
      PaperFidelity.Separates
        (Countermodels.distinctSystemsWithoutInitialIsolation.sourceSystemIdentifierValue ≠
          Countermodels.distinctSystemsWithoutInitialIsolation.dissipativeSystemIdentifierValue)
        (Countermodels.distinctSystemsWithoutInitialIsolation.initialCouplingValue = 0)
  | .initialCoherenceNotLaterCoupling =>
      PaperFidelity.Separates
        (0 < Countermodels.initialCoherenceWithoutLaterCoupling.initialCoherenceValue)
        (0 < Countermodels.initialCoherenceWithoutLaterCoupling.laterCouplingValue)
  | .laterCouplingNotFluctuationBackreaction =>
      PaperFidelity.Separates
        (0 < Countermodels.laterCouplingWithoutFluctuationBackreaction.laterCouplingValue)
        (0 < Countermodels.laterCouplingWithoutFluctuationBackreaction.fluctuationBackreactionValue)
  | .fluctuationBackreactionNotCoherenceLoss =>
      PaperFidelity.Separates
        (0 < Countermodels.fluctuationBackreactionWithoutCoherenceLoss.fluctuationBackreactionValue)
        (Countermodels.fluctuationBackreactionWithoutCoherenceLoss.finalCoherenceValue = 0)
  | .coherenceLossNotEnergyTransferBalance =>
      PaperFidelity.Separates
        (Countermodels.coherenceLossWithoutConservedEnergyTransfer.finalCoherenceValue = 0)
        (Countermodels.coherenceLossWithoutConservedEnergyTransfer.initialSourceEnergyValue =
          Countermodels.coherenceLossWithoutConservedEnergyTransfer.finalThermalSourceEnergyValue +
            Countermodels.coherenceLossWithoutConservedEnergyTransfer.transferredEnergyValue)
  | .transferredEnergyNotThermalRemainder =>
      PaperFidelity.Separates
        (0 < Countermodels.transferredEnergyWithoutThermalRemainder.transferredEnergyValue)
        (0 < Countermodels.transferredEnergyWithoutThermalRemainder.finalThermalSourceEnergyValue)
  | .proposedIrreversibilityNotCompletedTheory =>
      PaperFidelity.Separates
        (0 < physicalOriginalDistinctSourceWithOpenIrreversibilityProgram.proposedFutureIrreversibilityTheoryCountValue)
        (0 < physicalOriginalDistinctSourceWithOpenIrreversibilityProgram.completedGeneralIrreversibilityTheoryCountValue)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | zeroDriveNotNoiseResistance =>
      obtain ⟨physical, power, notRelation⟩ := zero_drive_power_balance_does_not_determine_the_noise_resistance_relation
      exact ⟨⟨physical, power⟩, notRelation⟩
  | reactiveModulusNotDissipation =>
      obtain ⟨modulus, power, notModulus⟩ := a_reactive_periodic_response_has_no_in_phase_dissipation
      exact ⟨⟨modulus, power⟩, notModulus⟩
  | peakAmplitudeNotRmsPowerCoefficient =>
      exact peak_amplitude_and_rms_amplitude_do_not_have_the_same_power_coefficient
  | exactQuantumFormulaNotClassicalRegime =>
      exact the_exact_quantum_formula_is_valid_outside_the_selected_classical_regime
  | finiteBinNotContinuumAngularMeasure =>
      exact a_finite_spectral_bin_is_not_the_original_continuum_frequency_measure
  | selectedFrequencyNotIntegratedClassicalControl =>
      obtain ⟨physical, finite, quantum, small, notBound⟩ :=
        one_low_selected_frequency_does_not_control_the_integrated_classical_error
      exact ⟨⟨physical, finite, quantum, small⟩, notBound⟩
  | pointwiseQuantumRelationNotFiniteNoise =>
      obtain ⟨physical, quantum, angular, notFinite⟩ :=
        a_pointwise_quantum_relation_does_not_make_the_continuum_noise_integrable
      exact ⟨⟨physical, quantum, angular⟩, notFinite⟩
  | finitePositiveLineNotOrdinarySourceDensity =>
      exact active_positive_line_is_not_an_ordinary_energy_density
  | fixedSystemLocalFDTNotCanonicalSpectralMultiplicity =>
      obtain ⟨active, doubled, localFDT, notReconstruction⟩ :=
        fixed_system_local_fdt_does_not_fix_spectral_multiplicity
      exact ⟨⟨active, doubled, localFDT⟩, notReconstruction⟩
  | pointwiseThermalFDTNotSameCoordinateAtOppositeFrequencies =>
      obtain ⟨active, fdt, different⟩ := pointwise_thermal_fdt_does_not_fix_opposite_observable_lines
      exact ⟨⟨actual_two_level_self_noise_is_nonvacuous, active, fdt⟩, different⟩
  | fullTransitionSumNotSymmetrizedHalfSum =>
      exact PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels.full_transition_sum_is_not_the_symmetrized_half_sum
  | namedGeneralizedRelationNotPrintedQuantumNoiseFormula =>
      exact
        GeneralizedNyquistFormulaReadout.Countermodels.named_generalized_relation_does_not_supply_printed_nyquist_formula
  | generalizedForceLabelNotExtensiveConjugacy =>
      exact Countermodels.generalized_force_label_does_not_supply_extensive_conjugacy
  | equilibriumDissipativeSetupNotNoiseCalculation =>
      exact
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equilibrium_dissipative_setup_does_not_supply_noise_calculation
  | separateNoiseAndDissipationNotRelationBridge =>
      obtain ⟨dissipation, noise, calculation, notBridge⟩ :=
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.dissipation_and_noise_calculations_do_not_supply_relation_bridge
      exact ⟨⟨dissipation, noise, calculation⟩, notBridge⟩
  | oneFrequencyRelationNotFullSectorRelation =>
      exact
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.one_frequency_relation_does_not_establish_sector_relation
  | numericalEqualityNotPhysicalDissipationReadout =>
      obtain ⟨equality, notDissipation, _notNoise⟩ :=
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.numerical_equality_does_not_supply_physical_readout
      exact ⟨equality, notDissipation⟩
  | numericalEqualityNotPhysicalNoiseReadout =>
      obtain ⟨equality, _notDissipation, notNoise⟩ :=
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.numerical_equality_does_not_supply_physical_readout
      exact ⟨equality, notNoise⟩
  | positiveTemperatureNotBoltzmannDetailedBalance =>
      exact Countermodels.positive_temperature_does_not_fix_the_boltzmann_transition_ratio
  | detailedBalanceNotDissipativeDifference =>
      exact Countermodels.detailed_balance_does_not_supply_the_dissipative_transition_difference
  | dissipativeDifferenceNotFluctuationSum =>
      exact Countermodels.dissipative_transition_difference_does_not_supply_fluctuation_sum
  | fluctuationSumNotDetailedBalance =>
      exact Countermodels.fluctuation_transition_sum_does_not_supply_boltzmann_detailed_balance
  | spectralSumsNotZeroPointEnergy =>
      exact Countermodels.correct_spectral_sums_do_not_supply_the_zero_point_energy
  | zeroPointEnergyNotPlanckOccupation =>
      exact Countermodels.positive_zero_point_energy_does_not_supply_the_planck_occupation_term
  | planckOccupationNotZeroPointEnergy =>
      exact Countermodels.positive_planck_occupation_does_not_supply_the_zero_point_term
  | positiveResistanceNotQuantumNoiseSpectrum =>
      exact Countermodels.positive_resistance_does_not_supply_the_quantum_noise_spectrum
  | quantumNoiseNotClassicalNoise =>
      obtain ⟨formula, regime, notEquality⟩ := a_controlled_classical_approximation_is_not_an_exact_quantum_equality
      exact ⟨⟨formula, regime⟩, notEquality⟩
  | classicalRegimeNotExactEquipartition =>
      obtain ⟨formula, regime, notEquality⟩ :=
        the_computed_oscillator_energy_is_not_exactly_classical_in_the_comparison_regime
      exact ⟨⟨formula, regime⟩, notEquality⟩
  | positiveFrictionNotBrownianNoise =>
      exact Countermodels.positive_friction_does_not_supply_the_brownian_force_spectrum
  | lowFrequencyBrownianNoiseNotHighFrequencyWhiteNoise =>
      exact Countermodels.correct_low_frequency_brownian_noise_does_not_make_high_frequency_noise_white
  | brownianNoiseNotDipoleRadiationResistance =>
      exact Countermodels.brownian_force_noise_does_not_supply_electric_dipole_radiation_resistance
  | dipoleResistanceNotElectricFieldVariance =>
      exact Countermodels.dipole_radiation_resistance_does_not_supply_electric_field_variance
  | electricFieldVarianceNotIsotropicEnergyDensity =>
      exact Countermodels.electric_field_variance_does_not_supply_the_isotropic_energy_density
  | vacuumZeroPointNotPlanckDensity =>
      exact Countermodels.vacuum_zero_point_density_does_not_supply_the_planck_density
  | vacuumPlanckNotZeroPointDensity =>
      exact Countermodels.vacuum_planck_density_does_not_supply_the_zero_point_density
  | volumePressureNotDoubleWallPressure =>
      exact Countermodels.positive_volume_pressure_does_not_supply_the_doubled_wall_pressure
  | doubleWallPressureNotVelocityNode =>
      exact Countermodels.doubled_wall_pressure_does_not_supply_the_rigid_wall_velocity_node
  | wallVelocityNodeNotAdiabaticSound =>
      exact Countermodels.a_rigid_wall_velocity_node_does_not_supply_the_adiabatic_sound_formula
  | distinctSystemsNotInitialIsolation =>
      exact Countermodels.distinct_source_and_dissipative_systems_do_not_imply_initial_isolation
  | initialCoherenceNotLaterCoupling =>
      exact Countermodels.initial_source_coherence_does_not_supply_later_system_coupling
  | laterCouplingNotFluctuationBackreaction =>
      exact Countermodels.later_system_coupling_does_not_supply_equilibrium_fluctuation_backreaction
  | fluctuationBackreactionNotCoherenceLoss =>
      exact Countermodels.fluctuation_backreaction_does_not_by_itself_erase_source_coherence
  | coherenceLossNotEnergyTransferBalance =>
      exact Countermodels.loss_of_source_coherence_does_not_supply_the_energy_transfer_balance
  | transferredEnergyNotThermalRemainder =>
      exact Countermodels.transferred_source_energy_does_not_supply_a_positive_thermal_remainder
  | proposedIrreversibilityNotCompletedTheory =>
      exact Countermodels.a_proposed_future_irreversibility_program_is_not_a_completed_theory

theorem fidelity_certificate
    {T : CallenWeltonTypes}
    (context : SemanticContext T)
    (dissipation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeDissipation)
    (fluctuation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumFluctuation)
    (relation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedNoiseDissipation)
    (brownian : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brownianMotion)
    (vacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumRadiation)
    (acoustic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .acousticPressure)
    (interpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | perturbativeDissipation => exact dissipation
  | equilibriumFluctuation => exact fluctuation
  | generalizedNoiseDissipation => exact relation
  | brownianMotion => exact brownian
  | vacuumRadiation => exact vacuum
  | acousticPressure => exact acoustic
  | interpretationScope => exact interpretation

end Fidelity

end PhysicsLogic.Papers.CallenWelton1951
