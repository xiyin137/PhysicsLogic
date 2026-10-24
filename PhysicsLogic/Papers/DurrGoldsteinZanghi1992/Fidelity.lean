import PhysicsLogic.Papers.DurrGoldsteinZanghi1992.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for DurrGoldsteinZanghi1992

All original source claims preserve the guiding equation and continuity identity, equivariant |psi| squared equilibrium, typicality and subsystem conditional waves, independently required autonomous effective waves, one-world empirical-frequency bridge, deterministic histories, and absolute uncertainty with actual configurations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open PhysicsLogic.Logic

namespace Fidelity

open QuantumEquilibriumFramework.Countermodels
open SourceFormulaCountermodels

def guidedResultDependencySteps : List StepId :=
  [.deriveGuidedResult, .stateGuidedSetup, .supplyGuidanceCalculation]

def equivarianceSetupDependencySteps : List StepId :=
  [.deriveEquivarianceSetup, .deriveGuidedResult, .stateGuidedSetup,
   .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation]

def equivarianceResultDependencySteps : List StepId :=
  [.deriveEquivarianceResult, .deriveEquivarianceSetup, .deriveGuidedResult,
   .stateGuidedSetup, .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation]

def subsystemResultDependencySteps : List StepId :=
  [.deriveSubsystemResult, .stateSubsystemSetup, .supplySubsystemCalculation]

def conditionalResultDependencySteps : List StepId :=
  [.deriveConditionalResult, .deriveEquivarianceResult, .deriveEquivarianceSetup,
   .deriveGuidedResult, .stateGuidedSetup, .supplyGuidanceCalculation,
   .stateInitialDensityAgreement, .supplyEnsembleContinuityCalculation,
   .supplyWaveCurrentContinuityCalculation, .supplyCurrentVelocitySubstitutionCalculation,
   .supplyCommonContinuityCalculation, .supplyEquivarianceCalculation, .deriveSubsystemResult,
   .stateSubsystemSetup, .supplySubsystemCalculation, .stateUniversalMeasure,
   .supplyConditionalCalculation]

def equalTimeSetupDependencySteps : List StepId :=
  [.deriveEqualTimeSetup, .deriveConditionalResult, .deriveEquivarianceResult,
   .deriveEquivarianceSetup, .deriveGuidedResult, .stateGuidedSetup,
   .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .stateProductWave, .stateEmpiricalTests]

def equalTimeResultDependencySteps : List StepId :=
  [.deriveEqualTimeResult, .deriveEqualTimeSetup, .deriveConditionalResult,
   .deriveEquivarianceResult, .deriveEquivarianceSetup, .deriveGuidedResult,
   .stateGuidedSetup, .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .stateProductWave, .stateEmpiricalTests, .supplyIndependenceCalculation, .supplyWeakLaw,
   .supplyFrequencyCalculation]

def typicalityResultDependencySteps : List StepId :=
  [.deriveTypicalityResult, .deriveEqualTimeResult, .deriveEqualTimeSetup,
   .deriveConditionalResult, .deriveEquivarianceResult, .deriveEquivarianceSetup,
   .deriveGuidedResult, .stateGuidedSetup, .supplyGuidanceCalculation,
   .stateInitialDensityAgreement, .supplyEnsembleContinuityCalculation,
   .supplyWaveCurrentContinuityCalculation, .supplyCurrentVelocitySubstitutionCalculation,
   .supplyCommonContinuityCalculation, .supplyEquivarianceCalculation, .deriveSubsystemResult,
   .stateSubsystemSetup, .supplySubsystemCalculation, .stateUniversalMeasure,
   .supplyConditionalCalculation, .stateProductWave, .stateEmpiricalTests, .supplyIndependenceCalculation,
   .supplyWeakLaw, .supplyFrequencyCalculation, .stateTypicalitySetup,
   .supplyTypicalityCalculation, .stateTypicalityBridge]

def randomSetupDependencySteps : List StepId :=
  [.deriveRandomSetup, .deriveConditionalResult, .deriveEquivarianceResult,
   .deriveEquivarianceSetup, .deriveGuidedResult, .stateGuidedSetup,
   .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .stateRandomSelection]

def multitimeResultDependencySteps : List StepId :=
  [.deriveMultitimeResult, .deriveRandomSetup, .deriveConditionalResult,
   .deriveEquivarianceResult, .deriveEquivarianceSetup, .deriveGuidedResult,
   .stateGuidedSetup, .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .stateRandomSelection, .supplyRandomCalculation, .stateSelectedWave, .statePriorRecords,
   .supplyMultitimeCalculation]

def uncertaintyResultDependencySteps : List StepId :=
  [.deriveUncertaintyResult, .deriveConditionalResult, .deriveEquivarianceResult,
   .deriveEquivarianceSetup, .deriveGuidedResult, .stateGuidedSetup,
   .supplyGuidanceCalculation, .stateInitialDensityAgreement,
   .supplyEnsembleContinuityCalculation, .supplyWaveCurrentContinuityCalculation,
   .supplyCurrentVelocitySubstitutionCalculation, .supplyCommonContinuityCalculation,
   .supplyEquivarianceCalculation, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .stateInformationGrounding, .stateUncertaintyBridge, .stateActualConfiguration]

def qualifiedConclusionDependencySteps : List StepId :=
  [.assembleQualifiedConclusion, .deriveGuidedResult, .stateGuidedSetup,
   .supplyGuidanceCalculation, .deriveEquivarianceResult, .deriveEquivarianceSetup,
   .stateInitialDensityAgreement, .supplyEnsembleContinuityCalculation,
   .supplyWaveCurrentContinuityCalculation, .supplyCurrentVelocitySubstitutionCalculation,
   .supplyCommonContinuityCalculation, .supplyEquivarianceCalculation,
   .deriveConditionalResult, .deriveSubsystemResult, .stateSubsystemSetup,
   .supplySubsystemCalculation, .stateUniversalMeasure, .supplyConditionalCalculation,
   .deriveEqualTimeResult, .deriveEqualTimeSetup, .stateProductWave, .stateEmpiricalTests,
   .supplyIndependenceCalculation, .supplyWeakLaw, .supplyFrequencyCalculation,
   .deriveTypicalityResult, .stateTypicalitySetup, .supplyTypicalityCalculation,
   .stateTypicalityBridge, .deriveMultitimeResult, .deriveRandomSetup, .stateRandomSelection,
   .supplyRandomCalculation, .stateSelectedWave, .statePriorRecords,
   .supplyMultitimeCalculation, .deriveUncertaintyResult, .stateInformationGrounding,
   .stateUncertaintyBridge, .stateActualConfiguration, .stateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .guidedSetup, expectedSteps := [.stateGuidedSetup] },
   { claim := .guidanceCalculation, expectedSteps := [.supplyGuidanceCalculation] },
   { claim := .guidedResult, expectedSteps := guidedResultDependencySteps },
   { claim := .initialDensityAgreement, expectedSteps := [.stateInitialDensityAgreement] },
   { claim := .ensembleContinuityCalculation, expectedSteps := [.supplyEnsembleContinuityCalculation] },
   { claim := .waveCurrentCalculation, expectedSteps := [.supplyWaveCurrentContinuityCalculation] },
   { claim := .currentVelocitySubstitution, expectedSteps := [.supplyCurrentVelocitySubstitutionCalculation] },
   { claim := .commonContinuityCalculation, expectedSteps := [.supplyCommonContinuityCalculation] },
   { claim := .equivarianceSetup, expectedSteps := equivarianceSetupDependencySteps },
   { claim := .equivarianceCalculation, expectedSteps := [.supplyEquivarianceCalculation] },
   { claim := .equivarianceResult, expectedSteps := equivarianceResultDependencySteps },
   { claim := .subsystemSetup, expectedSteps := [.stateSubsystemSetup] },
   { claim := .subsystemCalculation, expectedSteps := [.supplySubsystemCalculation] },
   { claim := .subsystemResult, expectedSteps := subsystemResultDependencySteps },
   { claim := .universalMeasure, expectedSteps := [.stateUniversalMeasure] },
   { claim := .conditionalCalculation, expectedSteps := [.supplyConditionalCalculation] },
   { claim := .conditionalResult, expectedSteps := conditionalResultDependencySteps },
   { claim := .equalTimeSetup, expectedSteps := equalTimeSetupDependencySteps },
   { claim := .productWave, expectedSteps := [.stateProductWave] },
   { claim := .empiricalTests, expectedSteps := [.stateEmpiricalTests] },
   { claim := .independenceCalculation, expectedSteps := [.supplyIndependenceCalculation] },
   { claim := .weakLaw, expectedSteps := [.supplyWeakLaw] },
   { claim := .frequencyCalculation, expectedSteps := [.supplyFrequencyCalculation] },
   { claim := .equalTimeResult, expectedSteps := equalTimeResultDependencySteps },
   { claim := .typicalitySetup, expectedSteps := [.stateTypicalitySetup] },
   { claim := .typicalityCalculation, expectedSteps := [.supplyTypicalityCalculation] },
   { claim := .typicalityBridge, expectedSteps := [.stateTypicalityBridge] },
   { claim := .typicalityResult, expectedSteps := typicalityResultDependencySteps },
   { claim := .timeCollectionSetup, expectedSteps := [.stateTimeCollectionSetup] },
   { claim := .perTimeInputs, expectedSteps := [.supplyPerTimeInputs] },
   { claim := .timeCollectionResult,
     expectedSteps := [.deriveTimeCollectionResult, .stateTimeCollectionSetup, .supplyPerTimeInputs] },
   { claim := .randomSelection, expectedSteps := [.stateRandomSelection] },
   { claim := .randomSetup, expectedSteps := randomSetupDependencySteps },
   { claim := .randomCalculation, expectedSteps := [.supplyRandomCalculation] },
   { claim := .selectedWave, expectedSteps := [.stateSelectedWave] },
   { claim := .priorRecords, expectedSteps := [.statePriorRecords] },
   { claim := .multitimeCalculation, expectedSteps := [.supplyMultitimeCalculation] },
   { claim := .multitimeResult, expectedSteps := multitimeResultDependencySteps },
   { claim := .informationGrounding, expectedSteps := [.stateInformationGrounding] },
   { claim := .uncertaintyBridge, expectedSteps := [.stateUncertaintyBridge] },
   { claim := .actualConfiguration, expectedSteps := [.stateActualConfiguration] },
   { claim := .uncertaintyResult, expectedSteps := uncertaintyResultDependencySteps },
   { claim := .scope, expectedSteps := [.stateScope] },
   { claim := .qualifiedConclusion, expectedSteps := qualifiedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .guidedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .guidanceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .guidedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .initialDensityAgreement,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ensembleContinuityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .waveCurrentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .currentVelocitySubstitution,
     expectedStatuses := [.paperDerivation] },
   { claim := .commonContinuityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equivarianceSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equivarianceCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .equivarianceResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .subsystemSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .subsystemCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .subsystemResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .universalMeasure,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .conditionalCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .conditionalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .equalTimeSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .productWave,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .empiricalTests,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .independenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .weakLaw,
     expectedStatuses := [.importedResult] },
   { claim := .frequencyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equalTimeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .typicalitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .typicalityCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .typicalityBridge,
     expectedStatuses := [.logicalRule] },
   { claim := .typicalityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation, .logicalRule] },
   { claim := .randomSelection,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .timeCollectionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .perTimeInputs,
     expectedStatuses := [.importedResult] },
   { claim := .timeCollectionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .randomSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .randomCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .selectedWave,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .priorRecords,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .multitimeCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .multitimeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .informationGrounding,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .uncertaintyBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .actualConfiguration,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .uncertaintyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation, .interpretiveInference] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedConclusion,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation, .logicalRule, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .guidedDynamics, expectedRoutes := [] },
   { route := .densityEquivariance, expectedRoutes := [.guidedDynamics] },
   { route := .subsystemWave, expectedRoutes := [] },
   { route := .conditionalProbability, expectedRoutes := [.densityEquivariance, .subsystemWave] },
   { route := .equalTimeStatistics, expectedRoutes := [.conditionalProbability] },
   { route := .typicalSingleWorldStatistics, expectedRoutes := [.equalTimeStatistics] },
   { route := .commonMeasureTimeCollection, expectedRoutes := [] },
   { route := .randomSystemMultitime, expectedRoutes := [.conditionalProbability] },
   { route := .absoluteUncertainty, expectedRoutes := [.conditionalProbability] },
   { route := .paperScope, expectedRoutes := [.guidedDynamics, .densityEquivariance, .conditionalProbability, .equalTimeStatistics, .typicalSingleWorldStatistics, .randomSystemMultitime, .absoluteUncertainty] }]

inductive BoundaryId where
  | equivarianceNotNonequilibriumRelaxation
  | actualEquivarianceNotStationaryBornLaw
  | initialEquilibriumNotUntransportedLaterAgreement
  | sameInstantaneousBornLawNotSameGuidance
  | nontrivialCoarseRecordNotFullBornEquilibrium
  | conditionalWaveIdentityNotAutonomousEvolution
  | universalEquilibriumEnsembleNotSingleWorldFrequency
  | deterministicQuantumStatisticsNotOnticRandomness
  | absoluteUncertaintyNotAbsentConfiguration
  | zeroWaveNodeNotPhysicalGuidance
  | realGradientNotBohmianVelocity
  | wrongMassCoefficientNotGuidanceLaw
  | reversedCurrentNotBornGuidanceIdentity
  | linearAmplitudeNotBornDensity
  | currentContinuityNotGuidanceFluxSubstitution
  | alternativeEnvironmentNotActualConditionalWave
  | normalizedLinearWeightsNotBornProbabilities
  | overlappingBranchesNotEffectiveWaveSelection
  | sourceConditionalWaveNotAutonomousEvolution
  | nontrivialBornStatisticsNotMultipleActualConfigurations
  | conditionedAgreementNotUniversalSelection
  | individualTestBudgetsNotJointBudget
  | averagedFailureNotEveryConditionalFiber
  | differentReferenceNotBornProbeAgreement
  | emptySampleNotEmpiricalDomain
  | emptyTestFamilyNotNonvacuousAgreement
  | mostTimesAgreementNotAllTimesAgreement
  | changingTimeMeasureNotCommonZeroFailure
  | emptyTimeCollectionNotEmpiricalDomain
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .equivarianceNotNonequilibriumRelaxation =>
      PaperFidelity.Separates
        (GuidedGaussianOscillator.OscillatorDynamicsAt ∧
          (GuidedGaussianOscillator.model 0).NonvacuousBornEquivarianceAt 0 (Real.pi / 2) ∧
            ∀ time, (GuidedGaussianOscillator.model 1).CommonTransportAt 0 time)
        (∃ time, (GuidedGaussianOscillator.model 1).QuantumEquilibriumAt time)
  | .actualEquivarianceNotStationaryBornLaw =>
      PaperFidelity.Separates
        (GuidedGaussianOscillator.OscillatorDynamicsAt ∧
          (GuidedGaussianOscillator.model 0).NonvacuousBornEquivarianceAt 0 (Real.pi / 2))
        ((GuidedGaussianOscillator.model 0).StationaryBornLawBetween 0 (Real.pi / 2))
  | .initialEquilibriumNotUntransportedLaterAgreement =>
      PaperFidelity.Separates
        (GuidedGaussianOscillator.OscillatorDynamicsAt ∧
          GuidedGaussianOscillator.frozenEnsembleModel.NormalizedBornStateAt 0 ∧
            GuidedGaussianOscillator.frozenEnsembleModel.QuantumEquilibriumAt 0)
        (GuidedGaussianOscillator.frozenEnsembleModel.QuantumEquilibriumAt (Real.pi / 2))
  | .sameInstantaneousBornLawNotSameGuidance =>
      PaperFidelity.Separates
        (GuidedGaussianOscillator.OscillatorDynamicsAt ∧
          (GuidedGaussianOscillator.model 0).NormalizedBornStateAt 0 ∧
            PhysicsLogic.Framework.GuidedDensityTransport.bornMeasure MeasureTheory.volume
              (GuidedGaussianOscillator.conjugateWave 0) = (GuidedGaussianOscillator.model 0).bornLaw 0)
        (GuidedGaussianOscillator.guidanceVelocity 0 0 =
          2 * (deriv (GuidedGaussianOscillator.conjugateWave 0) 0 /
            GuidedGaussianOscillator.conjugateWave 0 0).im)
  | .nontrivialCoarseRecordNotFullBornEquilibrium =>
      PaperFidelity.Separates
        (GuidedGaussianOscillator.OscillatorDynamicsAt ∧
          (GuidedGaussianOscillator.model 1).CommonTransportAt 0 (Real.pi / 2) ∧
            ((GuidedGaussianOscillator.model 1).ensemble (Real.pi / 2)).map
              GuidedGaussianOscillator.coarseRecord =
                ((GuidedGaussianOscillator.model 1).bornLaw (Real.pi / 2)).map
                  GuidedGaussianOscillator.coarseRecord ∧
            ∃ event : Set Real, MeasurableSet event ∧
              0 < ((GuidedGaussianOscillator.model 1).bornLaw (Real.pi / 2)).map
                GuidedGaussianOscillator.coarseRecord event ∧
              ((GuidedGaussianOscillator.model 1).bornLaw (Real.pi / 2)).map
                GuidedGaussianOscillator.coarseRecord event < 1)
        ((GuidedGaussianOscillator.model 1).QuantumEquilibriumAt (Real.pi / 2))
  | .conditionalWaveIdentityNotAutonomousEvolution =>
      PaperFidelity.Separates
        (hasConditionalWaveIdentity conditionalWaveWithoutAutonomousEvolution)
        (hasAutonomousSubsystemEvolution conditionalWaveWithoutAutonomousEvolution)
  | .universalEquilibriumEnsembleNotSingleWorldFrequency =>
      PaperFidelity.Separates
        (hasUniversalEquilibriumDistribution universeDistributionWithoutSingleWorldFrequency)
        (hasSingleWorldEquilibriumFrequency universeDistributionWithoutSingleWorldFrequency)
  | .deterministicQuantumStatisticsNotOnticRandomness =>
      PaperFidelity.Separates
        (hasDeterminateGuidedHistory deterministicHistoryWithQuantumStatistics ∧ hasQuantumOutcomeStatistics deterministicHistoryWithQuantumStatistics)
        (hasOnticallyRandomHistory deterministicHistoryWithQuantumStatistics)
  | .absoluteUncertaintyNotAbsentConfiguration =>
      PaperFidelity.Separates
        (hasAbsoluteConfigurationUncertainty uncertainActualConfiguration)
        (¬hasActualConfiguration uncertainActualConfiguration)
  | .zeroWaveNodeNotPhysicalGuidance =>
      PaperFidelity.Separates
        (zeroAmplitudeNodeWithTotalizedVelocity.waveAmplitudeValue = 0 /\
          zeroAmplitudeNodeWithTotalizedVelocity.guidanceVelocityValue = 0)
        zeroAmplitudeNodeWithTotalizedVelocity.SourceFormulaAt
  | .realGradientNotBohmianVelocity =>
      PaperFidelity.Separates
        (realGradientMistakenForBohmianVelocity.waveGradientValue = 3 /\
          realGradientMistakenForBohmianVelocity.guidanceVelocityValue = 3)
        realGradientMistakenForBohmianVelocity.SourceFormulaAt
  | .wrongMassCoefficientNotGuidanceLaw =>
      PaperFidelity.Separates
        (wrongMassCoefficientGuidance.particleMassValue = 2 /\
          wrongMassCoefficientGuidance.guidanceVelocityValue = 4)
        wrongMassCoefficientGuidance.SourceFormulaAt
  | .reversedCurrentNotBornGuidanceIdentity =>
      PaperFidelity.Separates
        (wrongSignedSchrodingerCurrent.schrodingerCurrentValue = -4)
        wrongSignedSchrodingerCurrent.SourceFormulaAt
  | .linearAmplitudeNotBornDensity =>
      PaperFidelity.Separates
        (linearAmplitudeMistakenForBornDensity.waveAmplitudeValue = 2 /\
          linearAmplitudeMistakenForBornDensity.bornDensityValue = 2)
        linearAmplitudeMistakenForBornDensity.SourceFormulaAt
  | .currentContinuityNotGuidanceFluxSubstitution =>
      PaperFidelity.Separates
        currentContinuityWithoutFluxSubstitution.WaveCurrentContinuityFormulaAt
        currentContinuityWithoutFluxSubstitution.SourceFormulaAt
  | .alternativeEnvironmentNotActualConditionalWave =>
      PaperFidelity.Separates
        (otherEnvironmentMistakenForActualConditionalWave.actualEnvironmentValue = 0 /\
          otherEnvironmentMistakenForActualConditionalWave.conditionalAmplitudeValueAt 0 =
            5)
        otherEnvironmentMistakenForActualConditionalWave.SourceFormulaAt
  | .normalizedLinearWeightsNotBornProbabilities =>
      PaperFidelity.Separates
        (normalizedLinearAmplitudesMistakenForBornProbabilities.conditionalProbabilityValueAt
              0 +
            normalizedLinearAmplitudesMistakenForBornProbabilities.conditionalProbabilityValueAt
              1 = 1)
        normalizedLinearAmplitudesMistakenForBornProbabilities.SourceFormulaAt
  | .overlappingBranchesNotEffectiveWaveSelection =>
      PaperFidelity.Separates
        (overlappingEnvironmentBranchReadout.EffectiveBranchDecompositionFormulaAt /\
          overlappingEnvironmentBranchReadout.ConditionalWaveIdentityFormulaAt /\
            overlappingEnvironmentBranchReadout.BornNormalizationFormulaAt /\
              overlappingEnvironmentBranchReadout.ConditionalBornProbabilityFormulaAt)
        overlappingEnvironmentBranchReadout.SourceFormulaAt
  | .sourceConditionalWaveNotAutonomousEvolution =>
      PaperFidelity.Separates
        physicalConditionalWaveReadout.SourceFormulaAt
        physicalConditionalWaveReadout.AutonomousConditionalSchrodingerAt
  | .nontrivialBornStatisticsNotMultipleActualConfigurations =>
      PaperFidelity.Separates
        (physicalConditionalWaveReadout.SourceFormulaAt /\
          0 < physicalConditionalWaveReadout.conditionalProbabilityValueAt 0 /\
            0 < physicalConditionalWaveReadout.conditionalProbabilityValueAt 1 /\
              physicalConditionalWaveReadout.ActualSubsystemConfigurationAt 0)
        physicalConditionalWaveReadout.MultipleActualSubsystemConfigurationsAt
  | .conditionedAgreementNotUniversalSelection =>
      PaperFidelity.Separates
        (EmpiricalAgreementControls.data.ConditionalProductLaws ∧
          EmpiricalAgreementControls.data.NonvacuousConditionedAgreement ∧
            EmpiricalAgreementControls.data.AgreementDisintegration ∧
              EmpiricalAgreementControls.data.unconditionalFailure = 1 / 9 ∧
                EmpiricalAgreementControls.law {EmpiricalAgreementControls.embed true} = 1 / 9)
        (EmpiricalAgreementControls.data.AgreementAt () (EmpiricalAgreementControls.embed true))
  | .individualTestBudgetsNotJointBudget =>
      PaperFidelity.Separates
        (EmpiricalAgreementControls.FiniteTests.data.IndividualFailureBounds ∧
          EmpiricalAgreementControls.FiniteTests.data.JointFailureBounds ∧
            EmpiricalAgreementControls.FiniteTests.data.conditionalFailure () = 1)
        (EmpiricalAgreementControls.FiniteTests.data.conditionalFailure () ≤
          EmpiricalAgreementControls.FiniteTests.data.totalBudget)
  | .averagedFailureNotEveryConditionalFiber =>
      PaperFidelity.Separates
        (EmpiricalAgreementControls.RareEnvironment.data.ProbabilityDomain ∧
          EmpiricalAgreementControls.RareEnvironment.data.AgreementDisintegration ∧
            EmpiricalAgreementControls.RareEnvironment.data.unconditionalFailure = 1 / 100 ∧
              EmpiricalAgreementControls.RareEnvironment.law {true} = 1 / 100 ∧
                EmpiricalAgreementControls.RareEnvironment.data.admissibleEnvironment true ∧
                  EmpiricalAgreementControls.RareEnvironment.data.conditionalFailure true = 1)
        EmpiricalAgreementControls.RareEnvironment.data.JointFailureBounds
  | .differentReferenceNotBornProbeAgreement =>
      PaperFidelity.Separates
        (EmpiricalAgreementControls.data.ProbabilityDomain ∧
          EmpiricalAgreementControls.wrongReference.AgreementAt () (EmpiricalAgreementControls.embed true))
        (EmpiricalAgreementControls.data.AgreementAt () (EmpiricalAgreementControls.embed true))
  | .emptySampleNotEmpiricalDomain =>
      PaperFidelity.Separates
        (EmpiricalAgreementControls.noSample.ProbabilityDomain ∧
          EmpiricalAgreementControls.noSample.empiricalFrequency Set.univ
            (EmpiricalAgreementControls.embed false) = 0)
        EmpiricalAgreementControls.noSample.SamplingDomain
  | .emptyTestFamilyNotNonvacuousAgreement =>
      PaperFidelity.Separates
        ((∀ configuration, EmpiricalAgreementControls.noTest.AgreementAt () configuration) ∧
          MeasureTheory.IsProbabilityMeasure EmpiricalAgreementControls.noTest.initialLaw)
        EmpiricalAgreementControls.noTest.NonvacuousConditionedAgreement

  | .mostTimesAgreementNotAllTimesAgreement =>
      PaperFidelity.Separates
        (TimeAgreementControls.collection.Domain ∧
          TimeAgreementControls.collection.TimewiseFailureBounds ∧
          TimeAgreementControls.collection.MostTimesFailureBounds ∧
          (∀ configuration, TimeAgreementControls.collection.disagreementFraction configuration < 1 / 2))
        (∃ configuration, ∀ time,
          configuration ∉ TimeAgreementControls.collection.disagreementAt time)
  | .changingTimeMeasureNotCommonZeroFailure =>
      PaperFidelity.Separates
        ((∀ time, MeasureTheory.IsProbabilityMeasure (TimeAgreementControls.movingLaw time)) ∧
          (∀ time, TimeAgreementControls.movingLaw time
            (TimeAgreementControls.collection.disagreementAt time) = 0))
        (TimeAgreementControls.collection.initialLaw TimeAgreementControls.collection.anyDisagreement = 0)

  | .emptyTimeCollectionNotEmpiricalDomain =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure TimeAgreementControls.emptyCollection.initialLaw ∧
          TimeAgreementControls.emptyCollection.CommonInitialLaw ∧
          TimeAgreementControls.emptyCollection.disagreementFraction 0 = 0)
        TimeAgreementControls.emptyCollection.Domain

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | emptyTimeCollectionNotEmpiricalDomain =>
      have witness := TimeAgreementControls.empty_time_selection_does_not_realize_the_empirical_domain
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | mostTimesAgreementNotAllTimesAgreement =>
      have witness := TimeAgreementControls.most_times_agreement_does_not_supply_all_times_agreement
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1⟩, witness.2.2.2.2⟩
  | changingTimeMeasureNotCommonZeroFailure =>
      have witness := TimeAgreementControls.time_dependent_zero_failures_do_not_give_a_common_zero_failure
      refine ⟨⟨witness.1, witness.2.1⟩, ?_⟩
      rw [witness.2.2.1]
      exact one_ne_zero
  | conditionedAgreementNotUniversalSelection =>
      have model := EmpiricalAgreementControls.the_actual_product_law_realizes_nonvacuous_conditioned_agreement
      have witness := EmpiricalAgreementControls.high_measure_agreement_does_not_make_every_configuration_agree
      exact ⟨⟨model.1, model.2.1, model.2.2, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | individualTestBudgetsNotJointBudget =>
      have witness := EmpiricalAgreementControls.FiniteTests.the_joint_failure_is_one_not_the_individual_budget
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | averagedFailureNotEveryConditionalFiber =>
      have witness := EmpiricalAgreementControls.RareEnvironment.small_averaged_failure_does_not_control_every_admissible_environment
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1,
        witness.2.2.2.2.1, witness.2.2.2.2.2.1⟩, witness.2.2.2.2.2.2⟩
  | differentReferenceNotBornProbeAgreement =>
      have witness := EmpiricalAgreementControls.agreement_with_a_different_reference_is_not_born_probe_agreement
      exact ⟨⟨EmpiricalAgreementControls.the_conditional_and_initial_laws_are_actual_probabilities, witness.1⟩, witness.2⟩
  | emptySampleNotEmpiricalDomain =>
      have witness := EmpiricalAgreementControls.totalized_empty_sampling_does_not_realize_an_empirical_experiment
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | emptyTestFamilyNotNonvacuousAgreement =>
      have witness := EmpiricalAgreementControls.empty_tests_do_not_supply_nonvacuous_agreement
      exact ⟨⟨witness.1, inferInstance⟩, witness.2⟩
  | equivarianceNotNonequilibriumRelaxation =>
      refine ⟨⟨GuidedGaussianOscillator.the_same_wave_and_flow_realize_the_oscillator_dynamics,
        GuidedGaussianOscillator.the_coherent_wave_and_its_ensemble_realize_nonvacuous_equivariance,
        fun time => GuidedGaussianOscillator.both_actual_laws_follow_the_same_configuration_transport 1 0 time⟩, ?_⟩
      rintro ⟨time, equilibrium⟩
      exact (GuidedGaussianOscillator.the_displaced_ensemble_never_acquires_exact_born_equilibrium time).2 equilibrium
  | actualEquivarianceNotStationaryBornLaw =>
      have witness := GuidedGaussianOscillator.actual_equivariance_does_not_make_the_born_distribution_stationary
      exact ⟨⟨GuidedGaussianOscillator.the_same_wave_and_flow_realize_the_oscillator_dynamics,
        witness.1⟩, witness.2⟩
  | initialEquilibriumNotUntransportedLaterAgreement =>
      have witness := GuidedGaussianOscillator.initial_born_agreement_does_not_preserve_an_untransported_ensemble
      exact ⟨⟨GuidedGaussianOscillator.the_same_wave_and_flow_realize_the_oscillator_dynamics,
        witness.1, witness.2.1⟩, witness.2.2⟩
  | sameInstantaneousBornLawNotSameGuidance =>
      have witness := GuidedGaussianOscillator.the_same_instantaneous_born_law_does_not_determine_guidance
      exact ⟨⟨GuidedGaussianOscillator.the_same_wave_and_flow_realize_the_oscillator_dynamics,
        witness.1, witness.2.1⟩, witness.2.2⟩
  | nontrivialCoarseRecordNotFullBornEquilibrium =>
      have witness := GuidedGaussianOscillator.nontrivial_record_agreement_does_not_supply_full_born_equilibrium
        (Real.pi / 2)
      exact ⟨⟨GuidedGaussianOscillator.the_same_wave_and_flow_realize_the_oscillator_dynamics,
        witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | conditionalWaveIdentityNotAutonomousEvolution =>
      exact conditional_wave_identity_does_not_supply_autonomous_evolution
  | universalEquilibriumEnsembleNotSingleWorldFrequency =>
      exact ensemble_of_universes_does_not_supply_single_world_empirical_frequencies
  | deterministicQuantumStatisticsNotOnticRandomness =>
      have witness := deterministic_history_and_quantum_statistics_do_not_imply_ontic_randomness
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | absoluteUncertaintyNotAbsentConfiguration =>
      have witness := absolute_uncertainty_does_not_deny_actual_configuration
      exact ⟨witness.1, fun absent => absent witness.2⟩
  | zeroWaveNodeNotPhysicalGuidance =>
      have witness := zero_wave_node_does_not_define_a_physical_guidance_velocity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | realGradientNotBohmianVelocity =>
      have witness := real_amplitude_gradient_does_not_supply_bohmian_velocity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | wrongMassCoefficientNotGuidanceLaw =>
      have witness := wrong_mass_coefficient_does_not_supply_printed_guidance
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | reversedCurrentNotBornGuidanceIdentity =>
      exact reversing_only_the_current_breaks_born_guidance_identity
  | linearAmplitudeNotBornDensity =>
      have witness := linear_amplitude_is_not_born_density
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | currentContinuityNotGuidanceFluxSubstitution =>
      exact schrodinger_current_continuity_does_not_supply_guidance_flux_substitution
  | alternativeEnvironmentNotActualConditionalWave =>
      have witness := alternative_environment_wave_is_not_actual_conditional_wave
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | normalizedLinearWeightsNotBornProbabilities =>
      exact normalized_linear_weights_are_not_conditional_born_probabilities
  | overlappingBranchesNotEffectiveWaveSelection =>
      have witness :=
        overlapping_environment_branch_does_not_supply_effective_wave_selection
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1,
        witness.2.2.2.1⟩, witness.2.2.2.2⟩
  | sourceConditionalWaveNotAutonomousEvolution =>
      exact conditional_wave_source_does_not_supply_autonomous_schrodinger_evolution
  | nontrivialBornStatisticsNotMultipleActualConfigurations =>
      have witness :=
        nontrivial_born_probabilities_coexist_with_one_actual_configuration
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1,
        witness.2.2.2.1⟩, witness.2.2.2.2⟩

theorem fidelity_certificate
    {T : QuantumEquilibriumTypes}
    (context : SemanticContext T)
    (guidedDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .guidedDynamics)
    (densityEquivariance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityEquivariance)
    (subsystemWave : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .subsystemWave)
    (conditionalProbability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalProbability)
    (equalTimeStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equalTimeStatistics)
    (typicalSingleWorldStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typicalSingleWorldStatistics)
    (randomSystemMultitime : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .randomSystemMultitime)
    (commonMeasureTimeCollection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .commonMeasureTimeCollection)
    (absoluteUncertainty : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .absoluteUncertainty)
    (paperScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | guidedDynamics => exact guidedDynamics
  | densityEquivariance => exact densityEquivariance
  | subsystemWave => exact subsystemWave
  | conditionalProbability => exact conditionalProbability
  | equalTimeStatistics => exact equalTimeStatistics
  | typicalSingleWorldStatistics => exact typicalSingleWorldStatistics
  | commonMeasureTimeCollection => exact commonMeasureTimeCollection
  | randomSystemMultitime => exact randomSystemMultitime
  | absoluteUncertainty => exact absoluteUncertainty
  | paperScope => exact paperScope

end Fidelity

end PhysicsLogic.Papers.DurrGoldsteinZanghi1992
