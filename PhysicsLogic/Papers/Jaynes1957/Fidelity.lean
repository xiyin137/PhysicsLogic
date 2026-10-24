import PhysicsLogic.Papers.Jaynes1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Jaynes 1957

The ledgers distinguish maximum-entropy inference, the canonical ensemble,
macroscopic prediction, subjective information loss, and qualified
semiclassical rates. Countermodels prevent epistemic assignments from being
upgraded to objective chances, sharp predictions, dynamics, reliability, or a
completed quantum-bath calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jaynes1957

open PhysicsLogic.Logic

namespace Fidelity

def maximumEntropyDependencySteps : List StepId :=
  [.deriveMaximumEntropyResult, .stateMaximumEntropySetup,
    .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
    .deriveShannonEntropyFormula, .supplyOptimizationCalculation]

def canonicalDependencySteps : List StepId :=
  [.deriveCanonicalResult, .stateCanonicalSetup,
    .deriveMaximumEntropyResult, .stateMaximumEntropySetup,
    .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
    .deriveShannonEntropyFormula, .supplyOptimizationCalculation,
    .supplyCanonicalCalculation, .deriveCanonicalFormula,
    .retainCanonicalScope]

def macroscopicDependencySteps : List StepId :=
  [.deriveMacroscopicResult, .stateMacroscopicSetup,
    .deriveMaximumEntropyResult, .stateMaximumEntropySetup,
    .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
    .deriveShannonEntropyFormula, .supplyOptimizationCalculation,
    .assessBroadDistribution, .supplyUniformityBridge, .assessSharpFailure]

def informationLossDependencySteps : List StepId :=
  [.deriveLossResult, .stateUnitarySetup, .deriveDensityResult,
    .stateDensitySetup, .supplyDensityPrediction,
    .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
    .supplyUnitaryCalculation, .stateDiscardingSetup,
    .supplyHCalculation, .retainLossInterpretation]

def rateDependencySteps : List StepId :=
  [.deriveRateResult, .stateRateSetup, .deriveMarkovResult,
    .supplyHistoryDependence, .deriveGameResult, .stateGameSetup,
    .deriveLossResult, .stateUnitarySetup, .deriveDensityResult,
    .stateDensitySetup, .supplyDensityPrediction,
    .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
    .supplyUnitaryCalculation, .stateDiscardingSetup,
    .supplyHCalculation, .retainLossInterpretation, .retainTransferOrder,
    .stateMarkovSetup, .supplyMarkovCalculation,
    .supplySemiclassicalCalculation, .stateQuantumBathSetup,
    .deriveThermodynamicResult, .stateConjugacySetup,
    .deriveMaximumEntropyResult, .stateMaximumEntropySetup,
    .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
    .deriveShannonEntropyFormula, .supplyOptimizationCalculation,
    .supplyConjugacyCalculation, .stateThermometerSetup,
    .deriveCanonicalResult, .stateCanonicalSetup,
    .supplyCanonicalCalculation, .deriveCanonicalFormula,
    .retainCanonicalScope, .supplyFactorizationCalculation,
    .supplyEntropyDictionary, .supplyQuantumBathCalculation,
    .retainQuantumBathScope]

def completeProgramDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveMaximumEntropyResult,
    .stateMaximumEntropySetup, .stateMaximumEntropyConstraintFormula,
    .supplyShannonCalculation, .deriveShannonEntropyFormula,
    .supplyOptimizationCalculation, .deriveCanonicalResult,
    .stateCanonicalSetup, .supplyCanonicalCalculation,
    .deriveCanonicalFormula, .retainCanonicalScope,
    .deriveMacroscopicResult, .stateMacroscopicSetup,
    .assessBroadDistribution, .supplyUniformityBridge,
    .assessSharpFailure, .deriveThermodynamicResult,
    .stateConjugacySetup, .supplyConjugacyCalculation,
    .stateThermometerSetup, .supplyFactorizationCalculation,
    .supplyEntropyDictionary, .derivePolarizationResult,
    .statePolarizationSetup, .supplyPolarizationCalculation,
    .retainPolarizationScope, .deriveDensityResult, .stateDensitySetup,
    .supplyDensityPrediction, .calculateCandidateArrayProbability,
    .supplyOrthogonalEntropy, .deriveComplementarityResult,
    .stateComplementaritySetup, .supplyComplementarityArgument,
    .deriveQuantumResult, .stateQuantumSetup,
    .supplyQuantumCalculation, .deriveLossResult, .stateUnitarySetup,
    .supplyUnitaryCalculation, .stateDiscardingSetup,
    .supplyHCalculation, .retainLossInterpretation, .deriveGameResult,
    .stateGameSetup, .retainTransferOrder, .deriveStepResult,
    .stateStepSetup, .supplyStepCalculation, .retainStepScope,
    .deriveMarkovResult, .supplyHistoryDependence, .stateMarkovSetup,
    .supplyMarkovCalculation, .deriveDephasingResult,
    .stateDephasingSetup, .supplyDephasingCalculation,
    .supplyResetComparison, .deriveRateResult, .stateRateSetup,
    .supplySemiclassicalCalculation, .stateQuantumBathSetup,
    .supplyQuantumBathCalculation, .retainQuantumBathScope,
    .deriveReducedResult, .stateReducedSetup,
    .supplyReducedCalculation, .retainReducedScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .maxResult, expectedSteps := maximumEntropyDependencySteps },
   { claim := .canonicalResult, expectedSteps := canonicalDependencySteps },
   { claim := .macroResult, expectedSteps := macroscopicDependencySteps },
   { claim := .lossResult, expectedSteps := informationLossDependencySteps },
   { claim := .rateResult, expectedSteps := rateDependencySteps },
   { claim := .completeResult, expectedSteps := completeProgramDependencySteps },
   { claim := .markovResult,
     expectedSteps :=
       [.deriveMarkovResult, .supplyHistoryDependence, .deriveGameResult, .stateGameSetup,
        .deriveLossResult, .stateUnitarySetup, .deriveDensityResult, .stateDensitySetup,
        .supplyDensityPrediction, .calculateCandidateArrayProbability,
        .supplyOrthogonalEntropy, .supplyUnitaryCalculation, .stateDiscardingSetup,
        .supplyHCalculation, .retainLossInterpretation, .retainTransferOrder,
        .stateMarkovSetup, .supplyMarkovCalculation] },
   { claim := .quantumResult,
     expectedSteps :=
       [.deriveQuantumResult, .stateQuantumSetup, .deriveDensityResult, .stateDensitySetup,
        .supplyDensityPrediction, .calculateCandidateArrayProbability,
        .supplyOrthogonalEntropy, .supplyQuantumCalculation] },
   { claim := .gameResult,
     expectedSteps :=
       [.deriveGameResult, .stateGameSetup, .deriveLossResult, .stateUnitarySetup,
        .deriveDensityResult, .stateDensitySetup, .supplyDensityPrediction,
        .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
        .supplyUnitaryCalculation, .stateDiscardingSetup, .supplyHCalculation,
        .retainLossInterpretation, .retainTransferOrder] },
   { claim := .dephasingResult,
     expectedSteps :=
       [.deriveDephasingResult, .stateDephasingSetup, .deriveMarkovResult,
        .supplyHistoryDependence, .deriveGameResult, .stateGameSetup, .deriveLossResult,
        .stateUnitarySetup, .deriveDensityResult, .stateDensitySetup,
        .supplyDensityPrediction, .calculateCandidateArrayProbability,
        .supplyOrthogonalEntropy, .supplyUnitaryCalculation, .stateDiscardingSetup,
        .supplyHCalculation, .retainLossInterpretation, .retainTransferOrder,
        .stateMarkovSetup, .supplyMarkovCalculation, .supplyDephasingCalculation,
        .supplyResetComparison] },
   { claim := .reducedResult,
     expectedSteps :=
       [.deriveReducedResult, .stateReducedSetup, .deriveComplementarityResult,
        .stateComplementaritySetup, .deriveDensityResult, .stateDensitySetup,
        .supplyDensityPrediction, .calculateCandidateArrayProbability,
        .supplyOrthogonalEntropy, .supplyComplementarityArgument, .supplyReducedCalculation,
        .retainReducedScope] },
   { claim := .polarizationResult,
     expectedSteps :=
       [.derivePolarizationResult, .statePolarizationSetup, .deriveThermodynamicResult,
        .stateConjugacySetup, .deriveMaximumEntropyResult, .stateMaximumEntropySetup,
        .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
        .deriveShannonEntropyFormula, .supplyOptimizationCalculation,
        .supplyConjugacyCalculation, .stateThermometerSetup, .deriveCanonicalResult,
        .stateCanonicalSetup, .supplyCanonicalCalculation, .deriveCanonicalFormula,
        .retainCanonicalScope, .supplyFactorizationCalculation, .supplyEntropyDictionary,
        .supplyPolarizationCalculation, .retainPolarizationScope] },
   { claim := .stepResult,
     expectedSteps :=
       [.deriveStepResult, .stateStepSetup, .deriveLossResult, .stateUnitarySetup,
        .deriveDensityResult, .stateDensitySetup, .supplyDensityPrediction,
        .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
        .supplyUnitaryCalculation, .stateDiscardingSetup, .supplyHCalculation,
        .retainLossInterpretation, .supplyStepCalculation, .retainStepScope] },
   { claim := .thermodynamicResult,
     expectedSteps :=
       [.deriveThermodynamicResult, .stateConjugacySetup, .deriveMaximumEntropyResult,
        .stateMaximumEntropySetup, .stateMaximumEntropyConstraintFormula,
        .supplyShannonCalculation, .deriveShannonEntropyFormula,
        .supplyOptimizationCalculation, .supplyConjugacyCalculation, .stateThermometerSetup,
        .deriveCanonicalResult, .stateCanonicalSetup, .supplyCanonicalCalculation,
        .deriveCanonicalFormula, .retainCanonicalScope, .supplyFactorizationCalculation,
        .supplyEntropyDictionary] },
   { claim := .densityResult,
     expectedSteps :=
       [.deriveDensityResult, .stateDensitySetup, .supplyDensityPrediction,
        .calculateCandidateArrayProbability, .supplyOrthogonalEntropy] },
   { claim := .complementarityResult,
     expectedSteps :=
       [.deriveComplementarityResult, .stateComplementaritySetup, .deriveDensityResult,
        .stateDensitySetup, .supplyDensityPrediction, .calculateCandidateArrayProbability,
        .supplyOrthogonalEntropy, .supplyComplementarityArgument] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .maxResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .canonicalResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference] },
   { claim := .macroResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference] },
   { claim := .lossResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference] },
   { claim := .rateResult,
     expectedStatuses :=
       [.controlledApproximation, .physicalPrinciple, .paperDerivation,
         .importedResult, .interpretiveInference, .openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.openObligation, .paperDerivation, .physicalPrinciple,
         .importedResult, .interpretiveInference, .controlledApproximation] },
   { claim := .markovResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple, .importedResult,
        .interpretiveInference] },
   { claim := .quantumResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .gameResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .dephasingResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult,
        .interpretiveInference] },
   { claim := .reducedResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .polarizationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .stepResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .thermodynamicResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .densityResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .complementarityResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .maximumEntropyInference, expectedRoutes := [] },
   { route := .canonicalInference,
     expectedRoutes := [.maximumEntropyInference] },
   { route := .macroscopicPrediction,
     expectedRoutes := [.maximumEntropyInference] },
   { route := .thermodynamicDictionary,
     expectedRoutes := [.maximumEntropyInference, .canonicalInference] },
   { route := .rotationalPolarization,
     expectedRoutes := [.thermodynamicDictionary] },
   { route := .densityMatrixRepresentation, expectedRoutes := [] },
   { route := .statisticalComplementarity,
     expectedRoutes := [.densityMatrixRepresentation] },
   { route := .quantumMaximumEntropy,
     expectedRoutes := [.densityMatrixRepresentation] },
   { route := .informationLoss,
     expectedRoutes := [.densityMatrixRepresentation] },
   { route := .informationGame,
     expectedRoutes := [.informationLoss] },
   { route := .stepRelaxation,
     expectedRoutes := [.informationLoss] },
   { route := .markovApproximation,
     expectedRoutes := [.informationGame] },
   { route := .exactDephasing,
     expectedRoutes := [.markovApproximation] },
   { route := .perturbativeRates,
     expectedRoutes := [.markovApproximation, .thermodynamicDictionary] },
   { route := .reducedPrediction,
     expectedRoutes := [.statisticalComplementarity] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.maximumEntropyInference, .canonicalInference,
         .macroscopicPrediction, .thermodynamicDictionary,
         .rotationalPolarization, .densityMatrixRepresentation,
         .statisticalComplementarity, .quantumMaximumEntropy,
         .informationLoss, .informationGame, .stepRelaxation,
         .markovApproximation, .exactDephasing, .perturbativeRates,
         .reducedPrediction] }]

inductive BoundaryId where
  | namedMaximumEntropyNotPrintedConstraintFormulas
  | namedCanonicalExponentialNotCanonicalWeight
  | epistemicProbabilityNotObjectiveChance
  | maximumEntropyNotMacroscopicUniformity
  | maximumEntropyNotSharpPrediction
  | equilibriumInferenceNotTimeDependentDynamics
  | reducedMeanNotPredictionReliability
  | semiclassicalRateNotCompletedQuantumBath
  | factorizedPartitionNotCalibratedTemperature
  | canonicalWeightsNotThermalContact
  | energyOnlyTransferNotWeakCoupling
  | normalizedMarginalsNotJointIndependence
  | rotatingBathNotPrintedAngularConjugate
  | larmorComparisonNotMagneticMechanism
  | rotationalPolarizationNotSpinEnergyExchange
  | densityMatrixNotUniquePureStateArray
  | normalizedArrayNotPrintedDensityEntries
  | diagonalPredictionsNotQuantumCoherence
  | preservedSubsystemMeansNotPreservedCorrelations
  | unitaryEntropyConservationNotCoarseEntropyConservation
  | minimalArrayProbabilityNotMeasurementProbability
  | entropyBoundNotTemporalMonotonicity
  | approximateCompositionNotExactGroupLaw
  | symmetricSemiclassicalRatesNotFiniteTemperatureEquilibrium
  | instantaneousDensityNotTemporalCompleteness
deriving DecidableEq, Repr

open JaynesFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedMaximumEntropyNotPrintedConstraintFormulas =>
      PaperFidelity.Separates
        (Countermodels.MaximumEntropyFormulaReadout.HasNamedMaximumEntropySelection
          Countermodels.namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree)
        (Countermodels.MaximumEntropyFormulaReadout.RetainsEquationsTwoOneTwoAndThree
          Countermodels.namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree)
  | .namedCanonicalExponentialNotCanonicalWeight =>
      PaperFidelity.Separates
        (Countermodels.CanonicalWeightReadout.HasNamedCanonicalExponentialSelection
          Countermodels.namedCanonicalExponentialWithoutEquationTwoFour)
        (Countermodels.CanonicalWeightReadout.RetainsEquationTwoFourWeight
          Countermodels.namedCanonicalExponentialWithoutEquationTwoFour)
  | .epistemicProbabilityNotObjectiveChance =>
      PaperFidelity.Separates
        (Countermodels.ProbabilityRoleReadout.HasEpistemicAssignment
          Countermodels.epistemicAssignmentWithoutPhysicalTrials)
        (Countermodels.ProbabilityRoleReadout.HasObjectiveChanceEvidence
          Countermodels.epistemicAssignmentWithoutPhysicalTrials)
  | .maximumEntropyNotMacroscopicUniformity =>
      PaperFidelity.Separates
        (Countermodels.MacroscopicPredictionReadout.HasMaximumEntropySelection
          Countermodels.broadMaximumEntropyPrediction)
        (Countermodels.MacroscopicPredictionReadout.HasMacroscopicUniformity
          Countermodels.broadMaximumEntropyPrediction)
  | .maximumEntropyNotSharpPrediction =>
      PaperFidelity.Separates
        (Countermodels.MacroscopicPredictionReadout.HasMaximumEntropySelection
          Countermodels.broadMaximumEntropyPrediction)
        (Countermodels.MacroscopicPredictionReadout.HasSharpEmpiricalPrediction
          Countermodels.broadMaximumEntropyPrediction)
  | .equilibriumInferenceNotTimeDependentDynamics =>
      PaperFidelity.Separates
        (Countermodels.EquilibriumDynamicsReadout.HasCanonicalEquilibriumInference
          Countermodels.equilibriumWithoutResponseDynamics)
        (Countermodels.EquilibriumDynamicsReadout.HasTimeDependentDynamics
          Countermodels.equilibriumWithoutResponseDynamics)
  | .reducedMeanNotPredictionReliability =>
      PaperFidelity.Separates
        (Countermodels.ReducedReliabilityReadout.HasReducedMeanRecovery
          Countermodels.reducedMeanWithAmbiguousCorrelations)
        (Countermodels.ReducedReliabilityReadout.CanAssessReliabilityFromReducedState
          Countermodels.reducedMeanWithAmbiguousCorrelations)
  | .semiclassicalRateNotCompletedQuantumBath =>
      PaperFidelity.Separates
        (Countermodels.QuantumBathScopeReadout.HasCompleteSemiclassicalCalculation
          Countermodels.completedSemiclassicalWithoutQuantumBath)
        (Countermodels.QuantumBathScopeReadout.HasFullQuantumBathTreatment
          Countermodels.completedSemiclassicalWithoutQuantumBath)
  | .factorizedPartitionNotCalibratedTemperature =>
      PaperFidelity.Separates
        (ThermometerFactorizationReadout.HasPrintedPartitionFactorization
            Countermodels.factorizedPartitionWithoutCalibratedConjugate ∧
          ThermometerFactorizationReadout.HasPrintedProbabilityFactorization
            Countermodels.factorizedPartitionWithoutCalibratedConjugate)
        (ThermometerFactorizationReadout.HasPrintedTemperatureCalibration
          Countermodels.factorizedPartitionWithoutCalibratedConjugate)
  | .canonicalWeightsNotThermalContact =>
      PaperFidelity.Separates
        (ThermometerFactorizationReadout.HasPrintedPartitionFactorization
          Countermodels.factorizedWeightsWithNonEnergyTransfer)
        (ThermometerFactorizationReadout.HasPhysicalHeatBathDomain
          Countermodels.factorizedWeightsWithNonEnergyTransfer)
  | .energyOnlyTransferNotWeakCoupling =>
      PaperFidelity.Separates
        (ThermometerFactorizationReadout.nonEnergyTransferValue
            Countermodels.energyOnlyTransferWithStrongInteraction = 0 ∧
          ThermometerFactorizationReadout.HasPrintedPartitionFactorization
            Countermodels.energyOnlyTransferWithStrongInteraction)
        (ThermometerFactorizationReadout.HasPhysicalHeatBathDomain
          Countermodels.energyOnlyTransferWithStrongInteraction)
  | .normalizedMarginalsNotJointIndependence =>
      PaperFidelity.Separates
        (Countermodels.HasNormalizedSubsystemMarginals
          Countermodels.normalizedMarginalsWithoutJointFactorization)
        (ThermometerFactorizationReadout.HasPrintedProbabilityFactorization
          Countermodels.normalizedMarginalsWithoutJointFactorization)
  | .rotatingBathNotPrintedAngularConjugate =>
      PaperFidelity.Separates
        (RotationalPolarizationReadout.HasAngularMomentumBathDomain
          Countermodels.rotatingBathWithWrongAngularConjugate)
        (RotationalPolarizationReadout.HasPrintedAngularMomentumConjugate
          Countermodels.rotatingBathWithWrongAngularConjugate)
  | .larmorComparisonNotMagneticMechanism =>
      PaperFidelity.Separates
        (RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
          Countermodels.rotatingSpinWithoutAppliedMagneticField)
        (Countermodels.HasAppliedMagneticPolarizationMechanism
          Countermodels.rotatingSpinWithoutAppliedMagneticField)
  | .rotationalPolarizationNotSpinEnergyExchange =>
      PaperFidelity.Separates
        (RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
          Countermodels.rotatingSpinWithoutAppliedMagneticField)
        (Countermodels.HasNonzeroSpinEnergyExchange
          Countermodels.rotatingSpinWithoutAppliedMagneticField)
  | .densityMatrixNotUniquePureStateArray =>
      PaperFidelity.Separates
        (DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
          Countermodels.distinctNormalizedArraysWithIdenticalDensity)
        (Countermodels.ArraysHaveIdenticalFirstPureState
          Countermodels.distinctNormalizedArraysWithIdenticalDensity)
  | .normalizedArrayNotPrintedDensityEntries =>
      PaperFidelity.Separates
        (DensityArrayReadout.HasNormalizedPrimaryArray
          Countermodels.normalizedArrayWithWrongDensityDiagonal)
        (DensityArrayReadout.HasPrintedPrimaryDensityEntries
          Countermodels.normalizedArrayWithWrongDensityDiagonal)
  | .diagonalPredictionsNotQuantumCoherence =>
      PaperFidelity.Separates
        (Countermodels.HasIdenticalDiagonalObservablePredictions
          Countermodels.sameDiagonalPredictionsWithDifferentCoherences)
        (Countermodels.HasIdenticalDensityCoherences
          Countermodels.sameDiagonalPredictionsWithDifferentCoherences)
  | .preservedSubsystemMeansNotPreservedCorrelations =>
      PaperFidelity.Separates
        (CorrelationRemovalReadout.HasPrintedPartialTraceMarginals
            Countermodels.correlatedJointStateAndProductReplacement ∧
          CorrelationRemovalReadout.HasPrintedAdditiveMeanPreservation
            Countermodels.correlatedJointStateAndProductReplacement)
        (Countermodels.HasUnchangedJointCorrelation
          Countermodels.correlatedJointStateAndProductReplacement)
  | .unitaryEntropyConservationNotCoarseEntropyConservation =>
      PaperFidelity.Separates
        (CorrelationRemovalReadout.exactInitialEntropyValue
            Countermodels.correlatedJointStateAndProductReplacement =
          CorrelationRemovalReadout.exactFinalEntropyValue
            Countermodels.correlatedJointStateAndProductReplacement)
        (Countermodels.HasNoCoarseGrainedEntropyIncrease
          Countermodels.correlatedJointStateAndProductReplacement)
  | .minimalArrayProbabilityNotMeasurementProbability =>
      PaperFidelity.Separates
        (0 < Countermodels.testArrayWeight 1 ∧
          Countermodels.testArrayWeight 1 < 1 ∧
            0 < Countermodels.testMeasurementProbability 1 ∧
              Countermodels.testMeasurementProbability 1 < 1)
        (Countermodels.testArrayWeight 1 =
          Countermodels.testMeasurementProbability 1)
  | .entropyBoundNotTemporalMonotonicity =>
      PaperFidelity.Separates
        (∀ time,
          Countermodels.boundedEntropy .initial ≤
            Countermodels.boundedEntropy time)
        (Countermodels.boundedEntropy .middle ≤
          Countermodels.boundedEntropy .final)
  | .approximateCompositionNotExactGroupLaw =>
      PaperFidelity.Separates
        (Countermodels.CompositionReadout.HasApproximateComposition
          Countermodels.shortMemoryComposition)
        (Countermodels.CompositionReadout.HasExactGroupLaw
          Countermodels.shortMemoryComposition)
  | .symmetricSemiclassicalRatesNotFiniteTemperatureEquilibrium =>
      PaperFidelity.Separates
        (Countermodels.TwoLevelRateReadout.HasSymmetricSemiclassicalRates
          Countermodels.symmetricRatesAtNonzeroGap)
        (Countermodels.TwoLevelRateReadout.HasFiniteTemperatureDetailedBalance
          Countermodels.symmetricRatesAtNonzeroGap)
  | .instantaneousDensityNotTemporalCompleteness =>
      PaperFidelity.Separates
        (Countermodels.temporallyAmbiguous.InformationGameWitness
          ((1 : Real) / 2) 0)
        (Countermodels.temporallyAmbiguous.TemporallyCompleteAt
          ((1 : Real) / 2) 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedMaximumEntropyNotPrintedConstraintFormulas =>
      obtain ⟨named, _wrongNormalization, notFormula⟩ :=
        Countermodels.named_maximum_entropy_does_not_supply_equations_two_one_two_and_three
      exact ⟨named, notFormula⟩
  | namedCanonicalExponentialNotCanonicalWeight =>
      exact
        Countermodels.named_canonical_exponential_does_not_supply_equation_two_four_weight
  | epistemicProbabilityNotObjectiveChance =>
      obtain ⟨assignment, _value, _noTrials, notChance⟩ :=
        Countermodels.maximum_entropy_epistemic_probability_does_not_establish_objective_chance
      exact ⟨assignment, notChance⟩
  | maximumEntropyNotMacroscopicUniformity =>
      obtain ⟨maximum, _variance, _value, notUniform, _notSharp⟩ :=
        Countermodels.maximum_entropy_alone_does_not_supply_macroscopic_uniformity_or_sharp_prediction
      exact ⟨maximum, notUniform⟩
  | maximumEntropyNotSharpPrediction =>
      obtain ⟨maximum, _variance, _value, _notUniform, notSharp⟩ :=
        Countermodels.maximum_entropy_alone_does_not_supply_macroscopic_uniformity_or_sharp_prediction
      exact ⟨maximum, notSharp⟩
  | equilibriumInferenceNotTimeDependentDynamics =>
      obtain ⟨equilibrium, _residual, notDynamics⟩ :=
        Countermodels.equilibrium_inference_does_not_supply_time_dependent_dynamics
      exact ⟨equilibrium, notDynamics⟩
  | reducedMeanNotPredictionReliability =>
      obtain ⟨mean, _alternatives, _uncorrelated, _correlated,
        notReliable⟩ :=
          Countermodels.reduced_mean_recovery_does_not_supply_prediction_reliability
      exact ⟨mean, notReliable⟩
  | semiclassicalRateNotCompletedQuantumBath =>
      obtain ⟨semiclassical, _zeroOrder, notQuantum⟩ :=
        Countermodels.semiclassical_calculation_does_not_erase_deferred_quantum_bath_scope
      exact ⟨semiclassical, notQuantum⟩
  | factorizedPartitionNotCalibratedTemperature =>
      obtain ⟨partition, probabilities, _wrongConjugate, notCalibrated⟩ :=
        Countermodels.partition_factorization_does_not_identify_an_uncalibrated_conjugate_with_temperature
      exact ⟨⟨partition, probabilities⟩, notCalibrated⟩
  | canonicalWeightsNotThermalContact =>
      obtain ⟨weights, _nonEnergyTransfer, notThermalContact⟩ :=
        Countermodels.factorized_canonical_weights_do_not_supply_energy_only_thermal_contact
      exact ⟨weights, notThermalContact⟩
  | energyOnlyTransferNotWeakCoupling =>
      obtain ⟨energyOnly, weights, notWeakContact⟩ :=
        Countermodels.energy_only_transfer_does_not_supply_weak_thermal_contact
      exact ⟨⟨energyOnly, weights⟩, notWeakContact⟩
  | normalizedMarginalsNotJointIndependence =>
      obtain ⟨normalized, _correlatedJoint, notIndependent⟩ :=
        Countermodels.normalized_subsystem_probabilities_do_not_determine_independent_joint_probabilities
      exact ⟨normalized, notIndependent⟩
  | rotatingBathNotPrintedAngularConjugate =>
      obtain ⟨rotatingBath, _angularVelocity, notPrintedConjugate⟩ :=
        Countermodels.rotating_angular_momentum_bath_does_not_supply_the_printed_conjugate_formula
      exact ⟨rotatingBath, notPrintedConjugate⟩
  | larmorComparisonNotMagneticMechanism =>
      obtain ⟨polarization, _larmorFrequency, noMagneticMechanism⟩ :=
        Countermodels.larmor_equivalent_rotational_polarization_does_not_supply_a_magnetic_mechanism
      exact ⟨polarization, noMagneticMechanism⟩
  | rotationalPolarizationNotSpinEnergyExchange =>
      obtain ⟨polarization, _angularVelocity, noSpinEnergyExchange⟩ :=
        Countermodels.rotating_bath_polarization_does_not_require_spin_energy_exchange
      exact ⟨polarization, noSpinEnergyExchange⟩
  | densityMatrixNotUniquePureStateArray =>
      exact Countermodels.the_density_matrix_does_not_determine_its_pure_state_array
  | normalizedArrayNotPrintedDensityEntries =>
      obtain ⟨normalized, _wrongDiagonal, notPrintedDensity⟩ :=
        Countermodels.normalized_pure_states_do_not_supply_the_printed_density_matrix
      exact ⟨normalized, notPrintedDensity⟩
  | diagonalPredictionsNotQuantumCoherence =>
      obtain ⟨predictions, _offDiagonal, distinctCoherences⟩ :=
        Countermodels.diagonal_observable_predictions_do_not_determine_quantum_coherence
      exact ⟨predictions, distinctCoherences⟩
  | preservedSubsystemMeansNotPreservedCorrelations =>
      obtain ⟨marginals, means, changedCorrelations⟩ :=
        Countermodels.preserving_subsystem_predictions_does_not_preserve_joint_correlations
      exact ⟨⟨marginals, means⟩, changedCorrelations⟩
  | unitaryEntropyConservationNotCoarseEntropyConservation =>
      obtain ⟨conserved, _strictCoarseGrowth, coarseGrowth⟩ :=
        Countermodels.exact_unitary_entropy_conservation_does_not_prevent_coarse_grained_entropy_growth
      exact ⟨conserved, coarseGrowth⟩
  | minimalArrayProbabilityNotMeasurementProbability =>
      obtain ⟨_notEigenstate, positiveArray, arrayBelowOne,
        positiveMeasurement, measurementBelowOne, distinct⟩ :=
          Countermodels.non_eigenstate_array_weight_need_not_equal_measurement_probability
      exact
        ⟨⟨positiveArray, arrayBelowOne, positiveMeasurement,
          measurementBelowOne⟩, distinct⟩
  | entropyBoundNotTemporalMonotonicity =>
      obtain ⟨bounded, decrease⟩ :=
        Countermodels.entropy_can_stay_above_its_initial_value_without_being_monotone
      exact ⟨bounded, not_le_of_gt decrease⟩
  | approximateCompositionNotExactGroupLaw =>
      obtain ⟨approximate, _nonzeroResidual, notExact⟩ :=
        Countermodels.approximate_composition_does_not_establish_an_exact_group_law
      exact ⟨approximate, notExact⟩
  | symmetricSemiclassicalRatesNotFiniteTemperatureEquilibrium =>
      obtain ⟨symmetricRates, _nonzeroGap, notThermal⟩ :=
        Countermodels.symmetric_semiclassical_rates_do_not_establish_finite_temperature_equilibrium
      exact ⟨symmetricRates, notThermal⟩
  | instantaneousDensityNotTemporalCompleteness =>
      have witness :=
        Countermodels.same_density_and_perturbation_knowledge_need_not_fix_temporal_predictions
      exact
        ⟨witness,
          TemporalPredictionContext.information_game_witness_excludes_temporal_completeness
            Countermodels.temporallyAmbiguous ((1 : Real) / 2) 0 witness⟩

theorem fidelity_certificate
    {T : Jaynes1957Types}
    (context : SemanticContext T)
    (maximum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumEntropyInference)
    (canonical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalInference)
    (macroscopic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicPrediction)
    (thermodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicDictionary)
    (polarization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotationalPolarization)
    (density : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityMatrixRepresentation)
    (complementarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalComplementarity)
    (quantum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumMaximumEntropy)
    (loss : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationLoss)
    (game : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationGame)
    (relaxation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stepRelaxation)
    (markov : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .markovApproximation)
    (dephasing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactDephasing)
    (rates : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeRates)
    (reduced : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reducedPrediction)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | maximumEntropyInference => exact maximum
  | canonicalInference => exact canonical
  | macroscopicPrediction => exact macroscopic
  | thermodynamicDictionary => exact thermodynamics
  | rotationalPolarization => exact polarization
  | densityMatrixRepresentation => exact density
  | statisticalComplementarity => exact complementarity
  | quantumMaximumEntropy => exact quantum
  | informationLoss => exact loss
  | informationGame => exact game
  | stepRelaxation => exact relaxation
  | markovApproximation => exact markov
  | exactDephasing => exact dephasing
  | perturbativeRates => exact rates
  | reducedPrediction => exact reduced
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Jaynes1957
