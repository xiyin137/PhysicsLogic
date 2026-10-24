import PhysicsLogic.Papers.Ramsey1950.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Ramsey's 1950 Separated-Field Method

Single-velocity interference, magnetic specialization, beam averaging,
intermediate-interval interpolation, printed probability and width formulas,
observed discrepancies, precision claims, and proposed applications remain
separately qualified experimental or theoretical statements.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ramsey1950

open PhysicsLogic.Logic
open PhysicsLogic.Framework

namespace Fidelity

def separatedTransitionDependencySteps : List StepId :=
  [.deriveSeparatedResult, .stateSeparatedSetup,
    .supplySeparatedCalculation]

def magneticMomentDependencySteps : List StepId :=
  [.deriveMagneticResult] ++ separatedTransitionDependencySteps ++
    [.stateMagneticSetup, .supplyMagneticCalculation]

def freePhaseMechanismDependencySteps : List StepId :=
  [.deriveMechanismResult] ++ separatedTransitionDependencySteps ++
    [.stateAveragingSetup, .supplyMechanismCalculation]

def velocityAveragingDependencySteps : List StepId :=
  [.deriveBeamAverageResult] ++ freePhaseMechanismDependencySteps ++
    [.supplyBeamAverageCalculation]

def interpolationScopeDependencySteps : List StepId :=
  [.deriveInterpolationScope] ++ velocityAveragingDependencySteps ++
    [.supplyIntervalAssessment]

def printedLineShapeFormulaDependencySteps : List StepId :=
  [.deriveLineShapeFormula] ++ interpolationScopeDependencySteps ++
    [.supplyLineShapeCalculation]

def pulseAndWidthDependencySteps : List StepId :=
  [.deriveLineShapeResult] ++ interpolationScopeDependencySteps ++
    [.supplyLineShapeCalculation, .deriveLineShapeFormula, .importTorreyOptimization]

def empiricalComparisonDependencySteps : List StepId :=
  [.deriveEmpiricalResult] ++ pulseAndWidthDependencySteps ++
    [.stateEmpiricalSetup, .supplyEmpiricalCalculation]

def resonanceOffsetDependencySteps : List StepId :=
  [.deriveOffsetResult] ++ empiricalComparisonDependencySteps ++
    [.supplyOffsetAssessment]

def widthDiscrepancyDependencySteps : List StepId :=
  [.deriveDiscrepancyResult] ++ empiricalComparisonDependencySteps ++
    [.supplyDiscrepancyAssessment]

def precisionAssessmentDependencySteps : List StepId :=
  [.derivePrecisionResult] ++ pulseAndWidthDependencySteps ++
    [.deriveEmpiricalResult, .stateEmpiricalSetup,
      .supplyEmpiricalCalculation, .supplyPrecisionAssessment]

def spectroscopyApplicationDependencySteps : List StepId :=
  [.deriveApplicationResult] ++ separatedTransitionDependencySteps ++
    [.supplyApplicationAssessment]

def operationalAccessDependencySteps : List StepId :=
  [.deriveAccessResult, .stateAccessSetup]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.composeCompleteConclusion, .deriveMagneticResult,
    .deriveSeparatedResult, .stateSeparatedSetup,
    .supplySeparatedCalculation, .stateMagneticSetup,
    .supplyMagneticCalculation, .deriveOffsetResult,
    .deriveEmpiricalResult, .deriveLineShapeResult,
    .deriveInterpolationScope, .deriveBeamAverageResult,
    .deriveMechanismResult, .stateAveragingSetup,
    .supplyMechanismCalculation, .supplyBeamAverageCalculation,
    .supplyIntervalAssessment, .supplyLineShapeCalculation,
    .deriveLineShapeFormula, .importTorreyOptimization, .stateEmpiricalSetup,
    .supplyEmpiricalCalculation, .supplyOffsetAssessment,
    .deriveDiscrepancyResult, .supplyDiscrepancyAssessment,
    .derivePrecisionResult, .supplyPrecisionAssessment,
    .deriveApplicationResult, .supplyApplicationAssessment,
    .deriveAccessResult, .stateAccessSetup]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .separatedSetup,
     expectedSteps := [.stateSeparatedSetup] },
   { claim := .separatedCalculation,
     expectedSteps := [.supplySeparatedCalculation] },
   { claim := .separatedResult,
     expectedSteps := separatedTransitionDependencySteps },
   { claim := .magneticSetup, expectedSteps := [.stateMagneticSetup] },
   { claim := .magneticCalculation,
     expectedSteps := [.supplyMagneticCalculation] },
   { claim := .magneticResult,
     expectedSteps := magneticMomentDependencySteps },
   { claim := .averagingSetup,
     expectedSteps := [.stateAveragingSetup] },
   { claim := .mechanismCalculation,
     expectedSteps := [.supplyMechanismCalculation] },
   { claim := .mechanismResult,
     expectedSteps := freePhaseMechanismDependencySteps },
   { claim := .beamAverageCalculation,
     expectedSteps := [.supplyBeamAverageCalculation] },
   { claim := .beamAverageResult,
     expectedSteps := velocityAveragingDependencySteps },
   { claim := .intervalAssessment,
     expectedSteps := [.supplyIntervalAssessment] },
   { claim := .interpolationScopeResult,
     expectedSteps := interpolationScopeDependencySteps },
   { claim := .torreyOptimization,
     expectedSteps := [.importTorreyOptimization] },
   { claim := .lineShapeCalculation,
     expectedSteps := [.supplyLineShapeCalculation] },
   { claim := .lineShapeFormula,
     expectedSteps := printedLineShapeFormulaDependencySteps },
   { claim := .lineShapeResult,
     expectedSteps := pulseAndWidthDependencySteps },
   { claim := .empiricalSetup,
     expectedSteps := [.stateEmpiricalSetup] },
   { claim := .empiricalCalculation,
     expectedSteps := [.supplyEmpiricalCalculation] },
   { claim := .empiricalResult,
     expectedSteps := empiricalComparisonDependencySteps },
   { claim := .offsetAssessment,
     expectedSteps := [.supplyOffsetAssessment] },
   { claim := .offsetResult,
     expectedSteps := resonanceOffsetDependencySteps },
   { claim := .discrepancyAssessment,
     expectedSteps := [.supplyDiscrepancyAssessment] },
   { claim := .discrepancyResult,
     expectedSteps := widthDiscrepancyDependencySteps },
   { claim := .precisionAssessment,
     expectedSteps := [.supplyPrecisionAssessment] },
   { claim := .precisionResult,
     expectedSteps := precisionAssessmentDependencySteps },
   { claim := .applicationAssessment,
     expectedSteps := [.supplyApplicationAssessment] },
   { claim := .applicationResult,
     expectedSteps := spectroscopyApplicationDependencySteps },
   { claim := .accessSetup, expectedSteps := [.stateAccessSetup] },
   { claim := .accessResult,
     expectedSteps := operationalAccessDependencySteps },
   { claim := .completeConclusion,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def baseSeparatedStatuses : List JustificationStatus :=
  [.paperDerivation, .physicalPrinciple, .deferredCalculation]

def lineShapeStatuses : List JustificationStatus :=
  [.paperDerivation, .controlledApproximation, .physicalPrinciple,
    .deferredCalculation]

def optimizedLineShapeStatuses : List JustificationStatus :=
  lineShapeStatuses ++ [.importedResult]

def interpretiveLineShapeStatuses : List JustificationStatus :=
  [.interpretiveInference] ++ optimizedLineShapeStatuses

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .separatedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .separatedCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .separatedResult,
     expectedStatuses := baseSeparatedStatuses },
   { claim := .magneticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .magneticCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .magneticResult,
     expectedStatuses := baseSeparatedStatuses ++ [.importedResult] },
   { claim := .averagingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .mechanismCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .mechanismResult,
     expectedStatuses := baseSeparatedStatuses },
   { claim := .beamAverageCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .beamAverageResult,
     expectedStatuses := lineShapeStatuses },
   { claim := .intervalAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .interpolationScopeResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .torreyOptimization,
     expectedStatuses := [.importedResult] },
   { claim := .lineShapeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .lineShapeFormula,
     expectedStatuses := lineShapeStatuses },
   { claim := .lineShapeResult,
     expectedStatuses := optimizedLineShapeStatuses },
   { claim := .empiricalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .empiricalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .empiricalResult,
     expectedStatuses := optimizedLineShapeStatuses },
   { claim := .offsetAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .offsetResult,
     expectedStatuses := interpretiveLineShapeStatuses },
   { claim := .discrepancyAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .discrepancyResult,
     expectedStatuses := interpretiveLineShapeStatuses },
   { claim := .precisionAssessment,
     expectedStatuses := [.deferredCalculation] },
   { claim := .precisionResult,
     expectedStatuses := optimizedLineShapeStatuses },
   { claim := .applicationAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .applicationResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .accessSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .accessResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .completeConclusion,
     expectedStatuses := [.logicalRule, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .importedResult,
       .interpretiveInference, .controlledApproximation,
       .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .separatedTransition, expectedRoutes := [] },
   { route := .magneticMomentSpecialization,
     expectedRoutes := [.separatedTransition] },
   { route := .resonanceMechanism,
     expectedRoutes := [.separatedTransition] },
   { route := .velocityDistributionAverage,
     expectedRoutes := [.resonanceMechanism] },
   { route := .interpolationScope,
     expectedRoutes := [.velocityDistributionAverage] },
   { route := .pulseStrengthAndWidths,
     expectedRoutes := [.interpolationScope] },
   { route := .empiricalComparison,
     expectedRoutes := [.pulseStrengthAndWidths] },
   { route := .resonanceOffsetInterpretation,
     expectedRoutes := [.empiricalComparison] },
   { route := .discrepancyInterpretation,
     expectedRoutes := [.empiricalComparison] },
   { route := .fieldAveragingAndPrecision,
     expectedRoutes := [.pulseStrengthAndWidths, .empiricalComparison] },
   { route := .spectroscopyApplications,
     expectedRoutes := [.separatedTransition] },
   { route := .operationalAccess, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.magneticMomentSpecialization,
       .resonanceOffsetInterpretation, .discrepancyInterpretation,
       .fieldAveragingAndPrecision, .spectroscopyApplications,
       .operationalAccess] }]

open SeparatedFieldFramework.Countermodels
open MolecularBeamVelocityAverageReadout.Countermodels
open SourceFreeRegionProfile.Countermodels
open MolecularBeamVelocityAverageReadout SourceBeamParameters.Countermodels
open ResonanceLineShape ResonanceLineShape.Countermodels CoherentTwoState
open ConventionalBeamParameters.Countermodels
open WidthComparisonReadout.Countermodels

structure VelocityAveragingReadout where
  selectedVelocity : Real
  selectedTransitionProbability : Real
  exactResonanceDetuning : Real
  interferenceResidual : Real
  sampledVelocityCount : Nat
  averagedTransitionProbability : Real

def VelocityAveragingReadout.HasSelectedTransition
    (readout : VelocityAveragingReadout) : Prop :=
  0 < readout.selectedVelocity ∧
    0 ≤ readout.selectedTransitionProbability ∧
      readout.selectedTransitionProbability ≤ 1

def VelocityAveragingReadout.HasResonantReinforcement
    (readout : VelocityAveragingReadout) : Prop :=
  readout.HasSelectedTransition ∧
    readout.exactResonanceDetuning = 0 ∧
      readout.interferenceResidual = 0

def VelocityAveragingReadout.HasBeamAverage
    (readout : VelocityAveragingReadout) : Prop :=
  2 ≤ readout.sampledVelocityCount ∧
    0 ≤ readout.averagedTransitionProbability ∧
      readout.averagedTransitionProbability ≤ 1

def selectedVelocityWithoutBeamAverage : VelocityAveragingReadout where
  selectedVelocity := 1
  selectedTransitionProbability := 1
  exactResonanceDetuning := 0
  interferenceResidual := 0
  sampledVelocityCount := 1
  averagedTransitionProbability := 0

structure IntermediateIntervalReadout where
  nearResonanceResidual : Real
  farFromResonanceResidual : Real
  intermediateFrequencySampleCount : Nat
  optimizedPulseSampleCount : Nat

def IntermediateIntervalReadout.HasNearAndFarApproximations
    (readout : IntermediateIntervalReadout) : Prop :=
  readout.nearResonanceResidual = 0 ∧
    readout.farFromResonanceResidual = 0

def IntermediateIntervalReadout.HasIntermediateCalculation
    (readout : IntermediateIntervalReadout) : Prop :=
  0 < readout.intermediateFrequencySampleCount

def separatedAsymptoticsWithoutInterpolation :
    IntermediateIntervalReadout where
  nearResonanceResidual := 0
  farFromResonanceResidual := 0
  intermediateFrequencySampleCount := 0
  optimizedPulseSampleCount := 0

structure ExperimentalScopeReadout where
  calculatedWidth : Real
  observedWidth : Real
  observationCount : Nat
  establishedCauseCount : Nat
  resonanceOffsetEvidenceCount : Nat
  selectedExperimentGain : Nat
  independentApparatusCount : Nat
  noDriveSpectroscopyCount : Nat
  completedNeutronApplicationCount : Nat

def ExperimentalScopeReadout.HasCalculatedLineWidth
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.calculatedWidth

def ExperimentalScopeReadout.HasObservedLineWidth
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.observationCount ∧ 0 < readout.observedWidth

def ExperimentalScopeReadout.HasObservedBroadDiscrepancy
    (readout : ExperimentalScopeReadout) : Prop :=
  readout.HasObservedLineWidth ∧
    readout.calculatedWidth ≠ readout.observedWidth

def ExperimentalScopeReadout.HasEstablishedDiscrepancyCause
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.establishedCauseCount

def ExperimentalScopeReadout.HasEstablishedResonanceOffset
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.resonanceOffsetEvidenceCount

def ExperimentalScopeReadout.HasSingleTwentyfoldGain
    (readout : ExperimentalScopeReadout) : Prop :=
  readout.selectedExperimentGain = 20 ∧
    0 < readout.observationCount

def ExperimentalScopeReadout.HasUniversalTwentyfoldGain
    (readout : ExperimentalScopeReadout) : Prop :=
  readout.HasSingleTwentyfoldGain ∧
    2 ≤ readout.independentApparatusCount

def ExperimentalScopeReadout.HasNoDriveSpectroscopy
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.noDriveSpectroscopyCount

def ExperimentalScopeReadout.HasCompletedNeutronApplication
    (readout : ExperimentalScopeReadout) : Prop :=
  0 < readout.completedNeutronApplicationCount

def calculatedButUnobservedWidth : ExperimentalScopeReadout where
  calculatedWidth := 1
  observedWidth := 0
  observationCount := 0
  establishedCauseCount := 0
  resonanceOffsetEvidenceCount := 0
  selectedExperimentGain := 0
  independentApparatusCount := 0
  noDriveSpectroscopyCount := 0
  completedNeutronApplicationCount := 0

def unexplainedSelectedExperiment : ExperimentalScopeReadout where
  calculatedWidth := 1
  observedWidth := 2
  observationCount := 1
  establishedCauseCount := 0
  resonanceOffsetEvidenceCount := 0
  selectedExperimentGain := 20
  independentApparatusCount := 1
  noDriveSpectroscopyCount := 1
  completedNeutronApplicationCount := 0

inductive BoundaryId where
  | compatibleWidthDisplaysNotExactIdentity
  | broadWidthLabelNotNearAxisScale
  | coarseTableConsistencyNotDecimalRounding
  | smallAbsoluteErrorNotNormalizedAccuracy
  | meanSpeedNotInterferenceAverage
  | weakerFieldNotUniformNearRegime
  | longerTransitNotLargerTransition
  | weakAreaNotUniformSmallPhase
  | zeroDriveNotConditionedWeakLimit
  | narrowWidthErrorCannotBeIgnored
  | referenceWidthErrorCannotBeIgnored
  | nonstrictWidthMarginNotStrictNarrowing
  | positiveReferenceWidthNotResolvedErrorDenominator
  | sameFarTailsNotUniqueBackgroundWidth
  | positivePlateauNotResolvedSidePeak
  | equationTwentyOneNotFigureOneCaption
  | commonLengthNominalRatioNotExactlyPointSix
  | commonTotalLengthNotUnqualifiedNominalNarrowing
  | nearOptimalPulseNotExactOptimizer
  | sharperWeakerLineNotFixedThresholdSignal
  | quotedPulseAreaNotPhysicalCalibration
  | equalSelectedAreasNotSameSourceWidth
  | instantaneousConjugationNotSourceDynamics
  | sameMeanSplittingNotSameIndividualMeans
  | variableSpeedNotSpaceMeanWeighting
  | staticHamiltonianNotCommonEnergyBasis
  | transverseMeanNotMeanFringe
  | coherentReinforcementNotIncoherentProbabilitySum
  | driveFreeIntervalNotAbsentRelativePhase
  | namedTransitionProbabilityNotPrintedEquationTwelve
  | printedExpressionNotProbabilityWithoutNormalizedMixing
  | boundedVelocityProbabilitiesNotNormalizedBeamWeight
  | namedBeamAverageNotPositiveVelocitySupport
  | positiveSpeedOrderNotTotalizedIntegralOrder
  | selectedVelocityNotAllSpeedCoherentResponse
  | unweightedPhaseCancellationNotWeightedDephasing
  | coherentResonanceNotFarDephasedAverage
  | equationFifteenNotPrintedEquationEighteen
  | namedLineWidthNotPrintedEquationTwentyTwo
  | reportedTableWidthsNotExactTheoreticalEquality
  | closeNarrowAgreementNotReportedBroadWidth
  | tableColumnsNotOriginalApparatus
  | tableColumnsNotApparatusDependentWidthFormula
  | positiveCycleWidthsNotKilocycleTable
  | observedTwentyPercentNotTheoryNormalizedTwentyPercent
  | approximateTwentyfoldGainNotExactlyTwentyfold
  | selectedTransitTimeNotBeamDistributionVariation
  | selectedVelocityTransitionNotBeamAverage
  | resonanceReinforcementNotBeamAverage
  | singleVelocityFullCycleNotExactOrVelocityIndependent
  | nearAndFarApproximationsNotIntermediateCalculation
  | calculatedWidthNotObservedWidth
  | observedBroadDiscrepancyNotEstablishedCause
  | broadWidthDiscrepancyNotResonanceOffsetExplanation
  | singleTwentyfoldImprovementNotUniversalGain
  | noDriveSpectroscopyNotCompletedNeutronApplication
deriving DecidableEq, Repr

noncomputable def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .compatibleWidthDisplaysNotExactIdentity =>
      PaperFidelity.Separates
        (SourceWidthCoefficients.Countermodels.distinctRegionBeam.PhysicalParametersAt ∧
          ResonanceLineShape.CentralFWHMAt (compactBackground (129 / 100)) (129 / 100) ∧
          (SourceWidthCoefficients.centralComparison SourceWidthCoefficients.Countermodels.distinctRegionBeam
            (129 / 100) (1 / 100) (1 / 100)).ErrorsControlledAt)
        (SourceWidthCoefficients.figureTwo.centralWidth SourceWidthCoefficients.Countermodels.distinctRegionBeam =
          SourceWidthCoefficients.equationTwentyTwo.centralWidth SourceWidthCoefficients.Countermodels.distinctRegionBeam)
  | .broadWidthLabelNotNearAxisScale =>
      PaperFidelity.Separates
        (SourceWidthCoefficients.Countermodels.distinctRegionBeam.PhysicalParametersAt ∧
          SourceWidthCoefficients.figureTwo.broadWidth SourceWidthCoefficients.Countermodels.distinctRegionBeam = 56 / 5 ∧
          SourceWidthCoefficients.figureTwo.broad *
            SourceWidthCoefficients.Countermodels.distinctRegionBeam.mostProbableSpeed /
              SourceWidthCoefficients.Countermodels.distinctRegionBeam.freeRegionLength = 14 / 5)
        (SourceWidthCoefficients.figureTwo.broadWidth SourceWidthCoefficients.Countermodels.distinctRegionBeam =
          SourceWidthCoefficients.figureTwo.broad *
            SourceWidthCoefficients.Countermodels.distinctRegionBeam.mostProbableSpeed /
              SourceWidthCoefficients.Countermodels.distinctRegionBeam.freeRegionLength)
  | .coarseTableConsistencyNotDecimalRounding =>
      PaperFidelity.Separates
        (originalPotassiumTableReadout.HasOriginalApparatusAt ∧
          originalPotassiumTableReadout.HasTheoreticalTableColumnAt ∧
          originalPotassiumTableReadout.HasCoarseKilocycleConsistencyAt)
        originalPotassiumTableReadout.CentralEntryHasHundredthRoundingBoundAt
  | .smallAbsoluteErrorNotNormalizedAccuracy =>
      PaperFidelity.Separates
        (CentralFWHMAt (lorentzResponse (1 / 10000) 1) 2 ∧
          CentralFWHMAt (lorentzResponse (1 / 10000) 2) 4 ∧
          (∀ coordinate : Real,
            (0 ≤ lorentzResponse (1 / 10000) 1 coordinate ∧ lorentzResponse (1 / 10000) 1 coordinate ≤ 1) ∧
            (0 ≤ lorentzResponse (1 / 10000) 2 coordinate ∧ lorentzResponse (1 / 10000) 2 coordinate ≤ 1) ∧
            |lorentzResponse (1 / 10000) 1 coordinate - lorentzResponse (1 / 10000) 2 coordinate| ≤ 1 / 10000) ∧
          |lorentzResponse (1 / 10000) 1 1 / lorentzResponse (1 / 10000) 1 0 -
            lorentzResponse (1 / 10000) 2 1 / lorentzResponse (1 / 10000) 2 0| = 3 / 10)
        (|lorentzResponse (1 / 10000) 1 1 / lorentzResponse (1 / 10000) 1 0 -
            lorentzResponse (1 / 10000) 2 1 / lorentzResponse (1 / 10000) 2 0| ≤ 1 / 100)
  | .meanSpeedNotInterferenceAverage =>
      PaperFidelity.Separates
        (((1 : Real) + 3) / 2 = 2 ∧ twoSpeedFringe 0 = 1 ∧
          (∀ coordinate : Real, 0 ≤ twoSpeedFringe coordinate ∧ twoSpeedFringe coordinate ≤ 1) ∧
          twoSpeedFringe (3 / 2) = 0 ∧ fringeKernel (3 / 2) 2 = 1 / 2)
        (twoSpeedFringe (3 / 2) = fringeKernel (3 / 2) 2)
  | .weakerFieldNotUniformNearRegime =>
      PaperFidelity.Separates
        (detunedStrongBeam.PhysicalParametersAt ∧ detunedWeakBeam.PhysicalParametersAt ∧
          detunedStrongBeam.NearPulseRegimeAt (3 / 4) ∧
          detunedWeakBeam.interactionDetuning = detunedStrongBeam.interactionDetuning ∧
          detunedWeakBeam.freePhaseScale = detunedStrongBeam.freePhaseScale ∧
          detunedWeakBeam.oscillatingCoupling < detunedStrongBeam.oscillatingCoupling)
        (detunedWeakBeam.NearPulseRegimeAt (3 / 4))
  | .longerTransitNotLargerTransition =>
      PaperFidelity.Separates
        ((1 : Real) / 2 < 1 / 1 ∧ WeakPerturbationSelection.transitionProbability Real.pi 1 = 0 ∧
          WeakPerturbationSelection.transitionProbability Real.pi 2 = 1)
        (WeakPerturbationSelection.transitionProbability Real.pi 2 <
          WeakPerturbationSelection.transitionProbability Real.pi 1)
  | .weakAreaNotUniformSmallPhase =>
      PaperFidelity.Separates
        (0 < (1 : Real) ∧ MolecularBeamVelocityAverageReadout.sourceIntegral
          MolecularBeamVelocityAverageReadout.molecularBeamWeightAt = 1)
        (∀ speed : Real, 0 < speed -> (1 : Real) / speed ≤ Real.pi / 2)
  | .zeroDriveNotConditionedWeakLimit =>
      PaperFidelity.Separates
        (SourceBeamParameters.equationNineteenAverage 0 = 0 ∧
          MolecularBeamVelocityAverageReadout.sourceIntegral (WeakPerturbationSelection.selectedSpeedDensity 0) = 0 ∧
          MolecularBeamVelocityAverageReadout.sourceIntegral WeakPerturbationSelection.weakSelectedWeight = 1 ∧
          normalizedNearResponse 0 0 = 0 ∧ weakNormalizedProfile 0 = 1)
        (WeakPerturbationSelection.ConditioningAdmissibleAt 0)
  | .narrowWidthErrorCannotBeIgnored =>
      PaperFidelity.Separates
        (BoundedProfilesRealizeWidthsAt unresolvedNarrowError ∧ unresolvedNarrowError.ErrorsControlledAt ∧
          unresolvedNarrowError.referenceError < unresolvedNarrowError.nominalReference - unresolvedNarrowError.nominalNarrow)
        (unresolvedNarrowError.actualNarrow < unresolvedNarrowError.actualReference)
  | .referenceWidthErrorCannotBeIgnored =>
      PaperFidelity.Separates
        (BoundedProfilesRealizeWidthsAt unresolvedReferenceError ∧ unresolvedReferenceError.ErrorsControlledAt ∧
          unresolvedReferenceError.narrowError < unresolvedReferenceError.nominalReference - unresolvedReferenceError.nominalNarrow)
        (unresolvedReferenceError.actualNarrow < unresolvedReferenceError.actualReference)
  | .nonstrictWidthMarginNotStrictNarrowing =>
      PaperFidelity.Separates
        (BoundedProfilesRealizeWidthsAt touchingWidthIntervals ∧ touchingWidthIntervals.ErrorsControlledAt ∧
          touchingWidthIntervals.narrowError + touchingWidthIntervals.referenceError =
            touchingWidthIntervals.nominalReference - touchingWidthIntervals.nominalNarrow)
        (touchingWidthIntervals.actualNarrow < touchingWidthIntervals.actualReference)
  | .positiveReferenceWidthNotResolvedErrorDenominator =>
      PaperFidelity.Separates
        (BoundedProfilesRealizeWidthsAt unresolvedRatioDenominator ∧ unresolvedRatioDenominator.ErrorsControlledAt ∧
          0 < unresolvedRatioDenominator.actualReference ∧
          unresolvedRatioDenominator.referenceError = unresolvedRatioDenominator.nominalReference ∧
          unresolvedRatioDenominator.ratioErrorAllowance = 0)
        (|unresolvedRatioDenominator.actualNarrow / unresolvedRatioDenominator.actualReference -
            unresolvedRatioDenominator.nominalNarrow / unresolvedRatioDenominator.nominalReference| ≤
          unresolvedRatioDenominator.ratioErrorAllowance)
  | .sameFarTailsNotUniqueBackgroundWidth =>
      PaperFidelity.Separates
        ((Continuous (compactBackground 1) ∧ Continuous (compactBackground 2)) ∧
          (∀ coordinate : Real, (0 ≤ compactBackground 1 coordinate ∧ compactBackground 1 coordinate ≤ 1 / 2) ∧
            (0 ≤ compactBackground 2 coordinate ∧ compactBackground 2 coordinate ≤ 1 / 2)) ∧
          CentralFWHMAt (compactBackground 1) 1 ∧ CentralFWHMAt (compactBackground 2) 2 ∧
          (∀ coordinate : Real, 2 ≤ |coordinate| -> compactBackground 1 coordinate = compactBackground 2 coordinate))
        (CentralFWHMAt (compactBackground 1) 2)
  | .positivePlateauNotResolvedSidePeak =>
      PaperFidelity.Separates
        ((0 : Real) < (fun _ : Real => (1 : Real) / 2) 1 ∧
          ∀ coordinate : Real, (fun _ : Real => (1 : Real) / 2) coordinate ≤ (1 : Real) / 2)
        (StrictLocalPeakAt (fun _ : Real => (1 : Real) / 2) 1)
  | .equationTwentyOneNotFigureOneCaption =>
      PaperFidelity.Separates
        (captionReferenceBeam.PhysicalParametersAt ∧ captionThirdBeam.PhysicalParametersAt ∧
          equationTwentyOneBeam.PhysicalParametersAt ∧ captionReferenceBeam.pulseArea = (3 : Real) / 5 * Real.pi ∧
          captionThirdBeam.pulseArea = Real.pi / 5 ∧ equationTwentyOneBeam.pulseArea = 1 / 5)
        (captionThirdBeam.pulseArea = equationTwentyOneBeam.pulseArea)
  | .commonLengthNominalRatioNotExactlyPointSix =>
      PaperFidelity.Separates
        (unitLengthBeam.PhysicalAt ∧ ((16 : Real) / 25) / unitLengthBeam.nominalWidth = 40 / 67 ∧
          |((16 : Real) / 25) / unitLengthBeam.nominalWidth - 3 / 5| = 1 / 335)
        (((16 : Real) / 25) / unitLengthBeam.nominalWidth = 3 / 5)
  | .commonTotalLengthNotUnqualifiedNominalNarrowing =>
      PaperFidelity.Separates
        (fullMagnetWithLongPulses.PhysicalAt ∧
          fullMagnetWithLongPulses.beta = (6 : Real) / 5 * Real.pi ∧
          fullMagnetWithLongPulses.drivenLength = 1 + 2 * (1 / 2 : Real) ∧
          ((16 : Real) / 25) / fullMagnetWithLongPulses.nominalWidth = 80 / 67)
        ((16 : Real) / 25 < fullMagnetWithLongPulses.nominalWidth)
  | .nearOptimalPulseNotExactOptimizer =>
      PaperFidelity.Separates
        (NonvacuousCoherentTransitionAt (pulseMatrix 1 0 (Real.pi / 4)) lowerState
          ((pulseMatrix 1 0 (Real.pi / 4)).mulVec lowerState) (1 / 2) ∧
          NumericallyOptimalAt pulseResponse (Real.pi / 4) (1 / 2))
        (MaximizesNonnegativeAt pulseResponse (Real.pi / 4))
  | .sharperWeakerLineNotFixedThresholdSignal =>
      PaperFidelity.Separates
        (SharperButWeakerAt (lorentzResponse 1 1) (lorentzResponse (1 / 16) (1 / 2)) 2 1 ∧
          ∀ coordinate, 0 ≤ lorentzResponse (1 / 16) (1 / 2) coordinate ∧
            lorentzResponse (1 / 16) (1 / 2) coordinate ≤ 1)
        (1 / 8 ≤ lorentzResponse (1 / 16) (1 / 2) 0)
  | .quotedPulseAreaNotPhysicalCalibration =>
      PaperFidelity.Separates
        (uncalibratedSelectedPulse.beam.PhysicalParametersAt ∧
          uncalibratedSelectedPulse.reportedArea = 3 / 5 * Real.pi ∧
          uncalibratedSelectedPulse.beam.exactProbabilityAt 1 = 0)
        uncalibratedSelectedPulse.CalibratedAt
  | .equalSelectedAreasNotSameSourceWidth =>
      PaperFidelity.Separates
        (calibratedSlowerPulse.PhysicalParametersAt ∧ calibratedFasterPulse.PhysicalParametersAt ∧
          calibratedSlowerPulse.pulseArea = 3 / 5 * Real.pi ∧
          calibratedFasterPulse.pulseArea = 3 / 5 * Real.pi ∧
          calibratedSlowerPulse.exactAverage = calibratedFasterPulse.exactAverage)
        (SeparatedFieldFramework.equationTwentyTwoCentralHalfWidthValue
            calibratedSlowerPulse.mostProbableSpeed calibratedSlowerPulse.freeRegionLength =
          SeparatedFieldFramework.equationTwentyTwoCentralHalfWidthValue
            calibratedFasterPulse.mostProbableSpeed calibratedFasterPulse.freeRegionLength)
  | .instantaneousConjugationNotSourceDynamics =>
      PaperFidelity.Separates
        (SourceHamiltonianReadout.Countermodels.phaseOnlySource.linearPhaseFrame.NonvacuousFrameDynamicsAt
            (fun _ => SourceHamiltonianReadout.Countermodels.phaseOnlySource.rotatingAngularGenerator)
            SourceHamiltonianReadout.Countermodels.stationaryRotatingUpper ∧
          SourceHamiltonianReadout.Countermodels.phaseOnlySource.LaboratorySchrodingerAt
            SourceHamiltonianReadout.Countermodels.phaseOnlyLaboratoryHistory)
        (CoherentTwoState.SolvesTimeDependentSchrodingerAt
          (SourceHamiltonianReadout.Countermodels.phaseOnlySource.linearPhaseFrame.conjugatedGeneratorAt
            (fun _ => SourceHamiltonianReadout.Countermodels.phaseOnlySource.rotatingAngularGenerator))
          SourceHamiltonianReadout.Countermodels.phaseOnlyLaboratoryHistory)
  | .sameMeanSplittingNotSameIndividualMeans =>
      PaperFidelity.Separates
        (uniformComparisonProfile.SameMeanSplittingAt commonEnergyShiftProfile ∧
          ∀ drive speed sineMixing cosineMixing pulsePhase : Real, 0 < speed ->
            uniformComparisonProfile.coherentTransitionProbability
                drive speed sineMixing cosineMixing pulsePhase =
              commonEnergyShiftProfile.coherentTransitionProbability
                drive speed sineMixing cosineMixing pulsePhase)
        (uniformComparisonProfile.SameSpaceMeansAt commonEnergyShiftProfile)
  | .variableSpeedNotSpaceMeanWeighting =>
      PaperFidelity.Separates
        (unequalSpeedProfile.CommonEnergyBasisAt ∧
          (∀ segment ∈ unequalSpeedProfile.segments, 0 < segment.energy 1) ∧
          unequalSpeedProfile.variableSpeedTimeMean (fun segment => segment.energy 1) 1 = 3 / 2 ∧
          unequalSpeedProfile.spaceMeanEnergy 1 = 2)
        (unequalSpeedProfile.variableSpeedTimeMean (fun segment => segment.energy 1) 1 =
          unequalSpeedProfile.spaceMeanEnergy 1)
  | .staticHamiltonianNotCommonEnergyBasis =>
      PaperFidelity.Separates
        ((misalignedStaticSegment.angularGenerator.mulVec ![1, -1] =
            (misalignedStaticSegment.energy 0 : Complex) •
              (![1, -1] : CoherentTwoState.StateVector) ∧
          misalignedStaticSegment.angularGenerator.mulVec ![1, 1] =
            (misalignedStaticSegment.energy 1 : Complex) •
              (![1, 1] : CoherentTwoState.StateVector)) ∧
          (CoherentTwoState.rotatingGenerator 1 0 2).IsHermitian ∧
          CoherentTwoState.SolvesSchrodingerAt (CoherentTwoState.rotatingGenerator 1 0 2)
            (fun time => (CoherentTwoState.pulseMatrix 1 0 time).mulVec
              CoherentTwoState.lowerState) ∧
          CoherentTwoState.NonvacuousCoherentTransitionAt
            (CoherentTwoState.pulseMatrix 1 0 (Real.pi / 2)) CoherentTwoState.lowerState
            ((CoherentTwoState.pulseMatrix 1 0 (Real.pi / 2)).mulVec
              CoherentTwoState.lowerState) 1)
        misalignedStaticProfile.CommonEnergyBasisAt
  | .transverseMeanNotMeanFringe =>
      PaperFidelity.Separates
        ((onePathProfile (Real.pi / 2)).CommonEnergyBasisAt ∧
          (onePathProfile (3 * Real.pi / 2)).CommonEnergyBasisAt ∧
          ((onePathProfile (Real.pi / 2)).spaceMeanEnergy 1 +
            (onePathProfile (3 * Real.pi / 2)).spaceMeanEnergy 1) / 2 =
            (onePathProfile Real.pi).spaceMeanEnergy 1 ∧
          ((onePathProfile (Real.pi / 2)).coherentTransitionProbability
              Real.pi 1 1 0 (Real.pi / 4) +
            (onePathProfile (3 * Real.pi / 2)).coherentTransitionProbability
              Real.pi 1 1 0 (Real.pi / 4)) / 2 = 1 / 2 ∧
          (onePathProfile Real.pi).coherentTransitionProbability
            Real.pi 1 1 0 (Real.pi / 4) = 1)
        (((onePathProfile (Real.pi / 2)).coherentTransitionProbability
            Real.pi 1 1 0 (Real.pi / 4) +
          (onePathProfile (3 * Real.pi / 2)).coherentTransitionProbability
            Real.pi 1 1 0 (Real.pi / 4)) / 2 =
          (onePathProfile Real.pi).coherentTransitionProbability
            Real.pi 1 1 0 (Real.pi / 4))
  | .coherentReinforcementNotIncoherentProbabilitySum =>
      PaperFidelity.Separates
        (CoherentTwoState.NonvacuousCoherentTransitionAt
          (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) 0)
          CoherentTwoState.lowerState
          (CoherentPulseSequenceReadout.Countermodels.balancedSequence 0).afterSecondPulse 1)
        (CoherentTwoState.transitionProbability
            (CoherentPulseSequenceReadout.Countermodels.balancedSequence 0).afterSecondPulse =
          CoherentTwoState.Countermodels.incoherentDoublePulseProbability (1 / 2))
  | .driveFreeIntervalNotAbsentRelativePhase =>
      PaperFidelity.Separates
        (CoherentTwoState.NonvacuousCoherentTransitionAt
          (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) (Real.pi / 2))
          CoherentTwoState.lowerState
          (CoherentPulseSequenceReadout.Countermodels.balancedSequence
            (Real.pi / 2)).afterSecondPulse 0)
        (CoherentTwoState.transitionProbability
            (CoherentPulseSequenceReadout.Countermodels.balancedSequence
              (Real.pi / 2)).afterSecondPulse =
          CoherentTwoState.transitionProbability
            (CoherentPulseSequenceReadout.Countermodels.balancedSequence 0).afterSecondPulse)
  | .namedTransitionProbabilityNotPrintedEquationTwelve =>
      PaperFidelity.Separates
        (namedTransitionProbabilityWithoutEquationTwelve
          wrongNamedTransitionProbability)
        (wrongNamedTransitionProbability.transitionProbabilityValue =
          SeparatedFieldFramework.equationTwelveProbabilityValue
            wrongNamedTransitionProbability.sineMixingValue
            wrongNamedTransitionProbability.cosineMixingValue
            wrongNamedTransitionProbability.pulsePhaseValue
            wrongNamedTransitionProbability.freePhaseValue)
  | .printedExpressionNotProbabilityWithoutNormalizedMixing =>
      PaperFidelity.Separates
        (unnormalizedMixingWithSuperunitTransition.transitionProbabilityValue =
            SeparatedFieldFramework.equationTwelveProbabilityValue
              unnormalizedMixingWithSuperunitTransition.sineMixingValue
              unnormalizedMixingWithSuperunitTransition.cosineMixingValue
              unnormalizedMixingWithSuperunitTransition.pulsePhaseValue
              unnormalizedMixingWithSuperunitTransition.freePhaseValue ∧
          1 < unnormalizedMixingWithSuperunitTransition.transitionProbabilityValue)
        (unnormalizedMixingWithSuperunitTransition.sineMixingValue ^ 2 +
          unnormalizedMixingWithSuperunitTransition.cosineMixingValue ^ 2 = 1)
  | .boundedVelocityProbabilitiesNotNormalizedBeamWeight =>
      PaperFidelity.Separates
        (unnormalizedMolecularBeamAverage.PhysicalVelocityDomainAt ∧
          unnormalizedMolecularBeamAverage.VelocityResolvedProbabilitiesAt ∧
            unnormalizedMolecularBeamAverage.averagedTransitionProbabilityValue =
              unnormalizedMolecularBeamAverage.weightedIntegralValueAt
                (fun speed =>
                  MolecularBeamVelocityAverageReadout.molecularBeamWeightAt speed *
                    unnormalizedMolecularBeamAverage.velocityResolvedTransitionProbabilityAt
                      speed))
        unnormalizedMolecularBeamAverage.NormalizedMolecularBeamWeightAt
  | .namedBeamAverageNotPositiveVelocitySupport =>
      PaperFidelity.Separates
        ((0 ≤ namedAverageWithoutPositiveSelectedVelocity.selectedTransitionProbabilityValue ∧
            namedAverageWithoutPositiveSelectedVelocity.selectedTransitionProbabilityValue ≤ 1) ∧
          (0 ≤ namedAverageWithoutPositiveSelectedVelocity.averagedTransitionProbabilityValue ∧
            namedAverageWithoutPositiveSelectedVelocity.averagedTransitionProbabilityValue ≤ 1))
        namedAverageWithoutPositiveSelectedVelocity.PhysicalVelocityDomainAt
  | .positiveSpeedOrderNotTotalizedIntegralOrder =>
      PaperFidelity.Separates
        ((∀ y : Real, 0 < y -> Real.exp (-y) ≤ 1) ∧
          sourceIntegral (fun y => Real.exp (-y)) = 1 ∧
          sourceIntegral (fun _ => 1) = 0)
        (sourceIntegral (fun y => Real.exp (-y)) ≤ sourceIntegral (fun _ => 1))
  | .selectedVelocityNotAllSpeedCoherentResponse =>
      PaperFidelity.Separates
        ((resonantParameters (Real.pi / 2) 0).PhysicalParametersAt ∧
          (∀ y : Real, 0 < y -> (0 : Real) ≤ 1 ∧ (1 : Real) ≤ 1) ∧
          (resonantParameters (Real.pi / 2) 0).exactProbabilityAt 1 = 1)
        (∀ y : Real, 0 < y ->
          (resonantParameters (Real.pi / 2) 0).exactProbabilityAt y = 1)
  | .unweightedPhaseCancellationNotWeightedDephasing =>
      PaperFidelity.Separates
        (twoSpeedPhaseMixedParameters.PhysicalParametersAt ∧
          twoSpeedMean (fun y => Real.cos (2 * twoSpeedPhaseMixedParameters.freePhaseAt y)) = 0 ∧
          twoSpeedMean twoSpeedPhaseMixedParameters.cosineOscillatoryAt = 1 / 8 ∧
          twoSpeedMean twoSpeedPhaseMixedParameters.exactProbabilityAt -
            twoSpeedMean twoSpeedPhaseMixedParameters.farProbabilityAt = 1 / 8)
        (twoSpeedMean twoSpeedPhaseMixedParameters.exactProbabilityAt =
          twoSpeedMean twoSpeedPhaseMixedParameters.farProbabilityAt)
  | .coherentResonanceNotFarDephasedAverage =>
      PaperFidelity.Separates
        (resonantBeamWithoutDephasing.PhysicalParametersAt ∧
          resonantBeamWithoutDephasing.exactAverage = 2 * resonantBeamWithoutDephasing.farAverage ∧
          0 < resonantBeamWithoutDephasing.farAverage)
        (resonantBeamWithoutDephasing.exactAverage = resonantBeamWithoutDephasing.farAverage)
  | .equationFifteenNotPrintedEquationEighteen =>
      PaperFidelity.Separates
        (printedHarmonicCounterexample.PhysicalParametersAt ∧
          printedHarmonicCounterexample.farAverage =
            printedHarmonicCounterexample.derivedFarHarmonicValue)
        (printedHarmonicCounterexample.farAverage =
          printedHarmonicCounterexample.printedEquationEighteenValue)
  | .namedLineWidthNotPrintedEquationTwentyTwo =>
      PaperFidelity.Separates
        (namedLineWidthCalculationWithoutEquationTwentyTwo
          wrongNamedLineWidth)
        (wrongNamedLineWidth.centralHalfWidthValue =
          SeparatedFieldFramework.equationTwentyTwoCentralHalfWidthValue
            wrongNamedLineWidth.mostProbableSpeedValue
            wrongNamedLineWidth.separationLengthValue)
  | .reportedTableWidthsNotExactTheoreticalEquality =>
      PaperFidelity.Separates
        (originalPotassiumTableReadout.HasOriginalApparatusAt ∧
          originalPotassiumTableReadout.HasTheoreticalTableColumnAt ∧
            originalPotassiumTableReadout.HasCoarseKilocycleConsistencyAt)
        originalPotassiumTableReadout.HasExactTheoreticalWidthEqualitiesAt
  | .closeNarrowAgreementNotReportedBroadWidth =>
      PaperFidelity.Separates
        (narrowAgreementWithoutReportedBroadWidth.HasOriginalApparatusAt ∧
          narrowAgreementWithoutReportedBroadWidth.HasTheoreticalTableColumnAt ∧
            narrowAgreementWithoutReportedBroadWidth.HasCloseNarrowWidthAgreementAt)
        narrowAgreementWithoutReportedBroadWidth.HasObservedTableColumnAt
  | .tableColumnsNotOriginalApparatus =>
      PaperFidelity.Separates
        (originalColumnsWithWrongApparatus.HasTheoreticalTableColumnAt ∧
          originalColumnsWithWrongApparatus.HasObservedTableColumnAt)
        originalColumnsWithWrongApparatus.HasOriginalApparatusAt
  | .tableColumnsNotApparatusDependentWidthFormula =>
      PaperFidelity.Separates
        (originalColumnsWithWrongApparatus.HasTheoreticalTableColumnAt ∧
          originalColumnsWithWrongApparatus.HasObservedTableColumnAt)
        originalColumnsWithWrongApparatus.HasCoarseKilocycleConsistencyAt
  | .positiveCycleWidthsNotKilocycleTable =>
      PaperFidelity.Separates
        (cyclesMisidentifiedAsKilocycles.HasOriginalApparatusAt ∧
          cyclesMisidentifiedAsKilocycles.HasPositiveWidthsAt ∧
            cyclesMisidentifiedAsKilocycles.HasApproximateTwentyfoldNarrowingAt)
        cyclesMisidentifiedAsKilocycles.HasTheoreticalTableColumnAt
  | .observedTwentyPercentNotTheoryNormalizedTwentyPercent =>
      PaperFidelity.Separates
        (originalPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt ∧
          originalPotassiumTableReadout.HasTheoryNormalizedTwentyFivePercentDiscrepancyAt)
        originalPotassiumTableReadout.HasTheoryNormalizedTwentyPercentDiscrepancyAt
  | .approximateTwentyfoldGainNotExactlyTwentyfold =>
      PaperFidelity.Separates
        (originalPotassiumTableReadout.HasObservedTableColumnAt ∧
          originalPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt ∧
            originalPotassiumTableReadout.observedBroadKilocycles /
              originalPotassiumTableReadout.observedCentralKilocycles =
                (25 : Real))
        originalPotassiumTableReadout.HasExactlyTwentyfoldNarrowingAt
  | .selectedTransitTimeNotBeamDistributionVariation =>
      PaperFidelity.Separates
        (selectedVelocityTransitTimeEstablished
          selectedTransitTimeWithoutBeamVariation)
        (beamDistributionTransitVariationEstablished
          selectedTransitTimeWithoutBeamVariation)
  | .selectedVelocityTransitionNotBeamAverage =>
      PaperFidelity.Separates
        selectedVelocityWithoutBeamAverage.HasSelectedTransition
        selectedVelocityWithoutBeamAverage.HasBeamAverage
  | .resonanceReinforcementNotBeamAverage =>
      PaperFidelity.Separates
        selectedVelocityWithoutBeamAverage.HasResonantReinforcement
        selectedVelocityWithoutBeamAverage.HasBeamAverage
  | .singleVelocityFullCycleNotExactOrVelocityIndependent =>
      PaperFidelity.Separates
        offResonantSingleVelocityFullCycle.HasSelectedFullCycleAliasAt
        (offResonantSingleVelocityFullCycle.HasExactFrequencyResonanceAt ∨
          FreeEvolutionPhaseAliasReadout.HasVelocityIndependentFullCycleAliasAt
            offResonantSingleVelocityFullCycle)
  | .nearAndFarApproximationsNotIntermediateCalculation =>
      PaperFidelity.Separates
        separatedAsymptoticsWithoutInterpolation.HasNearAndFarApproximations
        separatedAsymptoticsWithoutInterpolation.HasIntermediateCalculation
  | .calculatedWidthNotObservedWidth =>
      PaperFidelity.Separates
        calculatedButUnobservedWidth.HasCalculatedLineWidth
        calculatedButUnobservedWidth.HasObservedLineWidth
  | .observedBroadDiscrepancyNotEstablishedCause =>
      PaperFidelity.Separates
        unexplainedSelectedExperiment.HasObservedBroadDiscrepancy
        unexplainedSelectedExperiment.HasEstablishedDiscrepancyCause
  | .broadWidthDiscrepancyNotResonanceOffsetExplanation =>
      PaperFidelity.Separates
        unexplainedSelectedExperiment.HasObservedBroadDiscrepancy
        unexplainedSelectedExperiment.HasEstablishedResonanceOffset
  | .singleTwentyfoldImprovementNotUniversalGain =>
      PaperFidelity.Separates
        unexplainedSelectedExperiment.HasSingleTwentyfoldGain
        unexplainedSelectedExperiment.HasUniversalTwentyfoldGain
  | .noDriveSpectroscopyNotCompletedNeutronApplication =>
      PaperFidelity.Separates
        unexplainedSelectedExperiment.HasNoDriveSpectroscopy
        unexplainedSelectedExperiment.HasCompletedNeutronApplication

set_option maxRecDepth 300000 in
set_option maxHeartbeats 44000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | compatibleWidthDisplaysNotExactIdentity =>
      have physical := SourceWidthCoefficients.Countermodels.physical_display_values_do_not_identify_the_two_near_labels.1
      obtain ⟨profile, errors, rejected⟩ :=
        SourceWidthCoefficients.Countermodels.a_bounded_profile_can_fit_both_nominal_displays_without_identifying_them
      exact ⟨⟨physical, profile, errors⟩, rejected⟩
  | broadWidthLabelNotNearAxisScale =>
      obtain ⟨physical, broad, near, rejected⟩ :=
        SourceWidthCoefficients.Countermodels.the_broad_label_does_not_use_the_near_axis_scale
      exact ⟨⟨physical, broad, near⟩, rejected⟩
  | coarseTableConsistencyNotDecimalRounding =>
      obtain ⟨apparatus, reported, coarse, rejected⟩ :=
        the_original_table_coarse_bound_does_not_certify_decimal_rounding
      exact ⟨⟨apparatus, reported, coarse⟩, rejected⟩
  | smallAbsoluteErrorNotNormalizedAccuracy =>
      obtain ⟨first, second, bounds, error⟩ :=
        small_absolute_error_can_keep_a_large_normalized_error_and_distinct_widths (1 / 10000)
          (by norm_num) (by norm_num)
      exact ⟨⟨first, second, bounds, error⟩, by rw [error]; norm_num⟩
  | meanSpeedNotInterferenceAverage =>
      obtain ⟨mean, center, bounded, averaged, atMean, rejected⟩ :=
        the_mean_speed_does_not_determine_the_averaged_interference
      exact ⟨⟨mean, center, bounded, averaged, atMean⟩, rejected⟩
  | weakerFieldNotUniformNearRegime =>
      obtain ⟨strong, weak, near, detuning, phase, coupling, rejected⟩ :=
        weakening_the_same_detuned_beam_can_leave_the_near_regime
      exact ⟨⟨strong, weak, near, detuning, phase, coupling⟩, rejected⟩
  | longerTransitNotLargerTransition =>
      obtain ⟨transit, slow, fast, rejected⟩ :=
        WeakPerturbationSelection.Countermodels.longer_transit_alone_does_not_order_coherent_transition_probabilities
      exact ⟨⟨transit, slow, fast⟩, rejected⟩
  | weakAreaNotUniformSmallPhase =>
      refine ⟨⟨by norm_num, MolecularBeamVelocityAverageReadout.beam_weight_has_integral_one⟩, ?_⟩
      intro uniform
      obtain ⟨speed, positive, _weight, rejected⟩ :=
        WeakPerturbationSelection.Countermodels.no_positive_area_makes_every_supported_speed_a_small_phase 1 (by norm_num)
      exact rejected (uniform speed positive)
  | zeroDriveNotConditionedWeakLimit =>
      obtain ⟨zero, rejected, mass, limit⟩ :=
        WeakPerturbationSelection.Countermodels.zero_drive_is_not_the_normalized_weak_field_limit
      have profile := zero_drive_normalized_fringe_is_not_the_weak_profile
      exact ⟨⟨zero, mass, limit, profile.1, profile.2.1⟩, rejected⟩
  | narrowWidthErrorCannotBeIgnored =>
      obtain ⟨profiles, errors, partialMargin, rejected⟩ := ignoring_the_narrow_width_error_can_reverse_the_comparison
      exact ⟨⟨profiles, errors, partialMargin⟩, rejected⟩
  | referenceWidthErrorCannotBeIgnored =>
      obtain ⟨profiles, errors, partialMargin, rejected⟩ := ignoring_the_reference_width_error_can_reverse_the_comparison
      exact ⟨⟨profiles, errors, partialMargin⟩, rejected⟩
  | nonstrictWidthMarginNotStrictNarrowing =>
      obtain ⟨profiles, errors, touching, rejected⟩ := a_nonstrict_gap_budget_does_not_establish_strict_narrowing
      exact ⟨⟨profiles, errors, touching⟩, rejected⟩
  | positiveReferenceWidthNotResolvedErrorDenominator =>
      obtain ⟨profiles, errors, positive, unresolved, zero, rejected⟩ :=
        a_positive_reference_width_does_not_resolve_the_error_denominator
      exact ⟨⟨profiles, errors, positive, unresolved, zero⟩, rejected⟩
  | sameFarTailsNotUniqueBackgroundWidth =>
      obtain ⟨continuous, probabilities, first, second, tails, distinct⟩ :=
        identical_far_tails_do_not_determine_the_completed_background_width
      exact ⟨⟨continuous, probabilities, first, second, tails⟩, distinct⟩
  | positivePlateauNotResolvedSidePeak =>
      obtain ⟨positive, maximal, notPeak⟩ := a_positive_flat_response_is_not_a_resolved_side_peak
      exact ⟨⟨positive, maximal⟩, notPeak⟩
  | equationTwentyOneNotFigureOneCaption =>
      obtain ⟨reference, caption, literal, referenceArea, captionArea, literalArea, distinct⟩ :=
        literal_equation_and_caption_prescriptions_have_distinct_physical_areas
      exact ⟨⟨reference, caption, literal, referenceArea, captionArea, literalArea⟩, distinct⟩
  | commonLengthNominalRatioNotExactlyPointSix =>
      obtain ⟨physical, ratio, error, inexact⟩ := the_printed_common_length_ratio_is_not_exactly_point_six
      exact ⟨⟨physical, ratio, error⟩, inexact⟩
  | commonTotalLengthNotUnqualifiedNominalNarrowing =>
      obtain ⟨physical, tuned, sameLength, ratio, notNarrower⟩ := common_total_length_does_not_control_nominal_width_ratio
      exact ⟨⟨physical, tuned, sameLength, ratio⟩, notNarrower⟩
  | nearOptimalPulseNotExactOptimizer =>
      obtain ⟨coherent, approximate, notExact⟩ :=
        a_near_optimal_coherent_pulse_need_not_be_an_exact_maximum
      exact ⟨⟨coherent, approximate⟩, notExact⟩
  | sharperWeakerLineNotFixedThresholdSignal =>
      obtain ⟨shape, probabilities, insufficient⟩ :=
        a_sharper_weaker_probability_curve_can_fall_below_a_fixed_signal_threshold
      exact ⟨⟨shape, probabilities⟩, insufficient⟩
  | quotedPulseAreaNotPhysicalCalibration =>
      obtain ⟨physical, quoted, actual, uncalibrated⟩ :=
        quoting_the_selected_area_does_not_calibrate_the_actual_pulse
      exact ⟨⟨physical, quoted, actual⟩, uncalibrated⟩
  | equalSelectedAreasNotSameSourceWidth =>
      obtain ⟨slower, faster, firstArea, secondArea, sameResponse, differentWidth⟩ :=
        equal_selected_areas_do_not_determine_the_source_width_scale
      exact ⟨⟨slower, faster, firstArea, secondArea, sameResponse⟩, differentWidth⟩
  | instantaneousConjugationNotSourceDynamics =>
      exact SourceHamiltonianReadout.Countermodels.instantaneous_conjugation_does_not_transport_source_dynamics
  | sameMeanSplittingNotSameIndividualMeans =>
      exact ⟨⟨common_energy_shift_preserves_splitting_but_not_both_means.1,
        common_energy_shift_preserves_the_entire_fringe⟩,
        common_energy_shift_preserves_splitting_but_not_both_means.2⟩
  | variableSpeedNotSpaceMeanWeighting =>
      obtain ⟨basis, positive, timeMean, spaceMean, different⟩ :=
        variable_speed_changes_time_mean_even_with_common_energy_basis
      exact ⟨⟨basis, positive, timeMean, spaceMean⟩, different⟩
  | staticHamiltonianNotCommonEnergyBasis =>
      obtain ⟨hermitian, evolution, transition, noBasis⟩ :=
        a_static_hamiltonian_need_not_preserve_the_source_energy_basis
      exact ⟨⟨misaligned_static_segment_has_its_declared_energy_spectrum,
        hermitian, evolution, transition⟩, noBasis⟩
  | transverseMeanNotMeanFringe =>
      obtain ⟨first, second, mean, average, centered, different⟩ :=
        transverse_phase_spread_changes_the_averaged_fringe
      exact ⟨⟨first, second, mean, average, centered⟩, different⟩
  | coherentReinforcementNotIncoherentProbabilitySum =>
      exact CoherentPulseSequenceReadout.Countermodels.coherent_reinforcement_is_not_an_incoherent_probability_sum
  | driveFreeIntervalNotAbsentRelativePhase =>
      exact CoherentPulseSequenceReadout.Countermodels.a_drive_free_interval_can_reverse_the_final_transition
  | namedTransitionProbabilityNotPrintedEquationTwelve =>
      exact
        named_transition_probability_does_not_supply_equation_twelve_formula
  | printedExpressionNotProbabilityWithoutNormalizedMixing =>
      obtain ⟨formula, superunit, notNormalized⟩ :=
        equation_twelve_without_normalized_mixing_can_exceed_probability_one
      exact ⟨⟨formula, superunit⟩, notNormalized⟩
  | boundedVelocityProbabilitiesNotNormalizedBeamWeight =>
      obtain ⟨domain, resolved, average, notNormalized⟩ :=
        bounded_velocity_resolved_probabilities_do_not_normalize_beam_weight
      exact ⟨⟨domain, resolved, average⟩, notNormalized⟩
  | namedBeamAverageNotPositiveVelocitySupport =>
      obtain ⟨selected, averaged, notPositive⟩ :=
        named_beam_average_does_not_supply_positive_velocity_support
      exact ⟨⟨selected, averaged⟩, notPositive⟩
  | positiveSpeedOrderNotTotalizedIntegralOrder =>
      obtain ⟨ordered, decaying, constant, notOrdered⟩ :=
        positive_speed_order_does_not_make_totalized_integrals_monotone
      exact ⟨⟨ordered, decaying, constant⟩, notOrdered⟩
  | selectedVelocityNotAllSpeedCoherentResponse =>
      obtain ⟨physical, bounded, selected, notAllSpeeds⟩ :=
        a_bounded_selected_probability_does_not_identify_the_all_speed_response
      exact ⟨⟨physical, bounded, selected⟩, notAllSpeeds⟩
  | unweightedPhaseCancellationNotWeightedDephasing =>
      obtain ⟨physical, bare, weighted, difference, notDephased⟩ :=
        unweighted_phase_cancellation_does_not_dephase_the_pulse_envelope
      exact ⟨⟨physical, bare, weighted, difference⟩, notDephased⟩
  | coherentResonanceNotFarDephasedAverage =>
      obtain ⟨physical, doubled, positive, different⟩ :=
        coherent_resonance_is_not_the_far_dephased_beam
      exact ⟨⟨physical, doubled, positive⟩, different⟩
  | equationFifteenNotPrintedEquationEighteen =>
      obtain ⟨physical, derived, notPrinted⟩ :=
        source_equation_fifteen_does_not_imply_the_printed_equation_eighteen
      exact ⟨⟨physical, derived⟩, notPrinted⟩
  | namedLineWidthNotPrintedEquationTwentyTwo =>
      exact
        named_line_width_calculation_does_not_supply_equation_twenty_two_formula
  | reportedTableWidthsNotExactTheoreticalEquality =>
      obtain ⟨apparatus, theoretical, rounded, notExact⟩ :=
        rounded_table_one_widths_do_not_supply_exact_theoretical_equalities
      exact ⟨⟨apparatus, theoretical, rounded⟩, notExact⟩
  | closeNarrowAgreementNotReportedBroadWidth =>
      obtain ⟨apparatus, theoretical, close, notObserved⟩ :=
        close_narrow_width_agreement_does_not_supply_reported_broad_width
      exact ⟨⟨apparatus, theoretical, close⟩, notObserved⟩
  | tableColumnsNotOriginalApparatus =>
      obtain ⟨theoretical, observed, notApparatus, _notFormula⟩ :=
        table_one_width_columns_do_not_supply_original_apparatus
      exact ⟨⟨theoretical, observed⟩, notApparatus⟩
  | tableColumnsNotApparatusDependentWidthFormula =>
      obtain ⟨theoretical, observed, _notApparatus, notFormula⟩ :=
        table_one_width_columns_do_not_supply_original_apparatus
      exact ⟨⟨theoretical, observed⟩, notFormula⟩
  | positiveCycleWidthsNotKilocycleTable =>
      obtain ⟨apparatus, positive, narrowing, notTheoretical,
          _notObserved, _notConversion⟩ :=
        positive_cycle_values_do_not_supply_kilocycle_table_or_conversion
      exact ⟨⟨apparatus, positive, narrowing⟩, notTheoretical⟩
  | observedTwentyPercentNotTheoryNormalizedTwentyPercent =>
      obtain ⟨observed, theoreticalTwentyFive, notTheoreticalTwenty⟩ :=
        observed_twenty_percent_is_not_theory_normalized_twenty_percent
      exact ⟨⟨observed, theoreticalTwentyFive⟩, notTheoreticalTwenty⟩
  | approximateTwentyfoldGainNotExactlyTwentyfold =>
      obtain ⟨observed, approximate, twentyFive, notTwenty⟩ :=
        approximately_twentyfold_table_gain_is_twenty_five_not_twenty
      exact ⟨⟨observed, approximate, twentyFive⟩, notTwenty⟩
  | selectedTransitTimeNotBeamDistributionVariation =>
      exact
        selected_velocity_transit_time_does_not_supply_beam_distribution_dependence
  | selectedVelocityTransitionNotBeamAverage =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        VelocityAveragingReadout.HasSelectedTransition,
        VelocityAveragingReadout.HasBeamAverage,
        selectedVelocityWithoutBeamAverage]
  | resonanceReinforcementNotBeamAverage =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        VelocityAveragingReadout.HasSelectedTransition,
        VelocityAveragingReadout.HasResonantReinforcement,
        VelocityAveragingReadout.HasBeamAverage,
        selectedVelocityWithoutBeamAverage]
  | singleVelocityFullCycleNotExactOrVelocityIndependent =>
      obtain ⟨selectedAlias, _positiveComparison, _comparisonPhase,
        notExact, notUniversal⟩ :=
        single_velocity_full_cycle_is_neither_exact_nor_velocity_independent
      exact ⟨selectedAlias, fun disjunction =>
        disjunction.elim notExact notUniversal⟩
  | nearAndFarApproximationsNotIntermediateCalculation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        IntermediateIntervalReadout.HasNearAndFarApproximations,
        IntermediateIntervalReadout.HasIntermediateCalculation,
        separatedAsymptoticsWithoutInterpolation]
  | calculatedWidthNotObservedWidth =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ExperimentalScopeReadout.HasCalculatedLineWidth,
        ExperimentalScopeReadout.HasObservedLineWidth,
        calculatedButUnobservedWidth]
  | observedBroadDiscrepancyNotEstablishedCause =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ExperimentalScopeReadout.HasObservedBroadDiscrepancy,
        ExperimentalScopeReadout.HasObservedLineWidth,
        ExperimentalScopeReadout.HasEstablishedDiscrepancyCause,
        unexplainedSelectedExperiment]
  | broadWidthDiscrepancyNotResonanceOffsetExplanation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ExperimentalScopeReadout.HasObservedBroadDiscrepancy,
        ExperimentalScopeReadout.HasObservedLineWidth,
        ExperimentalScopeReadout.HasEstablishedResonanceOffset,
        unexplainedSelectedExperiment]
  | singleTwentyfoldImprovementNotUniversalGain =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ExperimentalScopeReadout.HasSingleTwentyfoldGain,
        ExperimentalScopeReadout.HasUniversalTwentyfoldGain,
        unexplainedSelectedExperiment]
  | noDriveSpectroscopyNotCompletedNeutronApplication =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ExperimentalScopeReadout.HasNoDriveSpectroscopy,
        ExperimentalScopeReadout.HasCompletedNeutronApplication,
        unexplainedSelectedExperiment]

theorem fidelity_certificate
    {T : RamseyTypes}
    (context : SemanticContext T)
    (separated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedTransition)
    (magnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticMomentSpecialization)
    (mechanism : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonanceMechanism)
    (averaging : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityDistributionAverage)
    (interpolation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpolationScope)
    (widths : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pulseStrengthAndWidths)
    (empirical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalComparison)
    (offset : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonanceOffsetInterpretation)
    (discrepancy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discrepancyInterpretation)
    (precision : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldAveragingAndPrecision)
    (applications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectroscopyApplications)
    (access : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalAccess)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | separatedTransition => exact separated
  | magneticMomentSpecialization => exact magnetic
  | resonanceMechanism => exact mechanism
  | velocityDistributionAverage => exact averaging
  | interpolationScope => exact interpolation
  | pulseStrengthAndWidths => exact widths
  | empiricalComparison => exact empirical
  | resonanceOffsetInterpretation => exact offset
  | discrepancyInterpretation => exact discrepancy
  | fieldAveragingAndPrecision => exact precision
  | spectroscopyApplications => exact applications
  | operationalAccess => exact access
  | completeScopedResult => exact complete

end Fidelity

namespace SemanticContext

theorem certified_separated_transition_retains_actual_coherent_dynamics
    {T : RamseyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedTransition) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix context.framework.mixingSineValue
        context.framework.mixingCosineValue context.framework.pulsePhaseValue
        context.framework.freeDetuningPhaseValue)
      CoherentTwoState.lowerState
      context.framework.coherentPulseSequenceReadout.afterSecondPulse
      (context.framework.probabilityValue context.framework.singleVelocityProbability) := by
  have transition : context.interpretAtom .establishedSeparatedFieldTransition :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .separatedTransition .separatedResult (.atom .establishedSeparatedFieldTransition)
      certificate
      (by change ClaimId.separatedResult ∈ separatedTransitionRoute.outputs; decide)
      (by rfl)
  exact context.separated_transition_atom_retains_actual_coherent_dynamics transition

theorem certified_separated_transition_retains_source_space_mean_reduction
    {T : RamseyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedTransition) :
    context.framework.SourceFreeRegionCalibrationAt ∧
      context.framework.sourceFreeRegionProfile.LongitudinalSpaceMeanReductionAt := by
  have transition : context.interpretAtom .establishedSeparatedFieldTransition :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .separatedTransition .separatedResult (.atom .establishedSeparatedFieldTransition)
      certificate
      (by change ClaimId.separatedResult ∈ separatedTransitionRoute.outputs; decide)
      (by rfl)
  exact ⟨context.framework.established_transition_retains_calibrated_free_region_profile transition,
    context.framework.established_transition_retains_source_space_mean_reduction transition⟩

theorem certified_precision_route_retains_actual_longitudinal_invariance
    {T : RamseyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldAveragingAndPrecision) :
    context.framework.sourceFreeRegionProfile.LongitudinalResponseInvariantAt ∧
      ¬SourceFreeRegionProfile.TransverseMeanDeterminesCoherentResponse := by
  have precision : context.interpretAtom .establishedFieldAveragingAndPrecision :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .fieldAveragingAndPrecision .precisionResult (.atom .establishedFieldAveragingAndPrecision)
      certificate
      (by change ClaimId.precisionResult ∈ fieldAveragingAndPrecisionRoute.outputs; decide)
      (by rfl)
  exact ⟨context.framework.established_precision_retains_longitudinal_response_invariance precision,
    context.framework.established_precision_retains_transverse_averaging_caution precision⟩

theorem certified_velocity_average_retains_actual_coherent_integral_and_frequency_sweeps
    {T : RamseyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityDistributionAverage) :
    context.framework.ExactSourceBeamAverageAt ∧
      context.framework.SourceNearFrequencySweepAt ∧
      context.framework.SourceFarFrequencySweepAt ∧
      context.framework.SourceBeamHarmonicReductionAt := by
  have averaging : context.interpretAtom .establishedVelocityAveragedResonance :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .velocityDistributionAverage .beamAverageResult (.atom .establishedVelocityAveragedResonance)
      certificate
      (by change ClaimId.beamAverageResult ∈ velocityDistributionAverageRoute.outputs; decide)
      (by rfl)
  exact context.velocity_average_atom_retains_actual_coherent_beam_and_frequency_sweeps averaging

end SemanticContext

end PhysicsLogic.Papers.Ramsey1950
