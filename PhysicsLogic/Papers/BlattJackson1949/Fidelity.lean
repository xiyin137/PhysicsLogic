import PhysicsLogic.Papers.BlattJackson1949.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for BlattJackson1949

All original source claims preserve stationary variational scattering, the qualified two-parameter effective-range law, distinct potential shapes, approximate bound-state continuation, triplet extraction, unresolved singlet range, higher-order corrections, and tensor-force scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BlattJackson1949

open PhysicsLogic.Logic

namespace Fidelity

open ScatteringFramework.Countermodels

def variationalResultDependencySteps : List StepId :=
  [.deriveVariationalResult, .stateVariationalSetup, .supplyVariationalCalculation]

def effectiveSetupDependencySteps : List StepId :=
  [.stateEffectiveSetup, .deriveVariationalResult, .stateVariationalSetup,
   .supplyVariationalCalculation, .stateEffectivePhysicalSetup]

def effectiveResultDependencySteps : List StepId :=
  [.deriveEffectiveResult, .stateEffectiveSetup, .deriveVariationalResult,
   .stateVariationalSetup, .supplyVariationalCalculation, .stateEffectivePhysicalSetup,
   .supplyZeroEnergyControl, .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge]

def intrinsicResultDependencySteps : List StepId :=
  [.deriveIntrinsicResult, .deriveEffectiveResult, .stateEffectiveSetup,
   .deriveVariationalResult, .stateVariationalSetup, .supplyVariationalCalculation,
   .stateEffectivePhysicalSetup, .supplyZeroEnergyControl, .supplyEffectiveCalculation,
   .stateEffectiveIdentificationBridge, .supplyIntrinsicCalculation,
   .stateIntrinsicInterpretation]

def reductionEmergenceResultDependencySteps : List StepId :=
  [.deriveReductionEmergenceResult, .deriveIntrinsicResult, .deriveEffectiveResult,
   .stateEffectiveSetup, .deriveVariationalResult, .stateVariationalSetup,
   .supplyVariationalCalculation, .stateEffectivePhysicalSetup, .supplyZeroEnergyControl,
   .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge,
   .supplyIntrinsicCalculation, .stateIntrinsicInterpretation]

def boundResultDependencySteps : List StepId :=
  [.deriveBoundResult, .deriveEffectiveResult, .stateEffectiveSetup, .deriveVariationalResult,
   .stateVariationalSetup, .supplyVariationalCalculation, .stateEffectivePhysicalSetup,
   .supplyZeroEnergyControl, .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge,
   .supplyBoundCalculation]

def boundFormulaDependencySteps : List StepId :=
  [.retainBoundStateFormulaPackage, .deriveBoundResult, .deriveEffectiveResult,
   .stateEffectiveSetup, .deriveVariationalResult, .stateVariationalSetup,
   .supplyVariationalCalculation, .stateEffectivePhysicalSetup, .supplyZeroEnergyControl,
   .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge, .supplyBoundCalculation]

def tripletResultDependencySteps : List StepId :=
  [.deriveTripletResult, .stateTripletSetup, .deriveBoundResult, .deriveEffectiveResult,
   .stateEffectiveSetup, .deriveVariationalResult, .stateVariationalSetup,
   .supplyVariationalCalculation, .stateEffectivePhysicalSetup, .supplyZeroEnergyControl,
   .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge, .supplyBoundCalculation,
   .supplyTripletCalculation]

def singletResultDependencySteps : List StepId :=
  [.deriveSingletResult, .stateSingletAssessment]

def higherResultDependencySteps : List StepId :=
  [.deriveHigherResult, .deriveEffectiveResult, .stateEffectiveSetup,
   .deriveVariationalResult, .stateVariationalSetup, .supplyVariationalCalculation,
   .stateEffectivePhysicalSetup, .supplyZeroEnergyControl, .supplyEffectiveCalculation,
   .stateEffectiveIdentificationBridge, .supplyHigherCalculation, .stateHigherInterpretation]

def higherDeuteronResultDependencySteps : List StepId :=
  [.deriveHigherDeuteronResult, .deriveTripletResult, .stateTripletSetup, .deriveBoundResult,
   .deriveEffectiveResult, .stateEffectiveSetup, .deriveVariationalResult,
   .stateVariationalSetup, .supplyVariationalCalculation, .stateEffectivePhysicalSetup,
   .supplyZeroEnergyControl, .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge,
   .supplyBoundCalculation, .supplyTripletCalculation, .deriveHigherResult,
   .supplyHigherCalculation, .stateHigherInterpretation, .deriveIntrinsicResult,
   .supplyIntrinsicCalculation, .stateIntrinsicInterpretation,
   .supplyHigherDeuteronCalculation, .stateHigherDeuteronInterpretation]

def sharedReductionDependencySteps : List StepId :=
  [.realizeSharedReduction, .deriveEffectiveResult, .stateEffectiveSetup,
   .deriveVariationalResult, .stateVariationalSetup, .supplyVariationalCalculation,
   .stateEffectivePhysicalSetup, .supplyZeroEnergyControl, .supplyEffectiveCalculation,
   .stateEffectiveIdentificationBridge, .deriveHigherResult, .supplyHigherCalculation,
   .stateHigherInterpretation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveVariationalResult, .stateVariationalSetup,
   .supplyVariationalCalculation, .deriveEffectiveResult, .stateEffectiveSetup,
   .stateEffectivePhysicalSetup, .supplyZeroEnergyControl, .supplyEffectiveCalculation,
   .stateEffectiveIdentificationBridge, .deriveIntrinsicResult, .supplyIntrinsicCalculation,
   .stateIntrinsicInterpretation, .deriveReductionEmergenceResult, .deriveBoundResult,
   .supplyBoundCalculation, .deriveTripletResult, .stateTripletSetup,
   .supplyTripletCalculation, .stateSingletAssessment, .deriveHigherResult,
   .supplyHigherCalculation, .stateHigherInterpretation, .deriveHigherDeuteronResult,
   .supplyHigherDeuteronCalculation, .stateHigherDeuteronInterpretation, .retainPaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .variationalSetup, expectedSteps := [.stateVariationalSetup] },
   { claim := .variationalCalculation, expectedSteps := [.supplyVariationalCalculation] },
   { claim := .variationalResult, expectedSteps := variationalResultDependencySteps },
   { claim := .effectivePhysicalSetup, expectedSteps := [.stateEffectivePhysicalSetup] },
   { claim := .effectiveSetup, expectedSteps := effectiveSetupDependencySteps },
   { claim := .zeroEnergyControl, expectedSteps := [.supplyZeroEnergyControl] },
   { claim := .effectiveCalculation, expectedSteps := [.supplyEffectiveCalculation] },
   { claim := .effectiveIdentification, expectedSteps := [.stateEffectiveIdentificationBridge] },
   { claim := .effectiveResult, expectedSteps := effectiveResultDependencySteps },
   { claim := .intrinsicCalculation, expectedSteps := [.supplyIntrinsicCalculation] },
   { claim := .intrinsicInterpretation, expectedSteps := [.stateIntrinsicInterpretation] },
   { claim := .intrinsicResult, expectedSteps := intrinsicResultDependencySteps },
   { claim := .reductionEmergenceResult, expectedSteps := reductionEmergenceResultDependencySteps },
   { claim := .boundCalculation, expectedSteps := [.supplyBoundCalculation] },
   { claim := .boundResult, expectedSteps := boundResultDependencySteps },
   { claim := .boundFormula, expectedSteps := boundFormulaDependencySteps },
   { claim := .tripletSetup, expectedSteps := [.stateTripletSetup] },
   { claim := .tripletCalculation, expectedSteps := [.supplyTripletCalculation] },
   { claim := .tripletResult, expectedSteps := tripletResultDependencySteps },
   { claim := .singletAssessment, expectedSteps := [.stateSingletAssessment] },
   { claim := .singletResult, expectedSteps := singletResultDependencySteps },
   { claim := .higherCalculation, expectedSteps := [.supplyHigherCalculation] },
   { claim := .higherInterpretation, expectedSteps := [.stateHigherInterpretation] },
   { claim := .higherResult, expectedSteps := higherResultDependencySteps },
   { claim := .higherDeuteronCalculation, expectedSteps := [.supplyHigherDeuteronCalculation] },
   { claim := .higherDeuteronInterpretation, expectedSteps := [.stateHigherDeuteronInterpretation] },
   { claim := .higherDeuteronResult, expectedSteps := higherDeuteronResultDependencySteps },
   { claim := .sharedReduction, expectedSteps := sharedReductionDependencySteps },
   { claim := .scope, expectedSteps := [.retainPaperScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .variationalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .variationalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .variationalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .effectivePhysicalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .effectiveSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .zeroEnergyControl,
     expectedStatuses := [.controlledApproximation] },
   { claim := .effectiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .effectiveIdentification,
     expectedStatuses := [.interpretiveInference] },
   { claim := .effectiveResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .intrinsicCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .intrinsicInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .intrinsicResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .reductionEmergenceResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .boundCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .boundResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .boundFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .interpretiveInference] },
   { claim := .tripletSetup,
     expectedStatuses := [.importedResult] },
   { claim := .tripletCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .tripletResult,
     expectedStatuses := [.controlledApproximation, .importedResult, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .singletAssessment,
     expectedStatuses := [.importedResult] },
   { claim := .singletResult,
     expectedStatuses := [.interpretiveInference, .importedResult] },
   { claim := .higherCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .higherInterpretation,
     expectedStatuses := [.openObligation] },
   { claim := .higherResult,
     expectedStatuses := [.openObligation, .controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .higherDeuteronCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .higherDeuteronInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .higherDeuteronResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .importedResult, .paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .sharedReduction,
     expectedStatuses := [.logicalRule, .controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .scope,
     expectedStatuses := [.deferredCalculation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference, .importedResult, .openObligation, .deferredCalculation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .variationalFoundation, expectedRoutes := [] },
   { route := .effectiveRangeReduction, expectedRoutes := [.variationalFoundation] },
   { route := .intrinsicRangeScope, expectedRoutes := [.effectiveRangeReduction] },
   { route := .boundStateContinuation, expectedRoutes := [.effectiveRangeReduction] },
   { route := .tripletExtraction, expectedRoutes := [.boundStateContinuation] },
   { route := .singletAssessment, expectedRoutes := [] },
   { route := .higherOrderShape, expectedRoutes := [.effectiveRangeReduction] },
   { route := .higherOrderDeuteronAssessment, expectedRoutes := [.tripletExtraction, .higherOrderShape, .intrinsicRangeScope] },
   { route := .sharedEffectiveRange, expectedRoutes := [.effectiveRangeReduction, .higherOrderShape] },
   { route := .paperScope, expectedRoutes := [] },
   { route := .completeScopedResult, expectedRoutes := [.variationalFoundation, .effectiveRangeReduction, .intrinsicRangeScope, .boundStateContinuation, .tripletExtraction, .singletAssessment, .higherOrderShape, .higherOrderDeuteronAssessment, .paperScope] }]

inductive BoundaryId where
  | namedBoundStateNotPrintedPoleFormulas
  | negativeEnergyNotDecayingRadialMode
  | totalizedCotangentPoleNotPhysicalBoundZero
  | positiveQuadraticRootsNotBothWithinLowEnergyWindow
  | controlledIterationNotExactQuadraticRoot
  | analyticUnitaryPhaseNotUniqueThirdBindingCoefficient
  | stationaryFunctionalNotUniformUpperBound
  | stationaryFunctionalNotUniformLowerBound
  | stationarityNotUniversalAbsenceOfUpperBounds
  | stationarityNotUniversalAbsenceOfLowerBounds
  | smallUnnormalizedWaveErrorNotPhaseAccuracy
  | pointwiseEquationAndBoundaryValuesNotRegularWave
  | controlledZeroEnergyTrialNotAllOrdersExactness
  | twoLowEnergyParametersNotPotentialShape
  | tripletExtractionNotSingletEffectiveRange
  | thresholdMomentsNotUnrestrictedRootSelection
  | thresholdRateNotSelectedTripletLength
  | centralReductionNotAnArbitraryReport
  | agreeingMethodsNotAbsoluteRangeIdentification
  | methodSpecificControlNotCommonCalibration
  | centralReductionNotAbsoluteCalibration
  | twoErrorBudgetsNotTheirMaximum
  | finiteInputIntervalNotExactRange
  | reportedRecordNotActualErrorCoverage
  | smallCentralShapeTermsNotTensorControl
  | shapeConditionedExtractionNotShapeSelection
  | printedInterpolationIntervalNotPositiveDepthAccuracy
  | thresholdValueNotReportedBindingInput
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedBoundStateNotPrintedPoleFormulas =>
      PaperFidelity.Separates
        (namedBoundStateWithoutPrintedPole.HasNamedBoundStateRelation)
        (namedBoundStateWithoutPrintedPole.RetainsPrintedPoleFormulas)
  | .negativeEnergyNotDecayingRadialMode =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.NeutralBoundState.bindingEnergy 1 (1 / 2)
            PhysicsLogic.Framework.NeutralBoundState.Countermodels.growingContamination.inverseLength = -1 ∧
          PhysicsLogic.Framework.NeutralBoundState.Countermodels.growingContamination.decayingAmplitude ≠ 0)
        PhysicsLogic.Framework.NeutralBoundState.Countermodels.growingContamination.DecaysAtInfinity
  | .totalizedCotangentPoleNotPhysicalBoundZero =>
      PaperFidelity.Separates
        ((Complex.I + Complex.I) / (Complex.I - Complex.I) = 0)
        (Complex.I = -Complex.I)
  | .positiveQuadraticRootsNotBothWithinLowEnergyWindow =>
      PaperFidelity.Separates
        (BindingIteration.bindingResidual (3 / 8) (4 / 3) = 0 ∧
          BindingIteration.bindingResidual (3 / 8) 4 = 0 ∧
          BindingIteration.PerturbativeBranchAt (3 / 8) (4 / 3))
        (BindingIteration.PerturbativeBranchAt (3 / 8) 4)
  | .controlledIterationNotExactQuadraticRoot =>
      PaperFidelity.Separates
        (BindingIteration.Countermodels.ControlledAnalyticPhaseAt 0 (1 / 8))
        (BindingIteration.bindingResidual (1 / 8)
          (BindingIteration.Countermodels.cubicRootFamily 0 (1 / 8)) = 0)
  | .analyticUnitaryPhaseNotUniqueThirdBindingCoefficient =>
      PaperFidelity.Separates
        (∀ smallRange ∈ Set.Ioc (0 : Real) (1 / 8),
          BindingIteration.Countermodels.ControlledAnalyticPhaseAt 0 smallRange ∧
          BindingIteration.Countermodels.ControlledAnalyticPhaseAt 1 smallRange)
        (BindingIteration.Countermodels.AgreesAtThirdBindingOrder 0 1)
  | .stationaryFunctionalNotUniformUpperBound =>
      PaperFidelity.Separates
        (SchwingerFunctional.Controls.indefinite.StationaryAt (SchwingerFunctional.Controls.reference 0))
        (SchwingerFunctional.Controls.UpperBoundForEveryTrial
          SchwingerFunctional.Controls.indefinite (SchwingerFunctional.Controls.reference 0))
  | .stationaryFunctionalNotUniformLowerBound =>
      PaperFidelity.Separates
        (SchwingerFunctional.Controls.indefinite.StationaryAt (SchwingerFunctional.Controls.reference 0))
        (SchwingerFunctional.Controls.LowerBoundForEveryTrial
          SchwingerFunctional.Controls.indefinite (SchwingerFunctional.Controls.reference 0))
  | .stationarityNotUniversalAbsenceOfUpperBounds =>
      PaperFidelity.Separates
        (SchwingerFunctional.Controls.upperBoundForm.StationaryAt (SchwingerFunctional.Controls.reference 0))
        (¬SchwingerFunctional.Controls.UpperBoundForEveryTrial
          SchwingerFunctional.Controls.upperBoundForm (SchwingerFunctional.Controls.reference 0))
  | .stationarityNotUniversalAbsenceOfLowerBounds =>
      PaperFidelity.Separates
        (SchwingerFunctional.Controls.lowerBoundForm.StationaryAt (SchwingerFunctional.Controls.reference 0))
        (¬SchwingerFunctional.Controls.LowerBoundForEveryTrial
          SchwingerFunctional.Controls.lowerBoundForm (SchwingerFunctional.Controls.reference 0))
  | .smallUnnormalizedWaveErrorNotPhaseAccuracy =>
      PaperFidelity.Separates
        (Filter.Tendsto (fun scale : Real => ‖SchwingerFunctional.Controls.scaledTrial scale -
          SchwingerFunctional.Controls.scaledReference scale‖) SchwingerFunctional.LowEnergy.approach (nhds 0))
        (Filter.Tendsto (fun scale : Real => |SchwingerFunctional.Controls.indefinite.value
          (SchwingerFunctional.Controls.scaledTrial scale) - SchwingerFunctional.Controls.indefinite.value
            (SchwingerFunctional.Controls.scaledReference scale)|)
          SchwingerFunctional.LowEnergy.approach (nhds 0))
  | .controlledZeroEnergyTrialNotAllOrdersExactness =>
      PaperFidelity.Separates
        SchwingerFunctional.Controls.LowEnergyTrialControlled
        SchwingerFunctional.Controls.TwoParameterLawExactAtAllOrders
  | .pointwiseEquationAndBoundaryValuesNotRegularWave =>
      PaperFidelity.Separates
        SchwingerFunctional.Controls.PointwiseFreeEquationAndBoundaryValues
        SchwingerFunctional.Controls.discontinuousFreeFamily.RegularZeroEnergyRadialEquation
  | .twoLowEnergyParametersNotPotentialShape =>
      PaperFidelity.Separates
        (identicalParametersForDistinctWells.SameLowEnergyParameters)
        (identicalParametersForDistinctWells.SameWellShape)
  | .tripletExtractionNotSingletEffectiveRange =>
      PaperFidelity.Separates
        (tripletExtractionWithUnderdeterminedSinglet.TripletExtracted)
        (tripletExtractionWithUnderdeterminedSinglet.SingletRangeDetermined)
  | .thresholdMomentsNotUnrestrictedRootSelection =>
      PaperFidelity.Separates
        (ThresholdExtraction.records.recordAt () ThresholdExtraction.Countermodels.physicalLengths =
          ThresholdExtraction.records.recordAt () ThresholdExtraction.Countermodels.otherRoot ∧
          ThresholdExtraction.PhysicalSignBranch ThresholdExtraction.Countermodels.physicalLengths)
        (ThresholdExtraction.Countermodels.physicalLengths.triplet =
          ThresholdExtraction.Countermodels.otherRoot.triplet)
  | .thresholdRateNotSelectedTripletLength =>
      PaperFidelity.Separates
        (ThresholdExtraction.PhysicalSignBranch ThresholdExtraction.Countermodels.physicalLengths ∧
          ThresholdExtraction.PhysicalSignBranch ThresholdExtraction.Countermodels.sameRateLengths ∧
          ThresholdExtraction.crossSection ThresholdExtraction.Countermodels.physicalLengths =
            ThresholdExtraction.crossSection ThresholdExtraction.Countermodels.sameRateLengths)
        (ThresholdExtraction.Countermodels.physicalLengths.triplet =
          ThresholdExtraction.Countermodels.sameRateLengths.triplet)
  | .centralReductionNotAnArbitraryReport =>
      PaperFidelity.Separates
        (ThresholdExtraction.Countermodels.centralExample.ExtractedAt 1)
        (ThresholdExtraction.Countermodels.centralExample.ExtractedAt 2)
  | .agreeingMethodsNotAbsoluteRangeIdentification =>
      let first := ThresholdExtraction.CoherentComparison.Countermodels.calibrated
      let second := ThresholdExtraction.CoherentComparison.Countermodels.sharedBias
      let gamma := ThresholdExtraction.CoherentComparison.Countermodels.bindingMomentum
      let records := ThresholdExtraction.CoherentComparison.records gamma
      PaperFidelity.Separates
        (first.IdealComparisonAt gamma ∧ second.IdealComparisonAt gamma ∧
          records.recordAt false first = records.recordAt false second)
        (∃ value, records.RecordDeterminesValueAt false (records.recordAt false first) value)
  | .methodSpecificControlNotCommonCalibration =>
      let comparison := ThresholdExtraction.CoherentComparison.Countermodels.sharedBias
      PaperFidelity.Separates
        (comparison.parahydrogen = comparison.crystal ∧ |comparison.paraOnlyOffset| ≤ 0)
        (comparison.commonOffset = 0)
  | .centralReductionNotAbsoluteCalibration =>
      let readout := ThresholdExtraction.CoherentComparison.Countermodels.centralReadout
      let candidate := ThresholdExtraction.CoherentComparison.Countermodels.sharedBias
      PaperFidelity.Separates
        (readout.ExtractedAt (15 / 64) ∧
          ThresholdExtraction.crossSection candidate.lengths = readout.epithermalCentral ∧
          candidate.parahydrogen = readout.coherentCentral ∧ candidate.crystal = readout.coherentCentral)
        (readout.tripletCentral⁻¹ = candidate.lengths.triplet⁻¹)
  | .twoErrorBudgetsNotTheirMaximum =>
      PaperFidelity.Separates
        (ThresholdExtraction.Countermodels.separateErrors.ExtractedAt (15 / 64 + 1 / 1000) ∧
          PhysicsLogic.Framework.NeutralBoundState.effectiveRangeResidual
            (1 / 2) (15 / 64 - 1 / 100) (8 / 15) = 8 / 5625 ∧
          |(15 / 64 + 1 / 1000 : Real) - (15 / 64 - 1 / 100)| = 11 / 1000)
        (|(15 / 64 + 1 / 1000 : Real) - (15 / 64 - 1 / 100)| ≤ max (1 / 1000) (1 / 100))
  | .finiteInputIntervalNotExactRange =>
      let record := ThresholdExtraction.FiniteAccuracy.records ThresholdExtraction.FiniteAccuracy.Countermodels.budgets
      let report := ThresholdExtraction.FiniteAccuracy.reportedInputs ThresholdExtraction.FiniteAccuracy.Countermodels.readout
      PaperFidelity.Separates
        (record.RecordConstrainsValueAt () report
          (fun range => 200 / 2809 ≤ range ∧ range ≤ 22600 / 54621))
        (∃ range, record.RecordDeterminesValueAt () report range)
  | .reportedRecordNotActualErrorCoverage =>
      let record := ThresholdExtraction.FiniteAccuracy.records ThresholdExtraction.FiniteAccuracy.Countermodels.budgets
      let report := ThresholdExtraction.FiniteAccuracy.reportedInputs ThresholdExtraction.FiniteAccuracy.Countermodels.readout
      let candidate := ThresholdExtraction.FiniteAccuracy.Countermodels.outsideBudget
      PaperFidelity.Separates
        (record.recordAt () candidate = report ∧
          ThresholdExtraction.PhysicalSignBranch candidate.lengths ∧ 0 < candidate.momentum ∧
          record.valueAt candidate = 24 / 49)
        (record.admissible candidate)
  | .smallCentralShapeTermsNotTensorControl =>
      PaperFidelity.Separates
        (smallCentralTermsWithUnknownTensor.SmallCentralShapeTerms)
        (smallCentralTermsWithUnknownTensor.TensorEffectKnown)
  | .shapeConditionedExtractionNotShapeSelection =>
      PaperFidelity.Separates
        (shapeConditionedExtractionWithoutSelection.ParametersExtracted)
        (shapeConditionedExtractionWithoutSelection.ShapeSelected)
  | .printedInterpolationIntervalNotPositiveDepthAccuracy =>
      PaperFidelity.Separates
        (WellDepthInterpolation.InReportedInterval .inverseLengthEffectiveRange (9 / 25) ∧
          WellDepthInterpolation.DefinedAt .yukawa .inverseLengthEffectiveRange (9 / 25))
        (∃ depth, WellDepthInterpolation.AccurateAt .yukawa .inverseLengthEffectiveRange (9 / 25) depth)
  | .thresholdValueNotReportedBindingInput =>
      PaperFidelity.Separates
        (WellDepthInterpolation.printedApproximation .square .bindingMomentumIntrinsicRange 0 = 1)
        (WellDepthInterpolation.InReportedInterval .bindingMomentumIntrinsicRange 0)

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
  | namedBoundStateNotPrintedPoleFormulas =>
      exact named_bound_state_relation_does_not_supply_printed_pole_formulas
  | negativeEnergyNotDecayingRadialMode =>
      have witness := PhysicsLogic.Framework.NeutralBoundState.Countermodels.negative_energy_does_not_exclude_a_growing_radial_mode
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | totalizedCotangentPoleNotPhysicalBoundZero =>
      exact totalized_cotangent_pole_is_not_the_source_bound_zero
  | positiveQuadraticRootsNotBothWithinLowEnergyWindow =>
      have witness := BindingIteration.Countermodels.the_large_quadratic_root_does_not_belong_to_the_selected_branch
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | controlledIterationNotExactQuadraticRoot =>
      exact BindingIteration.Countermodels.a_controlled_analytic_binding_branch_is_not_an_exact_quadratic_root
  | analyticUnitaryPhaseNotUniqueThirdBindingCoefficient =>
      exact BindingIteration.Countermodels.analytic_unitary_phase_data_do_not_determine_the_next_binding_coefficient
  | stationaryFunctionalNotUniformUpperBound =>
      have witness := stationary_functional_does_not_give_a_bound_direction
      exact ⟨witness.1, witness.2.1⟩
  | stationaryFunctionalNotUniformLowerBound =>
      have witness := stationary_functional_does_not_give_a_bound_direction
      exact ⟨witness.1, witness.2.2⟩
  | stationarityNotUniversalAbsenceOfUpperBounds =>
      have witness := SchwingerFunctional.Controls.additional_operator_positivity_can_supply_an_upper_bound
      exact ⟨witness.1, fun absent => absent witness.2⟩
  | stationarityNotUniversalAbsenceOfLowerBounds =>
      have witness := SchwingerFunctional.Controls.additional_operator_negativity_can_supply_a_lower_bound
      exact ⟨witness.1, fun absent => absent witness.2⟩
  | smallUnnormalizedWaveErrorNotPhaseAccuracy =>
      exact SchwingerFunctional.Controls.small_unnormalized_wave_error_does_not_make_the_phase_error_small
  | pointwiseEquationAndBoundaryValuesNotRegularWave =>
      exact SchwingerFunctional.Controls.pointwise_free_equation_and_boundary_values_do_not_supply_a_regular_radial_wave
  | controlledZeroEnergyTrialNotAllOrdersExactness =>
      exact zero_energy_trial_control_does_not_remove_k4_remainder
  | twoLowEnergyParametersNotPotentialShape =>
      exact two_low_energy_parameters_do_not_determine_well_shape
  | tripletExtractionNotSingletEffectiveRange =>
      exact triplet_extraction_does_not_determine_singlet_range
  | thresholdMomentsNotUnrestrictedRootSelection =>
      have witness := ThresholdExtraction.Countermodels.the_two_source_equations_alone_do_not_select_the_triplet_root
      exact ⟨⟨witness.1, witness.2.2.1⟩, witness.2.1⟩
  | thresholdRateNotSelectedTripletLength =>
      have witness := ThresholdExtraction.Countermodels.rate_data_alone_fail_even_on_the_physical_sign_branch
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2.2⟩
  | centralReductionNotAnArbitraryReport =>
      exact ⟨ThresholdExtraction.Countermodels.the_complete_central_reduction_has_an_inhabited_instance,
        ThresholdExtraction.Countermodels.a_wrong_report_is_not_an_extracted_central_range⟩
  | agreeingMethodsNotAbsoluteRangeIdentification =>
      have inputs := ThresholdExtraction.CoherentComparison.Countermodels.the_two_candidates_have_the_same_reported_data
      exact ⟨⟨inputs.1, inputs.2.1, inputs.2.2.1⟩,
        ThresholdExtraction.CoherentComparison.Countermodels.the_agreeing_methods_do_not_determine_the_range⟩
  | methodSpecificControlNotCommonCalibration =>
      have inputs := ThresholdExtraction.CoherentComparison.Countermodels.the_two_candidates_have_the_same_reported_data
      have bound := ThresholdExtraction.CoherentComparison.Countermodels.agreement_controls_the_specific_error_but_not_the_common_error
      exact ⟨⟨inputs.2.2.2.2, bound.1⟩, bound.2⟩
  | centralReductionNotAbsoluteCalibration =>
      exact ThresholdExtraction.CoherentComparison.Countermodels.a_correct_central_reduction_does_not_supply_absolute_calibration
  | twoErrorBudgetsNotTheirMaximum =>
      have components := ThresholdExtraction.Countermodels.rounding_and_model_error_can_both_be_nonzero
      have total := ThresholdExtraction.Countermodels.the_total_error_can_exceed_both_component_budgets
      exact ⟨⟨components.1, components.2, total.1⟩, total.2⟩
  | finiteInputIntervalNotExactRange =>
      exact ThresholdExtraction.FiniteAccuracy.Countermodels.finite_input_errors_constrain_but_do_not_determine_the_range
  | reportedRecordNotActualErrorCoverage =>
      have outside := ThresholdExtraction.FiniteAccuracy.Countermodels.the_reported_record_alone_does_not_certify_the_physical_error_bounds
      exact ⟨outside.1, outside.2.1⟩
  | smallCentralShapeTermsNotTensorControl =>
      exact small_shape_terms_without_tensor_force_do_not_close_tensor_scope
  | shapeConditionedExtractionNotShapeSelection =>
      exact shape_conditioned_parameter_extraction_does_not_select_shape
  | printedInterpolationIntervalNotPositiveDepthAccuracy =>
      exact WellDepthInterpolation.Countermodels.printed_interval_does_not_supply_positive_depth_accuracy
  | thresholdValueNotReportedBindingInput =>
      exact WellDepthInterpolation.Countermodels.threshold_value_does_not_make_zero_a_reported_binding_input

theorem fidelity_certificate
    {T : BlattJacksonTypes}
    (context : SemanticContext T)
    (variationalFoundation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalFoundation)
    (effectiveRangeReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .effectiveRangeReduction)
    (intrinsicRangeScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intrinsicRangeScope)
    (boundStateContinuation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundStateContinuation)
    (tripletExtraction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tripletExtraction)
    (singletAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singletAssessment)
    (higherOrderShape : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderShape)
    (higherOrderDeuteronAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderDeuteronAssessment)
    (sharedEffectiveRange : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sharedEffectiveRange)
    (paperScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | variationalFoundation => exact variationalFoundation
  | effectiveRangeReduction => exact effectiveRangeReduction
  | intrinsicRangeScope => exact intrinsicRangeScope
  | boundStateContinuation => exact boundStateContinuation
  | tripletExtraction => exact tripletExtraction
  | singletAssessment => exact singletAssessment
  | higherOrderShape => exact higherOrderShape
  | higherOrderDeuteronAssessment => exact higherOrderDeuteronAssessment
  | sharedEffectiveRange => exact sharedEffectiveRange
  | paperScope => exact paperScope
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.BlattJackson1949
