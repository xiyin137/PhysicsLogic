import PhysicsLogic.Papers.Bethe1949.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bethe 1949

Exact radial comparison, controlled effective-range replacement, observable
cross sections, bound-state extraction, borrowed singlet information,
Coulomb corrections, interaction-shape diagnostics, and charge-dependence
interpretation are separate physical and epistemic stages.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bethe1949

open PhysicsLogic.Logic

namespace Fidelity

def neutralFormulaReadoutDependencySteps : List StepId :=
  [.deriveNeutralRadialFormulaReadout, .stateNeutralSetup,
    .supplyNeutralRadialFormulaCalculation]

def exactNeutralComparisonDependencySteps : List StepId :=
  [.deriveNeutralResult, .stateNeutralSetup, .supplyNeutralCalculation,
    .deriveNeutralRadialFormulaReadout,
    .supplyNeutralRadialFormulaCalculation]

def effectiveRangeReductionDependencySteps : List StepId :=
  [.deriveEffectiveRangeResult] ++ exactNeutralComparisonDependencySteps ++
    [.stateApproximationSetup, .supplyReductionCalculation,
      .supplyEffectiveRangeIdentification]

def observableCrossSectionDependencySteps : List StepId :=
  [.deriveCrossSectionAssessment] ++
    effectiveRangeReductionDependencySteps ++
    [.stateCrossSectionSetup, .supplyCrossSectionCalculation,
      .supplyCrossSectionInterpretation]

def accuracyAndShapeDependencySteps : List StepId :=
  [.deriveAccuracyResult] ++ effectiveRangeReductionDependencySteps ++
    [.supplyCorrectionCalculation, .interpretCurvatureDiagnostic,
      .interpretShapeSensitivity]

def qualifiedSingletRangeDependencySteps : List StepId :=
  [.deriveSingletAssessment, .stateSingletLimitation,
    .supplySingletBorrowing]

def tripletExtractionDependencySteps : List StepId :=
  [.deriveTripletResult] ++ effectiveRangeReductionDependencySteps ++
    [.stateTripletSetup, .supplyTripletCalculation]

def coulombSourceFormulaDependencySteps : List StepId :=
  [.deriveCoulombSourceFormula, .stateCoulombSetup, .supplyCoulombCalculation]

def coulombEffectiveRangeDependencySteps : List StepId :=
  [.deriveCoulombResult] ++ coulombSourceFormulaDependencySteps ++
    [.supplyCoulombRangeReplacement, .supplyCoulombIdentification]

def coulombNeutralizationDependencySteps : List StepId :=
  [.deriveCoulombNeutralization] ++ coulombEffectiveRangeDependencySteps ++ [.supplyCoulombNeutralization]

def coulombThresholdDependencySteps : List StepId :=
  [.deriveCoulombThreshold, .stateCoulombThresholdSetup, .supplyCoulombThresholdRegularity]

def protonExperimentDependencySteps : List StepId :=
  [.deriveProtonResult] ++ coulombEffectiveRangeDependencySteps ++
    [.stateProtonSetup, .supplyProtonFit, .assessHighEnergyData]

def weightedChargeDependencySteps : List StepId :=
  [.deriveChargeWeightedResult, .stateChargeSetup, .supplyChargeWeightedCalculation]

def chargeEstimateDependencySteps : List StepId :=
  [.deriveChargeEstimate] ++ weightedChargeDependencySteps ++ protonExperimentDependencySteps ++
    [.supplyChargeReadoutCalculation]

def qualifiedChargeComparisonDependencySteps : List StepId :=
  [.deriveChargeResult] ++ chargeEstimateDependencySteps ++ qualifiedSingletRangeDependencySteps ++
    [.supplyChargeCalculation, .interpretChargeDependence]

def chargeShapeDependencySteps : List StepId :=
  [.deriveChargeShapeAssessment, .stateChargeShapeExpectation, .supplyChargeShapeErrorBudget]

def completeScopedPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveNeutralResult, .stateNeutralSetup,
    .supplyNeutralCalculation, .deriveNeutralRadialFormulaReadout,
    .supplyNeutralRadialFormulaCalculation, .deriveEffectiveRangeResult,
    .stateApproximationSetup, .supplyReductionCalculation,
    .supplyEffectiveRangeIdentification, .deriveCrossSectionAssessment,
    .stateCrossSectionSetup, .supplyCrossSectionCalculation,
    .supplyCrossSectionInterpretation, .deriveAccuracyResult,
    .supplyCorrectionCalculation, .interpretCurvatureDiagnostic,
    .interpretShapeSensitivity, .deriveTripletResult, .stateTripletSetup,
    .supplyTripletCalculation, .deriveSingletAssessment,
    .stateSingletLimitation, .supplySingletBorrowing,
    .deriveCoulombResult, .deriveCoulombSourceFormula, .stateCoulombSetup,
    .supplyCoulombCalculation, .supplyCoulombRangeReplacement, .supplyCoulombIdentification,
    .deriveCoulombNeutralization, .supplyCoulombNeutralization,
    .deriveCoulombThreshold, .stateCoulombThresholdSetup, .supplyCoulombThresholdRegularity,
    .deriveProtonResult, .stateProtonSetup, .supplyProtonFit,
    .assessHighEnergyData, .deriveChargeResult, .stateChargeSetup,
    .deriveChargeWeightedResult, .supplyChargeWeightedCalculation, .deriveChargeEstimate, .supplyChargeReadoutCalculation,
    .supplyChargeCalculation, .interpretChargeDependence,
    .deriveChargeShapeAssessment, .stateChargeShapeExpectation, .supplyChargeShapeErrorBudget,
    .stateScopeQualifications]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .neutralSetup, expectedSteps := [.stateNeutralSetup] },
   { claim := .neutralCalculation,
     expectedSteps := [.supplyNeutralCalculation] },
   { claim := .neutralFormulaCalculation,
     expectedSteps := [.supplyNeutralRadialFormulaCalculation] },
   { claim := .neutralFormulaReadout,
     expectedSteps := neutralFormulaReadoutDependencySteps },
   { claim := .neutralResult,
     expectedSteps := exactNeutralComparisonDependencySteps },
   { claim := .approximationSetup,
     expectedSteps := [.stateApproximationSetup] },
   { claim := .reductionCalculation,
     expectedSteps := [.supplyReductionCalculation] },
   { claim := .effectiveRangeIdentification,
     expectedSteps := [.supplyEffectiveRangeIdentification] },
   { claim := .effectiveRangeResult,
     expectedSteps := effectiveRangeReductionDependencySteps },
   { claim := .crossSectionSetup,
     expectedSteps := [.stateCrossSectionSetup] },
   { claim := .crossSectionCalculation,
     expectedSteps := [.supplyCrossSectionCalculation] },
   { claim := .crossSectionInterpretation,
     expectedSteps := [.supplyCrossSectionInterpretation] },
   { claim := .crossSectionResult,
     expectedSteps := observableCrossSectionDependencySteps },
   { claim := .crossSectionFormula,
     expectedSteps := [.deriveCrossSectionFormula] ++
       observableCrossSectionDependencySteps },
   { claim := .correctionCalculation,
     expectedSteps := [.supplyCorrectionCalculation] },
   { claim := .curvatureDiagnostic,
     expectedSteps := [.interpretCurvatureDiagnostic] },
   { claim := .shapeInterpretation,
     expectedSteps := [.interpretShapeSensitivity] },
   { claim := .accuracyResult,
     expectedSteps := accuracyAndShapeDependencySteps },
   { claim := .tripletSetup, expectedSteps := [.stateTripletSetup] },
   { claim := .tripletCalculation,
     expectedSteps := [.supplyTripletCalculation] },
   { claim := .singletLimitation,
     expectedSteps := [.stateSingletLimitation] },
   { claim := .singletBorrowing,
     expectedSteps := [.supplySingletBorrowing] },
   { claim := .singletAssessment,
     expectedSteps := qualifiedSingletRangeDependencySteps },
   { claim := .tripletResult,
     expectedSteps := tripletExtractionDependencySteps },
   { claim := .coulombSetup, expectedSteps := [.stateCoulombSetup] },
   { claim := .coulombCalculation,
     expectedSteps := [.supplyCoulombCalculation] },
   { claim := .coulombSourceFormula,
     expectedSteps := coulombSourceFormulaDependencySteps },
   { claim := .coulombRangeReplacement,
     expectedSteps := [.supplyCoulombRangeReplacement] },
   { claim := .coulombIdentification,
     expectedSteps := [.supplyCoulombIdentification] },
   { claim := .coulombResult,
     expectedSteps := coulombEffectiveRangeDependencySteps },
   { claim := .coulombNeutralizationCalculation,
     expectedSteps := [.supplyCoulombNeutralization] },
   { claim := .coulombNeutralizationResult,
     expectedSteps := coulombNeutralizationDependencySteps },
   { claim := .coulombThresholdSetup,
     expectedSteps := [.stateCoulombThresholdSetup] },
   { claim := .coulombThresholdRegularity,
     expectedSteps := [.supplyCoulombThresholdRegularity] },
   { claim := .coulombThresholdResult,
     expectedSteps := coulombThresholdDependencySteps },
   { claim := .protonSetup, expectedSteps := [.stateProtonSetup] },
   { claim := .protonFit, expectedSteps := [.supplyProtonFit] },
   { claim := .highEnergyAssessment,
     expectedSteps := [.assessHighEnergyData] },
   { claim := .protonResult,
     expectedSteps := protonExperimentDependencySteps },
   { claim := .chargeSetup, expectedSteps := [.stateChargeSetup] },
   { claim := .chargeWeightedCalculation, expectedSteps := [.supplyChargeWeightedCalculation] },
   { claim := .chargeWeightedResult, expectedSteps := weightedChargeDependencySteps },
   { claim := .chargeReadoutCalculation, expectedSteps := [.supplyChargeReadoutCalculation] },
   { claim := .chargeEstimateResult, expectedSteps := chargeEstimateDependencySteps },
   { claim := .chargeCalculation,
     expectedSteps := [.supplyChargeCalculation] },
   { claim := .chargeInterpretation,
     expectedSteps := [.interpretChargeDependence] },
   { claim := .chargeResult,
     expectedSteps := qualifiedChargeComparisonDependencySteps },
   { claim := .chargeShapeExpectation, expectedSteps := [.stateChargeShapeExpectation] },
   { claim := .chargeShapeErrorBudget, expectedSteps := [.supplyChargeShapeErrorBudget] },
   { claim := .chargeShapeResult, expectedSteps := chargeShapeDependencySteps },
   { claim := .scopeQualifications,
     expectedSteps := [.stateScopeQualifications] },
   { claim := .completeResult,
     expectedSteps := completeScopedPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .neutralSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .neutralCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .neutralFormulaCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .neutralFormulaReadout,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .neutralResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .approximationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .reductionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .effectiveRangeIdentification,
     expectedStatuses := [.interpretiveInference] },
   { claim := .effectiveRangeResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .interpretiveInference] },
   { claim := .crossSectionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .crossSectionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .crossSectionInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .crossSectionResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .interpretiveInference] },
   { claim := .crossSectionFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .interpretiveInference] },
   { claim := .correctionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .curvatureDiagnostic,
     expectedStatuses := [.interpretiveInference] },
   { claim := .shapeInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .accuracyResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .interpretiveInference] },
   { claim := .tripletSetup, expectedStatuses := [.importedResult] },
   { claim := .tripletCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .singletLimitation,
     expectedStatuses := [.importedResult] },
   { claim := .singletBorrowing,
     expectedStatuses := [.interpretiveInference] },
   { claim := .singletAssessment,
     expectedStatuses := [.interpretiveInference, .importedResult] },
   { claim := .tripletResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .interpretiveInference, .importedResult] },
   { claim := .coulombSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .coulombCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .coulombSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .coulombRangeReplacement,
     expectedStatuses := [.controlledApproximation] },
   { claim := .coulombIdentification,
     expectedStatuses := [.interpretiveInference] },
   { claim := .coulombResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple,
       .paperDerivation, .interpretiveInference] },
   { claim := .coulombNeutralizationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .coulombNeutralizationResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple,
       .paperDerivation, .interpretiveInference] },
   { claim := .coulombThresholdSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .coulombThresholdRegularity,
     expectedStatuses := [.importedResult] },
   { claim := .coulombThresholdResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .protonSetup, expectedStatuses := [.importedResult] },
   { claim := .protonFit, expectedStatuses := [.paperDerivation] },
   { claim := .highEnergyAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .protonResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .interpretiveInference, .importedResult,
       .openObligation] },
   { claim := .chargeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .chargeWeightedCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .chargeWeightedResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .chargeReadoutCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .chargeEstimateResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple,
       .interpretiveInference, .importedResult, .openObligation] },
   { claim := .chargeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .chargeInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .chargeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .controlledApproximation, .physicalPrinciple, .importedResult,
       .openObligation] },
   { claim := .chargeShapeExpectation, expectedStatuses := [.authorExpectation] },
   { claim := .chargeShapeErrorBudget, expectedStatuses := [.controlledApproximation] },
   { claim := .chargeShapeResult, expectedStatuses := [.paperDerivation, .authorExpectation, .controlledApproximation] },
   { claim := .scopeQualifications,
     expectedStatuses := [.deferredCalculation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .interpretiveInference,
       .importedResult, .openObligation, .authorExpectation, .deferredCalculation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .neutralComparison, expectedRoutes := [] },
   { route := .effectiveRangeReduction,
     expectedRoutes := [.neutralComparison] },
   { route := .neutralCrossSection,
     expectedRoutes := [.effectiveRangeReduction] },
   { route := .accuracyAndShape,
     expectedRoutes := [.effectiveRangeReduction] },
   { route := .tripletExtraction,
     expectedRoutes := [.effectiveRangeReduction] },
   { route := .singletRangeQualification, expectedRoutes := [] },
   { route := .coulombComparison, expectedRoutes := [] },
   { route := .coulombTheory, expectedRoutes := [.coulombComparison] },
   { route := .coulombNeutralization, expectedRoutes := [.coulombComparison, .coulombTheory] },
   { route := .coulombThreshold, expectedRoutes := [] },
   { route := .protonExperiment,
     expectedRoutes := [.coulombTheory] },
   { route := .chargeWeightedComparison, expectedRoutes := [] },
   { route := .chargeEstimate, expectedRoutes := [.chargeWeightedComparison, .coulombComparison, .protonExperiment] },
   { route := .chargeComparison,
     expectedRoutes := [.chargeEstimate, .protonExperiment, .singletRangeQualification] },
   { route := .chargeShapeAssessment, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.neutralComparison, .effectiveRangeReduction,
       .neutralCrossSection, .accuracyAndShape, .tripletExtraction,
       .singletRangeQualification, .coulombComparison, .coulombTheory,
       .coulombNeutralization, .coulombThreshold, .protonExperiment,
       .chargeWeightedComparison, .chargeEstimate, .chargeComparison, .chargeShapeAssessment] }]

open EffectiveRangeFramework.Countermodels
open CoulombChargeComparison MeasureTheory Set
open CoulombEmpiricalFit.CurveControls

inductive BoundaryId where
  | actualRadialEquationsNotAsymptoticBoundaryLimit
  | controlledRangeReplacementNotExactPhaseLaw
  | continuousZeroEnergyRangeNotUniformQuarticAccuracy
  | namedNeutralCrossSectionNotPrintedEquationSeventeen
  | equationSeventeenNotPhysicalWithoutPositiveWaveNumber
  | equationSeventeenNotMaximumWithoutVanishingPhase
  | physicalPhaseWithoutWaveSquareNotSineSquaredFormula
  | physicalWaveSquareWithoutPhaseReadoutNotSineSquaredFormula
  | selectedBoundStateNotPrintedEquationNineteen
  | decayingComparisonNotRegularInteriorWave
  | additiveCoulombFunctionNotPenetrationOnlyPhase
  | dimensionlessSourcePlotNotReducedPhase
  | logarithmicCancellationNotFiniteIndividualDerivative
  | chargedPhaseControlNotExactEquality
  | energyReplacementNotCoulombNeutralization
  | penetrationSuppressionNotNuclearThresholdSuppression
  | exactComparisonIdentityNotControlledRangeReplacement
  | accurateTwoParameterLawNotPotentialShapeDetermination
  | finiteSamplesNotUniformLowEnergyAgreement
  | lowEnergyFitNotPositiveCurvature
  | lowEnergyFitNotNegativeCurvature
  | lowEnergyFitNotHighEnergyAgreement
  | laboratorySlopeNotRelativeEnergyRange
  | protonChargeCalculationNotQualifiedSingletRange
  | approximateForceEqualityNotBorrowedSingletRange
  | approximateChargeIndependenceNotExactInteractionEquality
  | phaseLawNotObservableCrossSectionCalculation
  | unitarityBoundNotControlledLowOrderTruncation
  | commonIntrinsicRangeNotSingleChannelShapeSelection
  | detailedHighEnergyDiagnosticsNotExplainedDiscrepancy
  | unweightedOverlapControlNotCoulombWeightedControl
  | smallWaveErrorsNotSmallReadoutErrorNearPole
  | firstOrderTruncationNotExactRationalReadout
  | literalTailParameterNotNeutralAsymptoticSign
  | reportedGapNotStrictTrueLengthSeparation
  | uncorrectedShapeBracketNotCorrectedBracket
  | equalDepthAndShapeNotControlWithoutCommonRange
  | equalDepthAndRangeNotControlWithoutCommonShape
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .actualRadialEquationsNotAsymptoticBoundaryLimit =>
      PaperFidelity.Separates
        (RadialComparison.FreeComparison.unmatched.SourceEquationsAt ∧
          RadialComparison.FreeComparison.unmatched.WronskianIntegralIdentitiesAt)
        (Filter.Tendsto RadialComparison.FreeComparison.unmatched.boundaryRemainder Filter.atTop (nhds 0))
  | .controlledRangeReplacementNotExactPhaseLaw =>
      PaperFidelity.Separates
        (RadialComparison.Approximation.ExactComparisonAt
            (RadialComparison.PhaseControl.quarticPhase (1 / 2)) 1
            (RadialComparison.PhaseControl.quarticRange (1 / 2)) ((1 / 2) ^ 2) ∧
          RadialComparison.Approximation.RangeReplacementAt
            (RadialComparison.PhaseControl.quarticRange (1 / 2)) 2 ((1 / 2) ^ 2) ∧
          RadialComparison.Approximation.PhaseApproximationAt
            (RadialComparison.PhaseControl.quarticPhase (1 / 2)) 1 2 ((1 / 2) ^ 2) ((1 / 2) ^ 2))
        (RadialComparison.PhaseControl.quarticPhase (1 / 2) =
          RadialComparison.Approximation.twoParameterPhase 1 2 ((1 / 2) ^ 2))
  | .continuousZeroEnergyRangeNotUniformQuarticAccuracy =>
      PaperFidelity.Separates
        (Continuous RadialComparison.PhaseControl.slowRange ∧
          RadialComparison.PhaseControl.slowRange 0 = 2 ∧
            ∀ momentum, 0 <= momentum ->
              RadialComparison.Approximation.ExactComparisonAt
                (RadialComparison.PhaseControl.cubicPhase momentum) 1
                (RadialComparison.PhaseControl.slowRange momentum) (momentum ^ 2) ∧
              RadialComparison.Approximation.RangeReplacementAt
                (RadialComparison.PhaseControl.slowRange momentum) 2 momentum)
        (RadialComparison.Approximation.UniformQuarticPhaseErrorAt RadialComparison.PhaseControl.cubicPhase 1 2)
  | .namedNeutralCrossSectionNotPrintedEquationSeventeen =>
      PaperFidelity.Separates
        (hasNamedNeutralCrossSectionCalculation
          wrongEquationSeventeenCrossSectionModel)
        (retainsEquationSeventeenCrossSectionValue
          wrongEquationSeventeenCrossSectionModel)
  | .equationSeventeenNotPhysicalWithoutPositiveWaveNumber =>
      PaperFidelity.Separates
        (retainsEquationSeventeenCrossSectionValue
          zeroWaveNumberEquationSeventeenModel)
        (hasPositiveWaveNumberAndCrossSection
          zeroWaveNumberEquationSeventeenModel)
  | .equationSeventeenNotMaximumWithoutVanishingPhase =>
      PaperFidelity.Separates
        (hasPositiveWaveNumberAndCrossSection
            nonzeroPhaseBelowUnitarityMaximumModel ∧
          retainsEquationSeventeenCrossSectionValue
            nonzeroPhaseBelowUnitarityMaximumModel)
        (saturatesNeutralUnitarityMaximum
          nonzeroPhaseBelowUnitarityMaximumModel)
  | .physicalPhaseWithoutWaveSquareNotSineSquaredFormula =>
      PaperFidelity.Separates
        (inconsistentWaveSquareWithExactDenominatorFormula.HasPositiveScatteringDomain ∧
          inconsistentWaveSquareWithExactDenominatorFormula.RetainsDenominatorCrossSectionFormula ∧
            inconsistentWaveSquareWithExactDenominatorFormula.HasPhysicalPhaseFunction)
        (inconsistentWaveSquareWithExactDenominatorFormula.HasPhysicalWaveSquare ∧
          inconsistentWaveSquareWithExactDenominatorFormula.RetainsSineSquaredCrossSectionFormula)
  | .physicalWaveSquareWithoutPhaseReadoutNotSineSquaredFormula =>
      PaperFidelity.Separates
        (inconsistentPhaseFunctionWithExactDenominatorFormula.HasPositiveScatteringDomain ∧
          inconsistentPhaseFunctionWithExactDenominatorFormula.RetainsDenominatorCrossSectionFormula ∧
            inconsistentPhaseFunctionWithExactDenominatorFormula.HasPhysicalWaveSquare)
        (inconsistentPhaseFunctionWithExactDenominatorFormula.HasPhysicalPhaseFunction ∧
          inconsistentPhaseFunctionWithExactDenominatorFormula.RetainsSineSquaredCrossSectionFormula)
  | .selectedBoundStateNotPrintedEquationNineteen =>
      PaperFidelity.Separates
        boundStateWithoutEquationNineteen.HasSelectedBoundState
        boundStateWithoutEquationNineteen.RetainsEquationNineteen
  | .decayingComparisonNotRegularInteriorWave =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.NeutralBoundState.Countermodels.decayingComparison.NonvacuousBoundMode
        PhysicsLogic.Framework.NeutralBoundState.Countermodels.decayingComparison.RegularAtOrigin
  | .additiveCoulombFunctionNotPenetrationOnlyPhase =>
      PaperFidelity.Separates
        (0 < CoulombComparison.modifiedPhase 1 1 (Real.pi / 2) ∧
          CoulombComparison.penetrationSquared (CoulombComparison.eta 1 1) *
            (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) = 0)
        (CoulombComparison.modifiedPhase 1 1 (Real.pi / 2) =
          CoulombComparison.penetrationSquared (CoulombComparison.eta 1 1) *
            (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)))
  | .dimensionlessSourcePlotNotReducedPhase =>
      PaperFidelity.Separates
        (0 < CoulombComparison.sourceF 2 (1 / 2) (Real.pi / 2))
        (CoulombComparison.sourceF 2 (1 / 2) (Real.pi / 2) =
          CoulombComparison.modifiedPhase 2 (1 / 2) (Real.pi / 2))
  | .logarithmicCancellationNotFiniteIndividualDerivative =>
      PaperFidelity.Separates
        (CoulombComparison.leadingComparison 1 0 0 = 1 ∧
          CoulombComparison.leadingComparison 1 2 0 = 1 ∧
          ∀ radius : Real, 0 < radius →
            deriv (CoulombComparison.leadingComparison 1 2) radius -
              deriv (CoulombComparison.leadingComparison 1 0) radius = 2)
        (∃ value : Real, Filter.Tendsto (deriv (CoulombComparison.leadingComparison 1 0))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds value))
  | .chargedPhaseControlNotExactEquality =>
      PaperFidelity.Separates
        (RadialComparison.Approximation.ExactComparisonAt CoulombComparison.ErrorDiagnostics.phase 0
            CoulombComparison.ErrorDiagnostics.chargedRange 1 ∧
          RadialComparison.Approximation.RangeReplacementAt CoulombComparison.ErrorDiagnostics.chargedRange
            CoulombComparison.ErrorDiagnostics.shiftedRange 1 ∧
          RadialComparison.Approximation.PhaseApproximationAt CoulombComparison.ErrorDiagnostics.phase 0
            CoulombComparison.ErrorDiagnostics.shiftedRange 1 1)
        (CoulombComparison.ErrorDiagnostics.phase = RadialComparison.Approximation.twoParameterPhase 0
          CoulombComparison.ErrorDiagnostics.shiftedRange 1)
  | .energyReplacementNotCoulombNeutralization =>
      PaperFidelity.Separates
        (RadialComparison.Approximation.RangeReplacementAt CoulombComparison.ErrorDiagnostics.chargedRange
            CoulombComparison.ErrorDiagnostics.chargedRange 0 ∧
          RadialComparison.Approximation.RangeReplacementAt CoulombComparison.ErrorDiagnostics.chargedRange
            CoulombComparison.ErrorDiagnostics.shiftedRange 1 ∧
          RadialComparison.Approximation.PhaseApproximationAt CoulombComparison.ErrorDiagnostics.phase 0
            CoulombComparison.ErrorDiagnostics.shiftedRange 1 (0 + 1))
        (RadialComparison.Approximation.PhaseApproximationAt CoulombComparison.ErrorDiagnostics.phase 0
          CoulombComparison.ErrorDiagnostics.shiftedRange 1 0)
  | .penetrationSuppressionNotNuclearThresholdSuppression =>
      PaperFidelity.Separates
        (Filter.Tendsto CoulombComparison.penetrationSquared Filter.atTop (nhds 0) ∧
          ∀ parameter : Real, 0 < parameter → CoulombComparison.ThresholdData.resonantDiagnostic.PhysicalAt parameter)
        (Filter.Tendsto CoulombComparison.ThresholdData.resonantDiagnostic.nuclearPartialWaveStrength
          Filter.atTop (nhds 0))
  | .exactComparisonIdentityNotControlledRangeReplacement =>
      PaperFidelity.Separates
        exactComparisonWithoutReplacement.ExactComparisonIdentity
        exactComparisonWithoutReplacement.ControlledLowEnergyReplacement
  | .accurateTwoParameterLawNotPotentialShapeDetermination =>
      PaperFidelity.Separates
        accurateLawWithoutShapeResolution.AccurateTwoParameterLaw
        accurateLawWithoutShapeResolution.PotentialShapeResolved
  | .finiteSamplesNotUniformLowEnergyAgreement =>
      PaperFidelity.Separates
        (PhysicalCurve controlParameters sampledCurve ∧ (sampleData sampledCurve).FiniteSampleRangeResult)
        (ControlledFitOn (sourceCurve controlParameters sampledCurve) fittedLine (Ioc 0 1) (1 / 10))
  | .lowEnergyFitNotPositiveCurvature =>
      PaperFidelity.Separates
        (PhysicalCurve controlParameters (curvedPlot (-1 / 10)) ∧
          ControlledFitOn (sourceCurve controlParameters (curvedPlot (-1 / 10))) fittedLine (Ioc 0 1) (1 / 10))
        (0 < deriv (deriv (sourceCurve controlParameters (curvedPlot (-1 / 10)))) (1 / 2))
  | .lowEnergyFitNotNegativeCurvature =>
      PaperFidelity.Separates
        (PhysicalCurve controlParameters (curvedPlot (1 / 10)) ∧
          ControlledFitOn (sourceCurve controlParameters (curvedPlot (1 / 10))) fittedLine (Ioc 0 1) (1 / 10))
        (deriv (deriv (sourceCurve controlParameters (curvedPlot (1 / 10)))) (1 / 2) < 0)
  | .lowEnergyFitNotHighEnergyAgreement =>
      PaperFidelity.Separates
        (PhysicalCurve controlParameters (curvedPlot (1 / 10)) ∧
          ControlledFitOn (sourceCurve controlParameters (curvedPlot (1 / 10))) fittedLine (Ioc 0 1) (1 / 10))
        (|sourceCurve controlParameters (curvedPlot (1 / 10)) 4 - fittedLine 4| ≤ (1 / 10 : Real))
  | .laboratorySlopeNotRelativeEnergyRange =>
      PaperFidelity.Separates
        (PhysicalCurve controlParameters fittedLine ∧ (sampleData fittedLine).FiniteSampleRangeResult)
        ((sampleData fittedLine).rangeEstimate = relativeEnergyRangeEstimate (sampleData fittedLine))
  | .protonChargeCalculationNotQualifiedSingletRange =>
      PaperFidelity.Separates
        protonCalculationWithoutSingletQualification.ProtonChargeCalculation
        protonCalculationWithoutSingletQualification.SingletRangeQualified
  | .approximateForceEqualityNotBorrowedSingletRange =>
      PaperFidelity.Separates
        approximateForceEqualityWithoutBorrowedRange.ApproximateSingletForceEquality
        approximateForceEqualityWithoutBorrowedRange.BorrowedRange
  | .approximateChargeIndependenceNotExactInteractionEquality =>
      PaperFidelity.Separates
        (PotentialParameters.slightlyShallowerSquare.RelativeDifferenceAt PotentialParameters.shortSquare (3 / 100))
        (∀ radius : Real, 0 < radius ->
          PotentialParameters.slightlyShallowerSquare.value radius = PotentialParameters.shortSquare.value radius)
  | .phaseLawNotObservableCrossSectionCalculation =>
      PaperFidelity.Separates
        phaseLawWithoutCrossSection.PhaseLawAvailable
        phaseLawWithoutCrossSection.ObservableCrossSectionCalculationAvailable
  | .unitarityBoundNotControlledLowOrderTruncation =>
      PaperFidelity.Separates
        unitarityBoundWithoutControlledTruncation.UnitarityBoundRetained
        unitarityBoundWithoutControlledTruncation.TwoParameterTruncationControlled
  | .commonIntrinsicRangeNotSingleChannelShapeSelection =>
      PaperFidelity.Separates
        commonRangeWithoutSingleChannelShape.PermitsCommonIntrinsicRange
        commonRangeWithoutSingleChannelShape.SelectedBySingleChannelEnergyDependence
  | .detailedHighEnergyDiagnosticsNotExplainedDiscrepancy =>
      PaperFidelity.Separates
        (unexplainedHighEnergyDiagnostic.ObservedDirection ∧
          unexplainedHighEnergyDiagnostic.ExceedsSquareWell ∧
            unexplainedHighEnergyDiagnostic.TensorExplanationExcluded)
        unexplainedHighEnergyDiagnostic.DiscrepancyExplained
  | .unweightedOverlapControlNotCoulombWeightedControl =>
      let error := WeightedErrorControl.extendedError (1 / 120)
      PaperFidelity.Separates
        (Continuous error ∧ error 0 = 0 ∧ Integrable error ∧
          Integrable (fun radius => error radius / radius) ∧
          (∫ radius in Ioi (0 : Real), |error radius|) ≤ 1 / 120)
        ((∫ radius in Ioi (0 : Real), |error radius / radius|) ≤ 1 / 120)
  | .smallWaveErrorsNotSmallReadoutErrorNearPole =>
      PaperFidelity.Separates
        (Continuous (ReadoutDiagnostics.curve (1 / 100)) ∧ Continuous (ReadoutDiagnostics.curve (1 / 50)) ∧
          ReadoutDiagnostics.curve (1 / 100) 0 = 1 ∧ ReadoutDiagnostics.curve (1 / 50) 0 = 1 ∧
          |(ReadoutDiagnostics.point (1 / 100)).value - (ReadoutDiagnostics.point (1 / 50)).value| = 1 / 100 ∧
          |(ReadoutDiagnostics.point (1 / 100)).slope - (ReadoutDiagnostics.point (1 / 50)).slope| = 1 / 50 ∧
          0 < (ReadoutDiagnostics.point (1 / 100)).denominator 1 ∧ 0 < (ReadoutDiagnostics.point (1 / 50)).denominator 1)
        (|(ReadoutDiagnostics.point (1 / 100)).reciprocalLength 1 -
          (ReadoutDiagnostics.point (1 / 50)).reciprocalLength 1| ≤ 1)
  | .firstOrderTruncationNotExactRationalReadout =>
      let estimate := ReadoutDiagnostics.truncatedEstimate
      PaperFidelity.Separates
        (0 < estimate.bohrRadius ∧ 0 < estimate.cutoff ∧
          estimate.point.denominator estimate.cutoff = 23 / 25 ∧
          estimate.point.reciprocalLength estimate.cutoff = 5 / 23 ∧ estimate.firstOrderLength = 1 / 5)
        (estimate.point.reciprocalLength estimate.cutoff = estimate.firstOrderLength)
  | .literalTailParameterNotNeutralAsymptoticSign =>
      PaperFidelity.Separates (TailProfile.MatchesNeutralAt 1 (-(1 / 4)) (1 / 4))
        (TailProfile.MatchesNeutralAt 1 (1 / 4) (1 / 4))
  | .reportedGapNotStrictTrueLengthSeparation =>
      PaperFidelity.Separates ReadoutDiagnostics.overlappingErrors.NonStrictlySeparatedAt
        (ReadoutDiagnostics.overlappingErrors.actual ≠ ReadoutDiagnostics.overlappingErrors.neutral)
  | .uncorrectedShapeBracketNotCorrectedBracket =>
      PaperFidelity.Separates (ReportedComparison.InSourceShapeBracket (-(13 / 25)))
        (ReportedComparison.InCorrectedBracket (-(13 / 25)))
  | .equalDepthAndShapeNotControlWithoutCommonRange =>
      PaperFidelity.Separates
        (PotentialParameters.shortSquare.PhysicalAt ∧ PotentialParameters.longSquare.PhysicalAt ∧
          PotentialParameters.shortSquare.depth = PotentialParameters.longSquare.depth ∧
          PotentialParameters.shortSquare.shape = PotentialParameters.longSquare.shape)
        (PotentialParameters.shortSquare.RelativeDifferenceAt PotentialParameters.longSquare (1 / 10))
  | .equalDepthAndRangeNotControlWithoutCommonShape =>
      PaperFidelity.Separates
        (PotentialParameters.shortSquare.PhysicalAt ∧ PotentialParameters.gaussian.PhysicalAt ∧
          PotentialParameters.shortSquare.depth = PotentialParameters.gaussian.depth ∧
          PotentialParameters.shortSquare.range = PotentialParameters.gaussian.range)
        (PotentialParameters.shortSquare.RelativeDifferenceAt PotentialParameters.gaussian (1 / 10))

set_option maxRecDepth 400000 in
set_option maxHeartbeats 230000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualRadialEquationsNotAsymptoticBoundaryLimit =>
      obtain ⟨equations, identities, noLimit⟩ :=
        RadialComparison.FreeComparison.actual_free_radial_equations_do_not_supply_the_boundary_limit
      exact ⟨⟨equations, identities⟩, noLimit⟩
  | controlledRangeReplacementNotExactPhaseLaw =>
      obtain ⟨comparison, replacement, approximation, nonzeroError⟩ :=
        RadialComparison.PhaseControl.controlled_replacement_does_not_erase_the_actual_phase_remainder
      exact ⟨⟨comparison, replacement, approximation⟩, nonzeroError⟩
  | continuousZeroEnergyRangeNotUniformQuarticAccuracy =>
      obtain ⟨continuous, zeroValue, comparison, noQuartic⟩ :=
        RadialComparison.PhaseControl.continuity_and_zero_energy_agreement_do_not_supply_quartic_accuracy
      exact ⟨⟨continuous, zeroValue, comparison⟩, noQuartic⟩
  | namedNeutralCrossSectionNotPrintedEquationSeventeen =>
      exact
        named_neutral_cross_section_does_not_supply_equation_seventeen_formula
  | equationSeventeenNotPhysicalWithoutPositiveWaveNumber =>
      exact equation_seventeen_without_positive_wave_number_is_not_physical
  | equationSeventeenNotMaximumWithoutVanishingPhase =>
      exact equation_seventeen_without_zero_phase_does_not_reach_maximum
  | physicalPhaseWithoutWaveSquareNotSineSquaredFormula =>
      obtain ⟨domain, noSquare, _noSineFormula⟩ :=
        exact_phase_function_without_wave_square_does_not_supply_sine_squared_formula
      exact ⟨domain, fun contradiction => noSquare contradiction.1⟩
  | physicalWaveSquareWithoutPhaseReadoutNotSineSquaredFormula =>
      obtain ⟨domain, noPhase, _noSineFormula⟩ :=
        exact_wave_square_without_phase_readout_does_not_supply_sine_squared_formula
      exact ⟨domain, fun contradiction => noPhase contradiction.1⟩
  | selectedBoundStateNotPrintedEquationNineteen =>
      exact bound_state_label_does_not_supply_equation_nineteen
  | decayingComparisonNotRegularInteriorWave =>
      exact PhysicsLogic.Framework.NeutralBoundState.Countermodels.normalized_decaying_comparison_is_not_a_regular_interior_wave
  | additiveCoulombFunctionNotPenetrationOnlyPhase =>
      have witness := CoulombComparison.omitting_the_additive_coulomb_function_changes_the_phase
      refine ⟨witness, ?_⟩
      intro same
      rw [same, witness.2] at witness
      exact lt_irrefl _ witness.1
  | dimensionlessSourcePlotNotReducedPhase =>
      exact CoulombComparison.the_dimensionless_plot_is_not_the_inverse_length_phase
  | logarithmicCancellationNotFiniteIndividualDerivative =>
      obtain ⟨first, second, cancellation, _divergence, noLimit⟩ :=
        CoulombComparison.each_actual_leading_derivative_diverges_but_their_difference_is_finite
      exact ⟨⟨first, second, cancellation⟩, noLimit⟩
  | chargedPhaseControlNotExactEquality =>
      obtain ⟨comparison, replacement, controlled, notExact⟩ :=
        CoulombComparison.ErrorDiagnostics.a_controlled_charged_phase_error_need_not_be_zero
      exact ⟨⟨comparison, replacement, controlled⟩, notExact⟩
  | energyReplacementNotCoulombNeutralization =>
      obtain ⟨energy, neutralization, combined, notEnergyOnly⟩ :=
        CoulombComparison.ErrorDiagnostics.exact_energy_replacement_does_not_remove_the_neutralization_error
      exact ⟨⟨energy, neutralization, combined⟩, notEnergyOnly⟩
  | penetrationSuppressionNotNuclearThresholdSuppression =>
      obtain ⟨penetration, physical, noSuppression⟩ :=
        CoulombComparison.ThresholdData.an_exponentially_small_penetration_factor_does_not_by_itself_suppress_nuclear_scattering
      exact ⟨⟨penetration, physical⟩, noSuppression⟩
  | exactComparisonIdentityNotControlledRangeReplacement =>
      exact exact_comparison_identity_does_not_supply_low_energy_replacement
  | accurateTwoParameterLawNotPotentialShapeDetermination =>
      exact accurate_two_parameter_law_does_not_determine_potential_shape
  | finiteSamplesNotUniformLowEnergyAgreement =>
      obtain ⟨fit, noUniformControl⟩ := finite_fitting_and_validation_do_not_control_an_unsampled_low_energy
      exact ⟨⟨each_control_curve_has_positive_energy_phase_calibration _, fit⟩, noUniformControl⟩
  | lowEnergyFitNotPositiveCurvature =>
      have controls := low_energy_fit_tolerance_does_not_select_the_actual_curvature_sign
        controlParameters the_control_has_positive_parameters_and_an_actual_laboratory_energy.1
      exact ⟨⟨each_control_curve_has_positive_energy_phase_calibration _, controls.2.1⟩,
        not_lt_of_ge controls.2.2.2.le⟩
  | lowEnergyFitNotNegativeCurvature =>
      have controls := low_energy_fit_tolerance_does_not_select_the_actual_curvature_sign
        controlParameters the_control_has_positive_parameters_and_an_actual_laboratory_energy.1
      exact ⟨⟨each_control_curve_has_positive_energy_phase_calibration _, controls.1⟩,
        not_lt_of_ge controls.2.2.1.le⟩
  | lowEnergyFitNotHighEnergyAgreement =>
      obtain ⟨fit, departure⟩ := a_controlled_low_energy_line_does_not_supply_higher_energy_agreement
        controlParameters the_control_has_positive_parameters_and_an_actual_laboratory_energy.1
      exact ⟨⟨each_control_curve_has_positive_energy_phase_calibration _, fit⟩, not_le_of_gt departure⟩
  | laboratorySlopeNotRelativeEnergyRange =>
      obtain ⟨fit, different⟩ := the_measured_laboratory_slope_does_not_have_the_relative_energy_range
      exact ⟨⟨each_control_curve_has_positive_energy_phase_calibration _, fit⟩, different⟩
  | protonChargeCalculationNotQualifiedSingletRange =>
      exact proton_charge_calculation_does_not_supply_singlet_range_qualification
  | approximateForceEqualityNotBorrowedSingletRange =>
      exact approximate_singlet_force_equality_does_not_supply_borrowed_range
  | approximateChargeIndependenceNotExactInteractionEquality =>
      exact approximate_charge_independence_does_not_establish_exact_equality
  | phaseLawNotObservableCrossSectionCalculation =>
      exact a_phase_law_does_not_supply_the_observable_cross_section_calculation
  | unitarityBoundNotControlledLowOrderTruncation =>
      exact
        a_unitarity_bound_does_not_license_the_low_order_truncation_at_its_maximum
  | commonIntrinsicRangeNotSingleChannelShapeSelection =>
      exact
        cross_channel_range_compatibility_does_not_select_a_shape_from_one_channel
  | detailedHighEnergyDiagnosticsNotExplainedDiscrepancy =>
      exact
        ⟨⟨detailed_high_energy_diagnostics_can_leave_the_discrepancy_unexplained.1,
            detailed_high_energy_diagnostics_can_leave_the_discrepancy_unexplained.2.1,
            detailed_high_energy_diagnostics_can_leave_the_discrepancy_unexplained.2.2.1⟩,
          detailed_high_energy_diagnostics_can_leave_the_discrepancy_unexplained.2.2.2⟩
  | unweightedOverlapControlNotCoulombWeightedControl =>
      obtain ⟨continuous, origin, integrable, weightedIntegrable, unweighted, noWeighted⟩ :=
        WeightedErrorControl.a_global_unweighted_error_bound_does_not_supply_the_same_coulomb_weighted_bound
      exact ⟨⟨continuous, origin, integrable, weightedIntegrable, unweighted⟩, noWeighted⟩
  | smallWaveErrorsNotSmallReadoutErrorNearPole =>
      obtain ⟨first, second, firstOrigin, secondOrigin, valueError, slopeError, firstDenom, secondDenom, noSmall⟩ :=
        ReadoutDiagnostics.small_wave_errors_need_not_give_a_small_inverse_length_error_near_a_pole
      exact ⟨⟨first, second, firstOrigin, secondOrigin, valueError, slopeError, firstDenom, secondDenom⟩, noSmall⟩
  | firstOrderTruncationNotExactRationalReadout =>
      obtain ⟨bohr, radius, denominator, readout, firstOrder, notExact⟩ :=
        ReadoutDiagnostics.the_source_first_order_truncation_can_have_a_nonzero_remainder
      exact ⟨⟨bohr, radius, denominator, readout, firstOrder⟩, notExact⟩
  | literalTailParameterNotNeutralAsymptoticSign =>
      exact ReadoutDiagnostics.reparameterizing_the_tail_sign_matches_but_literal_parameter_reuse_does_not
  | reportedGapNotStrictTrueLengthSeparation =>
      exact ReadoutDiagnostics.a_nonzero_reported_gap_with_only_nonstrict_error_separation_can_hide_equal_lengths
  | uncorrectedShapeBracketNotCorrectedBracket =>
      exact ReadoutDiagnostics.the_uncorrected_shape_bracket_does_not_supply_the_corrected_bracket
  | equalDepthAndShapeNotControlWithoutCommonRange =>
      obtain ⟨left, right, depth, shape, noBound⟩ :=
        PotentialParameters.equal_depth_and_shape_do_not_control_potentials_with_different_ranges
      exact ⟨⟨left, right, depth, shape⟩, noBound⟩
  | equalDepthAndRangeNotControlWithoutCommonShape =>
      obtain ⟨left, right, depth, range, noBound⟩ :=
        PotentialParameters.equal_depth_and_range_do_not_control_potentials_with_different_shapes
      exact ⟨⟨left, right, depth, range⟩, noBound⟩

theorem fidelity_certificate
    {T : BetheTypes}
    (context : SemanticContext T)
    (neutral : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutralComparison)
    (effectiveRange : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .effectiveRangeReduction)
    (crossSection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutralCrossSection)
    (accuracy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndShape)
    (triplet : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tripletExtraction)
    (singlet : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singletRangeQualification)
    (coulombComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombComparison)
    (coulomb : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombTheory)
    (neutralization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombNeutralization)
    (threshold : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombThreshold)
    (proton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protonExperiment)
    (weighted : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeWeightedComparison)
    (estimate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeEstimate)
    (charge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeComparison)
    (shapes : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeShapeAssessment)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | neutralComparison => exact neutral
  | effectiveRangeReduction => exact effectiveRange
  | neutralCrossSection => exact crossSection
  | accuracyAndShape => exact accuracy
  | tripletExtraction => exact triplet
  | singletRangeQualification => exact singlet
  | coulombComparison => exact coulombComparison
  | coulombTheory => exact coulomb
  | coulombNeutralization => exact neutralization
  | coulombThreshold => exact threshold
  | protonExperiment => exact proton
  | chargeWeightedComparison => exact weighted
  | chargeEstimate => exact estimate
  | chargeComparison => exact charge
  | chargeShapeAssessment => exact shapes
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Bethe1949
