import PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for BondColeEfstathiouKaiser1991

All original source claims preserve continuous resolution histories, sharp-k
Gaussian reflection, absorbing diffusion, Langevin covariance, first-passage
normalization, the distinct physically derived and literally printed equation
(3.9) expressions, unrestricted versus survival probabilities, correlated
filter first-crossing bounds, halo-particle assignment, and conditional
merger trees.

The general-filter refinement separately retains the literal signed mean
scale, canonical barrier-density versions, conditioning on past versus
current fields, and smooth versus finite-difference gradient fluxes.
Survivor-history boundaries use actual positive probability populations,
past-measurable cohort selection, and conditional endpoint and first-passage
forecasts. Assigned scalar probability contrasts are not accepted as a
realization of history dependence.

The sharp-k refinement checks actual Gaussian density derivatives, the
one-sided boundary flux and lower-end limit, and a nonconstant mass-variance
curve. Signed cumulative and positive differential mass derivatives remain
distinct from each other and from literal source typography. Four older
assigned-number tests are retired from the physical fidelity matrix; no
continuum Fourier-field or halo-catalog construction is inferred.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991

open PhysicsLogic.Logic

namespace Fidelity

open ExcursionSetFramework.Countermodels
open EquationThreeNineMassSpectrumReadout.Countermodels
open SharpKFirstPassageReadout.Countermodels
open CorrelatedFilterCrossingReadout.Countermodels
open ResolutionPrediction
open PhysicsLogic.Framework.InitialEnsemblePrediction
open ProbabilityTheory
open FirstPassage
open FirstPassage.GaussianHistories
open CrossingPoints
open GaussianCrossingRates
open SurvivalHistory
open SharpKDensity SharpKMassSpectrum
open MeasureTheory Filter
open scoped ProbabilityTheory

def excursionSetupDependencySteps : List StepId :=
  [.deriveExcursionSetup, .stateHierarchySetup, .stateThresholdMapping]

def sharpSetupDependencySteps : List StepId :=
  [.assembleSharpSetup, .deriveExcursionSetup, .stateHierarchySetup, .stateThresholdMapping,
   .stateSharpLocalSetup]

def sharpResultDependencySteps : List StepId :=
  [.deriveSharpResult, .assembleSharpSetup, .deriveExcursionSetup, .stateHierarchySetup,
   .stateThresholdMapping, .stateSharpLocalSetup, .supplySharpCalculation]

def sharedAbundanceDependencySteps : List StepId :=
  [.realizeSharedAbundance, .deriveSharpResult, .assembleSharpSetup, .deriveExcursionSetup,
   .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation]

def generalSetupDependencySteps : List StepId :=
  [.assembleGeneralSetup, .deriveExcursionSetup, .stateHierarchySetup, .stateThresholdMapping,
   .stateGeneralLocalSetup]

def generalResultDependencySteps : List StepId :=
  [.deriveGeneralResult, .assembleGeneralSetup, .deriveExcursionSetup, .stateHierarchySetup,
   .stateThresholdMapping, .stateGeneralLocalSetup, .supplyGeneralCalculation]

def simulationSetupDependencySteps : List StepId :=
  [.assembleSimulationSetup, .deriveSharpResult, .assembleSharpSetup, .deriveExcursionSetup,
   .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation, .deriveGeneralResult, .assembleGeneralSetup,
   .stateGeneralLocalSetup, .supplyGeneralCalculation, .stateSimulationLocalSetup]

def simulationResultDependencySteps : List StepId :=
  [.deriveSimulationResult, .assembleSimulationSetup, .deriveSharpResult, .assembleSharpSetup,
   .deriveExcursionSetup, .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation, .deriveGeneralResult, .assembleGeneralSetup,
   .stateGeneralLocalSetup, .supplyGeneralCalculation, .stateSimulationLocalSetup,
   .supplySimulationCalculation]

def mergerSetupDependencySteps : List StepId :=
  [.assembleMergerSetup, .deriveSharpResult, .assembleSharpSetup, .deriveExcursionSetup,
   .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation, .stateMergerLocalSetup]

def mergerResultDependencySteps : List StepId :=
  [.deriveMergerResult, .assembleMergerSetup, .deriveSharpResult, .assembleSharpSetup,
   .deriveExcursionSetup, .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation, .stateMergerLocalSetup, .supplyMergerCalculation]

def scopeDependencySteps : List StepId :=
  [.deriveQualifiedScope, .deriveSharpResult, .assembleSharpSetup, .deriveExcursionSetup,
   .stateHierarchySetup, .stateThresholdMapping, .stateSharpLocalSetup,
   .supplySharpCalculation, .deriveGeneralResult, .assembleGeneralSetup,
   .stateGeneralLocalSetup, .supplyGeneralCalculation, .deriveSimulationResult,
   .assembleSimulationSetup, .stateSimulationLocalSetup, .supplySimulationCalculation,
   .stateQualifiedScopeLocal]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveExcursionSetup, .stateHierarchySetup,
   .stateThresholdMapping, .deriveSharpResult, .assembleSharpSetup, .stateSharpLocalSetup,
   .supplySharpCalculation, .deriveGeneralResult, .assembleGeneralSetup,
   .stateGeneralLocalSetup, .supplyGeneralCalculation, .deriveSimulationResult,
   .assembleSimulationSetup, .stateSimulationLocalSetup, .supplySimulationCalculation,
   .deriveMergerResult, .assembleMergerSetup, .stateMergerLocalSetup,
   .supplyMergerCalculation, .deriveQualifiedScope, .stateQualifiedScopeLocal]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .hierarchySetup, expectedSteps := [.stateHierarchySetup] },
   { claim := .thresholdMapping, expectedSteps := [.stateThresholdMapping] },
   { claim := .excursionSetup, expectedSteps := excursionSetupDependencySteps },
   { claim := .sharpLocalSetup, expectedSteps := [.stateSharpLocalSetup] },
   { claim := .sharpSetup, expectedSteps := sharpSetupDependencySteps },
   { claim := .sharpCalculation, expectedSteps := [.supplySharpCalculation] },
   { claim := .sharpResult, expectedSteps := sharpResultDependencySteps },
   { claim := .sharedAbundance, expectedSteps := sharedAbundanceDependencySteps },
   { claim := .generalLocalSetup, expectedSteps := [.stateGeneralLocalSetup] },
   { claim := .generalSetup, expectedSteps := generalSetupDependencySteps },
   { claim := .generalCalculation, expectedSteps := [.supplyGeneralCalculation] },
   { claim := .generalResult, expectedSteps := generalResultDependencySteps },
   { claim := .simulationLocalSetup, expectedSteps := [.stateSimulationLocalSetup] },
   { claim := .simulationSetup, expectedSteps := simulationSetupDependencySteps },
   { claim := .simulationCalculation, expectedSteps := [.supplySimulationCalculation] },
   { claim := .simulationResult, expectedSteps := simulationResultDependencySteps },
   { claim := .mergerLocalSetup, expectedSteps := [.stateMergerLocalSetup] },
   { claim := .mergerSetup, expectedSteps := mergerSetupDependencySteps },
   { claim := .mergerCalculation, expectedSteps := [.supplyMergerCalculation] },
   { claim := .mergerResult, expectedSteps := mergerResultDependencySteps },
   { claim := .scopeLocal, expectedSteps := [.stateQualifiedScopeLocal] },
   { claim := .scope, expectedSteps := scopeDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .hierarchySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .thresholdMapping,
     expectedStatuses := [.interpretiveInference] },
   { claim := .excursionSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .sharpLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sharpSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .sharpCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sharpResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .interpretiveInference] },
   { claim := .sharedAbundance,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .generalLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .generalCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .generalResult,
     expectedStatuses := [.controlledApproximation, .logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .simulationLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .simulationSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .simulationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .simulationResult,
     expectedStatuses := [.interpretiveInference, .logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .mergerLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .mergerSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .mergerCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .mergerResult,
     expectedStatuses := [.controlledApproximation, .logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .scopeLocal,
     expectedStatuses := [.openObligation] },
   { claim := .scope,
     expectedStatuses := [.openObligation, .paperDerivation, .logicalRule, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .logicalRule, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .excursionSetSetup, expectedRoutes := [] },
   { route := .sharpKFirstCrossing, expectedRoutes := [.excursionSetSetup] },
   { route := .generalFilters, expectedRoutes := [.excursionSetSetup] },
   { route := .nBodyAssessment, expectedRoutes := [.sharpKFirstCrossing, .generalFilters] },
   { route := .mergerAndBias, expectedRoutes := [.sharpKFirstCrossing] },
   { route := .qualifiedScope, expectedRoutes := [.sharpKFirstCrossing, .generalFilters, .nBodyAssessment] },
   { route := .completeResult, expectedRoutes := [.excursionSetSetup, .sharpKFirstCrossing, .generalFilters, .nBodyAssessment, .mergerAndBias, .qualifiedScope] }]

inductive BoundaryId where
  | namedSharpKSpectrumNotEquationThreeNine
  | literalPrintedExpressionNotReflectionDerivedSpectrum
  | squaredPrefactorHybridNotReflectionDerivedSpectrum
  | unrestrictedGaussianDriftNotAbsorbingSurvival
  | correlatedHistoriesNotCurrentOnlySurvival
  | repeatedUpcrossingsNotMultipleFirstCrossings
  | laterDowncrossingNotErasedFirstCrossing
  | vacuousStageContractNotTerminalResult
  | oneSmoothedScaleNotContinuousHistory
  | meanMassFunctionFitNotParticleIdentification
  | cloudAccountingNotCalibratedHaloMap
  | sharpKMarkovExactnessNotGeneralFilterMarkovianity
  | actualGaussianOnePointLawsNotHistoryMarkovPrediction
  | stochasticSharpKPredictionNotDeterministicClosure
  | matchingGaussianMarkovLawsNotMatchingFirstCrossings
  | survivingGaussianLawNotNormalizedConditioning
  | killedDensityLawNotPointwiseAbsorbingBoundary
  | markovGaussianHistoryNotReflectionDoubling
  | sampledCountsNotContinuousFirstCrossing
  | crossingPointMassNotOrdinaryDensity
  | cumulativeCountBoundsNotNetRateLowerBound
  | meanIntensityNotPointwiseRepresentativeBound
  | downcrossingEndpointNotClosedOccupancy
  | inclusiveVoidNotFirstCrossing
  | separateDivergenceNotRegulatedDifference
  | smoothGaussianMomentsNotPrintedSignedMeanScale
  | gaussianJointLawNotBarrierSliceFlux
  | pastConditioningNotCurrentConditioning
  | matchingFieldVarianceNotMatchingGradientFlux
  | survivorCohortsNotCurrentOnlyFirstPassage
  | matchingSurvivorMeansNotHistoryPrediction
  | currentAveragedForecastNotHistoryPrediction
  | actualFreeDiffusionNotAbsorbingSurvival
  | assignedSharpKFormulasNotRealizedDensity
  | twoSidedDerivativeNotPhysicalBoundaryFlux
  | printedBoundaryNotPositiveMassAbundance
  | constantVarianceNotNegativeMassSlope
  | extraLogMassSlopeNotAbundanceIdentity
  | zeroVarianceDensityNotInitialLaw
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSharpKSpectrumNotEquationThreeNine =>
      PaperFidelity.Separates
        (NamedSharpKMassSpectrumAt wrongNamedSharpKMassSpectrum)
        wrongNamedSharpKMassSpectrum.SourceFormulaAt
  | .literalPrintedExpressionNotReflectionDerivedSpectrum =>
      PaperFidelity.Separates
        ActualNonunitDensityAndMassControl
        (EquationThreeNineMassSpectrumReadout.PrintedExpressionEqualsPhysicalMassSpectrumAt
            reflectionConsistentNonunitBarrierReadout)
  | .squaredPrefactorHybridNotReflectionDerivedSpectrum =>
      PaperFidelity.Separates
        ActualNonunitDensityAndMassControl
        (EquationThreeNineMassSpectrumReadout.HybridSquaredPrefactorGaussianAt
          reflectionConsistentNonunitBarrierReadout)
  | .unrestrictedGaussianDriftNotAbsorbingSurvival =>
      PaperFidelity.Separates
        (CorrelatedFilterCrossingReadout.UnrestrictedOnePointGaussianAt
              sourceRepeatedCorrelatedCrossingReadout /\
          CorrelatedFilterCrossingReadout.UnrestrictedOnePointDriftOnlyAt
            sourceRepeatedCorrelatedCrossingReadout)
        (sourceRepeatedCorrelatedCrossingReadout.unrestrictedOnePointDensityValueAt
          sourceRepeatedCorrelatedCrossingReadout.collapseBarrierValue = 0)
  | .correlatedHistoriesNotCurrentOnlySurvival =>
      PaperFidelity.Separates
        SurvivalCohorts.ActualSurvivingCohortContrast
        (CurrentStatePredictionAt GaussianFilter.gaussianFilteredField
          ContinuousGaussianSurvivors.survivorLaw ContinuousGaussianSurvivors.observedDomain (1 / 2) 1)
  | .repeatedUpcrossingsNotMultipleFirstCrossings =>
      PaperFidelity.Separates
        (CorrelatedFilterCrossingReadout.FirstCrossingCountBoundsAt
          sourceRepeatedCorrelatedCrossingReadout)
        (sourceRepeatedCorrelatedCrossingReadout.upcrossingCount =
          sourceRepeatedCorrelatedCrossingReadout.firstUpcrossingCount)
  | .laterDowncrossingNotErasedFirstCrossing =>
      PaperFidelity.Separates
        (crossedAndLaterDowncrossedReadout.firstUpcrossingCount = 1)
        (crossedAndLaterDowncrossedReadout.netUpDownCrossingCount = 1)
  | .vacuousStageContractNotTerminalResult =>
      PaperFidelity.Separates
        (VacuousStageCalculationAt absentResolutionHistoryStage)
        (HasDirectEstablishedStageResultAt absentResolutionHistoryStage)
  | .oneSmoothedScaleNotContinuousHistory =>
      PaperFidelity.Separates
        (HasOneSmoothedScaleAt oneSmoothedScaleWithoutHistory)
        (HasContinuousResolutionHistoryAt oneSmoothedScaleWithoutHistory)
  | .meanMassFunctionFitNotParticleIdentification =>
      PaperFidelity.Separates
        (HasMeanMassFunctionAgreementAt meanFitWithPoorParticleIdentification)
        (HasAccurateParticleIdentificationAt meanFitWithPoorParticleIdentification)
  | .cloudAccountingNotCalibratedHaloMap =>
      PaperFidelity.Separates
        (HasCompleteCloudAccountingAt cloudAccountingWithoutHaloCalibration)
        (HasCalibratedHaloMapAt cloudAccountingWithoutHaloCalibration)
  | .sharpKMarkovExactnessNotGeneralFilterMarkovianity =>
      PaperFidelity.Separates
        (HasSharpKMarkovIncrementsAt sharpKMarkovWithCorrelatedGeneralFilter)
        (HasGeneralFilterMarkovIncrementsAt sharpKMarkovWithCorrelatedGeneralFilter)
  | .actualGaussianOnePointLawsNotHistoryMarkovPrediction =>
      PaperFidelity.Separates
        (∀ resolution, HasLaw (GaussianFilter.gaussianFilteredField resolution)
          (gaussianReal 0 (resolution ^ 2 + resolution ^ 4).toNNReal) GaussianFilter.law)
        (MarkovOn GaussianFilter.gaussianFilteredField GaussianFilter.law (Set.Ioc 0 1))
  | .stochasticSharpKPredictionNotDeterministicClosure =>
      PaperFidelity.Separates
        (NonvacuousMarkovOn (FiniteSharpKBands.history (fun _ : Fin 3 => 1)).field
          (FiniteSharpKBands.history (fun _ : Fin 3 => 1)).initialLaw (Set.Iic 3))
        (MeasurableStateClosureOn (FiniteSharpKBands.history (fun _ : Fin 3 => 1)).field (Set.Iic 3))
  | .matchingGaussianMarkovLawsNotMatchingFirstCrossings =>
      PaperFidelity.Separates
        (NonvacuousMarkovOn independentBandHistory twoBandLaw (Set.Iic 2) ∧
          NonvacuousMarkovOn coherentBandHistory twoBandLaw (Set.Iic 2) ∧
          ∀ scale ≤ 2, HasLaw (independentBandHistory scale) (gaussianReal 0 scale) twoBandLaw ∧
            HasLaw (coherentBandHistory scale) (gaussianReal 0 scale) twoBandLaw)
        (twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) =
          twoBandLaw.real (crossedBy independentBandHistory (Set.Iic 2) 1 2))
  | .survivingGaussianLawNotNormalizedConditioning =>
      PaperFidelity.Separates
        (KilledDensityAt coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (gaussianPDFReal 0 2))
        (MeasureTheory.IsProbabilityMeasure
          (survivingLaw coherentBandHistory twoBandLaw (Set.Iic 2) 1 2))
  | .killedDensityLawNotPointwiseAbsorbingBoundary =>
      PaperFidelity.Separates
        (KilledDensityAt coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (gaussianPDFReal 0 2) ∧
          survivingLaw coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (Set.Ici 1) = 0)
        (gaussianPDFReal 0 2 1 = 0)
  | .markovGaussianHistoryNotReflectionDoubling =>
      PaperFidelity.Separates
        (NonvacuousMarkovOn coherentBandHistory twoBandLaw (Set.Iic 2))
        (twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) =
          2 * twoBandLaw.real {initial | 1 ≤ coherentBandHistory 2 initial})
  | .sampledCountsNotContinuousFirstCrossing =>
      PaperFidelity.Separates
        (RegularBarrierPath (RepeatedCrossing.field 0) 1 ∧
          SampledCrossings.upCount RepeatedCrossing.coarselySampledField 1 1 () = 0 ∧
          SampledCrossings.firstFlag RepeatedCrossing.coarselySampledField 1 1 () = 0)
        (firstMeasure (RepeatedCrossing.field 0) 1 (Set.Ioc 0 (5 / 2)) = 0)
  | .crossingPointMassNotOrdinaryDensity =>
      PaperFidelity.Separates
        ((1 : Real) ∈ firstTimes (RepeatedCrossing.field 0) 1)
        (∃ density : Real -> ENNReal,
          firstMeasure (RepeatedCrossing.field 0) 1 = volume.withDensity density)
  | .cumulativeCountBoundsNotNetRateLowerBound =>
      PaperFidelity.Separates
        ((∀ shift, 0 ≤ shift -> ∀ time,
            upMeasure (RepeatedCrossing.field shift) 1 (Set.Ioc 0 time) -
                downMeasure (RepeatedCrossing.field shift) 1 (Set.Ioc 0 time) ≤
              firstMeasure (RepeatedCrossing.field shift) 1 (Set.Ioc 0 time)) ∧
          IsProbabilityMeasure RepeatedCrossing.shiftLaw ∧
          RealizesMeanIntensity RepeatedCrossing.shiftLaw
            (fun shift => upMeasure (RepeatedCrossing.field shift) 1) RepeatedCrossing.upRate ∧
          RealizesMeanIntensity RepeatedCrossing.shiftLaw
            (fun shift => downMeasure (RepeatedCrossing.field shift) 1) RepeatedCrossing.downRate ∧
          RealizesMeanIntensity RepeatedCrossing.shiftLaw
            (fun shift => firstMeasure (RepeatedCrossing.field shift) 1) RepeatedCrossing.firstRate)
        (RepeatedCrossing.upRate (7 / 2) - RepeatedCrossing.downRate (7 / 2) ≤
          RepeatedCrossing.firstRate (7 / 2))
  | .meanIntensityNotPointwiseRepresentativeBound =>
      PaperFidelity.Separates
        (RealizesMeanIntensity RepeatedCrossing.shiftLaw
            (fun shift => firstMeasure (RepeatedCrossing.field shift) 1) RepeatedCrossing.spikedFirstRate ∧
          RealizesMeanIntensity RepeatedCrossing.shiftLaw
            (fun shift => upMeasure (RepeatedCrossing.field shift) 1) RepeatedCrossing.upRate)
        (RepeatedCrossing.spikedFirstRate (7 / 2) ≤ RepeatedCrossing.upRate (7 / 2))
  | .downcrossingEndpointNotClosedOccupancy =>
      PaperFidelity.Separates
        (RepeatedCrossing.field 0 2 = 1 ∧
          upMeasure (RepeatedCrossing.field 0) 1 (Set.Ioc 0 2) = 1 ∧
          downMeasure (RepeatedCrossing.field 0) 1 (Set.Ioc 0 2) = 1)
        (upMeasure (RepeatedCrossing.field 0) 1 (Set.Ioc 0 2) -
          downMeasure (RepeatedCrossing.field 0) 1 (Set.Ioc 0 2) = 1)
  | .inclusiveVoidNotFirstCrossing =>
      PaperFidelity.Separates
        ((1 : Real) ∈ firstTimes (RepeatedCrossing.field 0) 1)
        (∃ time, time ∈ upTimes (RepeatedCrossing.field 0) 1 ∧
          ∀ earlier, earlier ≤ time -> earlier ∉ upTimes (RepeatedCrossing.field 0) 1)
  | .separateDivergenceNotRegulatedDifference =>
      PaperFidelity.Separates
        (Tendsto (fun cutoff : Nat => (cutoff : Real) + 1) atTop atTop ∧
          Tendsto (fun cutoff : Nat => (cutoff : Real) + 2) atTop atTop ∧
          Tendsto (fun cutoff : Nat => (cutoff : Real)) atTop atTop ∧
          SingularLimit.RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 1)
            (fun cutoff : Nat => (cutoff : Real)) 1)
        (SingularLimit.RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 2)
          (fun cutoff : Nat => (cutoff : Real)) 1)
  | .smoothGaussianMomentsNotPrintedSignedMeanScale =>
      PaperFidelity.Separates
        (GaussianGradientFieldOnPositiveResolution GaussianFilter.law
            (fun initial resolution => RotatingGaussian.rotatingField resolution initial)
            (fun initial resolution => RotatingGaussian.rotatingGradient resolution initial)
            (fun resolution => 2 * resolution) (fun _ => 1) ∧
          EquationThreeFifteenDispersionAt GaussianFilter.law
            (RotatingGaussian.rotatingField 1) (RotatingGaussian.rotatingGradient 1) 1)
        (PrintedSignedMeanScaleAt GaussianFilter.law
          (RotatingGaussian.rotatingField 1) (RotatingGaussian.rotatingGradient 1) 2)
  | .gaussianJointLawNotBarrierSliceFlux =>
      PaperFidelity.Separates
        (Measurable (DensitySlice.modifiedDensity 1) ∧
          (∀ pair, 0 ≤ DensitySlice.modifiedDensity 1 pair) ∧
          (volume : Measure (Real × Real)).withDensity
              (fun pair => ENNReal.ofReal (DensitySlice.modifiedDensity 1 pair)) =
            (gaussianReal 0 1).prod (gaussianReal 0 1))
        (DensitySlice.upwardSliceFlux (DensitySlice.modifiedDensity 1) 1 =
          DensitySlice.upwardSliceFlux DensitySlice.independentDensity 1)
  | .pastConditioningNotCurrentConditioning =>
      PaperFidelity.Separates
        (RealizesGaussianGradientAt GaussianFilter.law
            (SharpKTwoTime.currentField 1 (1 / 2)) (SharpKTwoTime.backwardSlope (1 / 2))
            (1 : Real).toNNReal (1 / (1 / 2) - 1 / (1 : Real)).toNNReal (1 / 1) ∧
          IndepFun (SharpKTwoTime.increment (1 / 2))
            (SharpKTwoTime.earlierField 1 (1 / 2)) GaussianFilter.law)
        (GaussianFilter.law[SharpKTwoTime.backwardSlope (1 / 2) |
            MeasurableSpace.comap (SharpKTwoTime.currentField 1 (1 / 2)) inferInstance] =ᵐ[GaussianFilter.law]
          GaussianFilter.law[SharpKTwoTime.backwardSlope (1 / 2) |
            MeasurableSpace.comap (SharpKTwoTime.earlierField 1 (1 / 2)) inferInstance])
  | .matchingFieldVarianceNotMatchingGradientFlux =>
      PaperFidelity.Separates
        (RealizesGaussianGradientAt GaussianFilter.law
            (SharpKTwoTime.currentField 1 (1 / 2)) (SharpKTwoTime.backwardSlope (1 / 2))
            (1 : Real).toNNReal (1 / (1 / 2) - 1 / (1 : Real)).toNNReal (1 / 1) ∧
          GaussianGradientFieldOnPositiveResolution GaussianFilter.law
            (fun initial resolution => RotatingGaussian.rotatingField resolution initial)
            (fun initial resolution => RotatingGaussian.rotatingGradient resolution initial)
            (fun resolution => 2 * resolution) (fun _ => 1))
        (gaussianUpRate (1 : Real).toNNReal (1 / (1 / 2) - 1 / (1 : Real)).toNNReal (1 / 1) 1 -
            gaussianDownRate (1 : Real).toNNReal (1 / (1 / 2) - 1 / (1 : Real)).toNNReal (1 / 1) 1 =
          gaussianUpRate (1 : Real).toNNReal (1 : Real).toNNReal (1 / (2 * 1)) 1 -
            gaussianDownRate (1 : Real).toNNReal (1 : Real).toNNReal (1 / (2 * 1)) 1)
  | .survivorCohortsNotCurrentOnlyFirstPassage =>
      PaperFidelity.Separates
        SurvivalCohorts.ActualSurvivingCohortContrast
        (CurrentStatePredictsObservableAt GaussianFilter.gaussianFilteredField
          ContinuousGaussianSurvivors.survivorLaw ContinuousGaussianSurvivors.observedDomain (1 / 2)
          SurvivalCohorts.survivorFirstPassageIndicator)
  | .matchingSurvivorMeansNotHistoryPrediction =>
      PaperFidelity.Separates
        (IsProbabilityMeasure ContinuousGaussianSurvivors.survivorLaw ∧
          Integrable SurvivalCohorts.survivorFirstPassageIndicator ContinuousGaussianSurvivors.survivorLaw ∧
          SurvivalCohorts.SameSurvivingFirstPassageMeanForecasts)
        (CurrentStatePredictsObservableAt GaussianFilter.gaussianFilteredField
          ContinuousGaussianSurvivors.survivorLaw ContinuousGaussianSurvivors.observedDomain (1 / 2)
          SurvivalCohorts.survivorFirstPassageIndicator)
  | .currentAveragedForecastNotHistoryPrediction =>
      PaperFidelity.Separates
        (IsProbabilityMeasure ContinuousGaussianSurvivors.survivorLaw ∧
          Integrable SurvivalCohorts.survivorFirstPassageIndicator ContinuousGaussianSurvivors.survivorLaw ∧
          SurvivalCohorts.ActualCurrentAveragedFirstPassageForecastExists)
        (CurrentStatePredictsObservableAt GaussianFilter.gaussianFilteredField
          ContinuousGaussianSurvivors.survivorLaw ContinuousGaussianSurvivors.observedDomain (1 / 2)
          SurvivalCohorts.survivorFirstPassageIndicator)

  | .actualFreeDiffusionNotAbsorbingSurvival =>
      PaperFidelity.Separates
        (∀ value : Real, deriv (fun variance => freeGaussianDensity variance value) 1 =
          (1 / 2 : Real) * deriv (deriv (freeGaussianDensity 1)) value)
        (ActualAbsorbingDiffusionAt freeGaussianDensity 1 1)
  | .assignedSharpKFormulasNotRealizedDensity =>
      PaperFidelity.Separates assignedSharpKFirstPassageReadout.SourceFormulaAt
        (∃ surface : Real -> Real -> Real, RealizesDiffusionReadoutAt surface assignedSharpKFirstPassageReadout)
  | .twoSidedDerivativeNotPhysicalBoundaryFlux =>
      PaperFidelity.Separates
        (derivWithin (killedGaussianDensity 1 1) (Set.Iic 1) 1 < 0)
        (deriv (killedGaussianDensity 1 1) 1 = derivWithin (killedGaussianDensity 1 1) (Set.Iic 1) 1)
  | .printedBoundaryNotPositiveMassAbundance =>
      PaperFidelity.Separates ActualNonunitDensityAndMassControl
        (reflectionConsistentNonunitBarrierReadout.literallyPrintedBoundaryMassDerivativeValueAt 1 =
          reflectionConsistentNonunitBarrierReadout.differentialMassDensityPerLogMassValueAt 1 /
            reflectionConsistentNonunitBarrierReadout.totalMassDensityValue)
  | .constantVarianceNotNegativeMassSlope =>
      PaperFidelity.Separates (NamedSharpKMassSpectrumAt wrongNamedSharpKMassSpectrum)
        (VarianceCalibrationAt wrongNamedSharpKMassSpectrum.varianceValueAt 1
          (wrongNamedSharpKMassSpectrum.logarithmicVarianceDerivativeValueAt 1))
  | .extraLogMassSlopeNotAbundanceIdentity =>
      PaperFidelity.Separates
        (VarianceCalibrationAt inverseSquareMassVariance 1 (-2) ∧ 0 < physicalBoundaryAbundance 2 1 (-2))
        (-(-2 : Real) * physicalBoundaryAbundance 2 1 (-2) = physicalBoundaryAbundance 2 1 (-2))
  | .zeroVarianceDensityNotInitialLaw =>
      PaperFidelity.Separates (gaussianReal 0 0 = Measure.dirac 0 ∧ gaussianPDFReal 0 0 = 0)
        (gaussianReal 0 0 = volume.withDensity (fun value => ENNReal.ofReal (gaussianPDFReal 0 0 value)))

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
  | actualFreeDiffusionNotAbsorbingSurvival =>
      exact actual_free_gaussian_diffusion_does_not_supply_the_absorbing_boundary
  | assignedSharpKFormulasNotRealizedDensity =>
      exact ⟨the_assigned_sharp_k_formula_readouts_are_satisfiable,
        the_legacy_zero_second_derivative_cannot_realize_its_own_density⟩
  | twoSidedDerivativeNotPhysicalBoundaryFlux =>
      have result := a_totalized_two_sided_derivative_cannot_replace_the_physical_boundary_flux
        1 1 (by norm_num) (by norm_num)
      refine ⟨result.2, ?_⟩
      intro equality
      rw [result.1] at equality
      exact (ne_of_lt result.2) equality.symm
  | printedBoundaryNotPositiveMassAbundance =>
      exact the_literal_boundary_expression_is_not_positive_abundance_in_the_actual_nonunit_control
  | constantVarianceNotNegativeMassSlope =>
      refine ⟨named_sharp_k_spectrum_does_not_supply_equation_three_nine.1, ?_⟩
      exact a_constant_variance_curve_cannot_have_a_negative_logarithmic_mass_slope
        1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  | extraLogMassSlopeNotAbundanceIdentity =>
      have result := the_nonunit_mass_curve_detects_a_spurious_second_logarithmic_slope
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | zeroVarianceDensityNotInitialLaw =>
      have result := zero_variance_initial_data_is_a_dirac_law_not_the_zero_density
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | namedSharpKSpectrumNotEquationThreeNine =>
      exact named_sharp_k_spectrum_does_not_supply_equation_three_nine
  | literalPrintedExpressionNotReflectionDerivedSpectrum =>
      exact
        the_actual_nonunit_mass_control_rejects_the_literal_gaussian_expression
  | squaredPrefactorHybridNotReflectionDerivedSpectrum =>
      exact
        the_actual_nonunit_mass_control_rejects_the_squared_prefactor_hybrid
  | unrestrictedGaussianDriftNotAbsorbingSurvival =>
      obtain ⟨gaussian, drift, noBoundary⟩ :=
        unrestricted_gaussian_drift_does_not_supply_absorbing_survival
      exact ⟨⟨gaussian, drift⟩, noBoundary⟩
  | correlatedHistoriesNotCurrentOnlySurvival =>
      exact ⟨SurvivalCohorts.the_actual_gaussian_law_realizes_the_surviving_history_contrast,
        SurvivalCohorts.the_actual_future_barrier_query_refutes_current_state_sufficiency⟩
  | repeatedUpcrossingsNotMultipleFirstCrossings =>
      exact repeated_upcrossings_do_not_count_multiple_first_crossings
  | laterDowncrossingNotErasedFirstCrossing =>
      exact a_later_downcrossing_does_not_erase_first_upcrossing
  | vacuousStageContractNotTerminalResult =>
      exact vacuous_stage_calculation_does_not_establish_terminal_result
  | oneSmoothedScaleNotContinuousHistory =>
      exact one_smoothed_scale_does_not_supply_a_continuous_resolution_history
  | meanMassFunctionFitNotParticleIdentification =>
      exact a_mean_mass_function_fit_does_not_identify_halo_particles
  | cloudAccountingNotCalibratedHaloMap =>
      exact solving_cloud_in_cloud_does_not_calibrate_the_halo_map
  | sharpKMarkovExactnessNotGeneralFilterMarkovianity =>
      exact sharp_k_markov_exactness_does_not_transfer_to_general_filters
  | actualGaussianOnePointLawsNotHistoryMarkovPrediction =>
      exact GaussianFilter.gaussian_filtered_one_point_laws_do_not_make_the_history_markov
  | stochasticSharpKPredictionNotDeterministicClosure =>
      exact FiniteSharpKBands.three_actual_sharp_k_bands_are_markov_without_deterministic_closure
  | matchingGaussianMarkovLawsNotMatchingFirstCrossings =>
      have result := identical_gaussian_marginals_and_markov_prediction_do_not_fix_first_crossing_probability
      exact ⟨⟨result.1, result.2.1, result.2.2.1⟩, ne_of_lt result.2.2.2⟩
  | survivingGaussianLawNotNormalizedConditioning =>
      exact the_actual_gaussian_survival_law_is_not_a_normalized_conditioned_distribution
  | killedDensityLawNotPointwiseAbsorbingBoundary =>
      have result := an_actual_killed_density_law_does_not_supply_a_pointwise_absorbing_boundary
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | markovGaussianHistoryNotReflectionDoubling =>
      exact an_actual_coherent_gaussian_history_does_not_supply_the_reflection_factor_two
  | sampledCountsNotContinuousFirstCrossing =>
      have result := RepeatedCrossing.a_smooth_continuous_first_crossing_can_be_missed_by_the_sampled_counts
      refine ⟨⟨result.1, result.2.1, result.2.2.1⟩, ?_⟩
      rw [result.2.2.2]
      norm_num
  | crossingPointMassNotOrdinaryDensity =>
      have first : (1 : Real) ∈ firstTimes (RepeatedCrossing.field 0) 1 := by
        rw [RepeatedCrossing.the_first_event_does_not_recur_at_the_last_upcrossing 0 (by norm_num)]
        norm_num
      refine ⟨first, ?_⟩
      rintro ⟨density, equal⟩
      exact an_actual_first_crossing_point_mass_is_not_an_ordinary_density _ _ _ first density equal
  | cumulativeCountBoundsNotNetRateLowerBound =>
      have rates := RepeatedCrossing.all_three_crossing_rates_realize_the_actual_ensemble_intensities
      have excess := RepeatedCrossing.actual_ensemble_upcrossings_strictly_overcount_first_events_after_a_return
      exact ⟨⟨fun shift positive time =>
        (RepeatedCrossing.the_continuous_control_retains_the_source_cumulative_count_bounds
          shift positive time).1, RepeatedCrossing.the_shift_ensemble_is_normalized,
        rates.1, rates.2.1, rates.2.2⟩, not_le_of_gt excess.2.2.2.1⟩
  | meanIntensityNotPointwiseRepresentativeBound =>
      have result := RepeatedCrossing.actual_mean_intensity_realization_alone_does_not_bound_a_selected_representative
      exact ⟨⟨result.1, result.2.1⟩, not_le_of_gt result.2.2⟩
  | downcrossingEndpointNotClosedOccupancy =>
      have result := RepeatedCrossing.a_downcrossing_endpoint_is_not_the_closed_above_barrier_indicator
      refine ⟨⟨result.1, result.2.1, result.2.2.1⟩, ?_⟩
      rw [result.2.2.2.1]
      norm_num
  | inclusiveVoidNotFirstCrossing =>
      refine ⟨?_, ?_⟩
      · rw [RepeatedCrossing.the_first_event_does_not_recur_at_the_last_upcrossing 0 (by norm_num)]
        norm_num
      · rintro ⟨time, up, absent⟩
        exact absent time le_rfl up
  | separateDivergenceNotRegulatedDifference =>
      have result := SingularLimit.separate_divergence_does_not_transfer_a_regulated_difference
      exact ⟨⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩, result.2.2.2.2⟩
  | smoothGaussianMomentsNotPrintedSignedMeanScale =>
      have result := RotatingGaussian.the_smooth_gaussian_control_separates_the_printed_sign_from_positive_scales
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | gaussianJointLawNotBarrierSliceFlux =>
      exact ⟨DensitySlice.the_modified_slice_has_exactly_the_same_normalized_gaussian_joint_law 1,
        (DensitySlice.the_same_actual_joint_law_does_not_fix_a_barrier_slice_crossing_flux 1).2.2⟩
  | pastConditioningNotCurrentConditioning =>
      exact ⟨⟨SharpKTwoTime.the_current_field_and_backward_slope_realize_the_actual_gaussian_regression
          1 (1 / 2) (by norm_num) (by norm_num),
        SharpKTwoTime.the_fresh_gaussian_increment_is_independent_of_the_earlier_field 1 (1 / 2)⟩,
        SharpKTwoTime.current_conditioning_does_not_equal_past_conditioning_for_the_same_backward_slope
          1 (1 / 2) (by norm_num) (by norm_num)⟩
  | matchingFieldVarianceNotMatchingGradientFlux =>
      have result := SharpKTwoTime.matching_field_variance_does_not_identify_the_actual_gradient_fluxes
        1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩

  | survivorCohortsNotCurrentOnlyFirstPassage =>
      exact ⟨SurvivalCohorts.the_actual_gaussian_law_realizes_the_surviving_history_contrast,
        SurvivalCohorts.the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history.2⟩
  | matchingSurvivorMeansNotHistoryPrediction =>
      exact ⟨⟨ContinuousGaussianSurvivors.actual_continuous_survivors_have_a_normalized_initial_law,
        SurvivalCohorts.both_actual_crossing_indicators_are_integrable_under_survivor_conditioning.2,
        SurvivalCohorts.both_actual_first_passage_forecasts_have_the_same_surviving_ensemble_mean⟩,
        SurvivalCohorts.the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history.2⟩
  | currentAveragedForecastNotHistoryPrediction =>
      exact ⟨⟨ContinuousGaussianSurvivors.actual_continuous_survivors_have_a_normalized_initial_law,
        SurvivalCohorts.both_actual_crossing_indicators_are_integrable_under_survivor_conditioning.2,
        SurvivalCohorts.an_actual_bounded_current_averaged_first_passage_forecast_exists⟩,
        SurvivalCohorts.the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history.2⟩

theorem fidelity_certificate
    {T : ExcursionSetTypes}
    (context : SemanticContext T)
    (excursionSetSetup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excursionSetSetup)
    (sharpKFirstCrossing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sharpKFirstCrossing)
    (generalFilters : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFilters)
    (nBodyAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nBodyAssessment)
    (mergerAndBias : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mergerAndBias)
    (qualifiedScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (completeResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | excursionSetSetup => exact excursionSetSetup
  | sharpKFirstCrossing => exact sharpKFirstCrossing
  | generalFilters => exact generalFilters
  | nBodyAssessment => exact nBodyAssessment
  | mergerAndBias => exact mergerAndBias
  | qualifiedScope => exact qualifiedScope
  | completeResult => exact completeResult

end Fidelity

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991
