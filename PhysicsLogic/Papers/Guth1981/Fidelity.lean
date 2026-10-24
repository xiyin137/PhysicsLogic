import PhysicsLogic.Papers.Guth1981.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Guth's 1981 Inflationary Universe

The independently reviewed ledgers retain separate horizon and flatness
diagnoses, printed false-vacuum formulas, entropy production and displaced
horizon, local-patch smoothing, baryon and monopole qualifications, the
bubble-percolation/graceful-exit obstruction, and the unresolved conditional
modification rather than replacing the original scenario with modern inflation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Guth1981

open PhysicsLogic.Logic

namespace Fidelity

def printedStandardFlatnessFormulaDependencySteps : List StepId :=
  [.retainStandardFlatnessFormula, .stateStandardSetup,
    .stateStandardCalculation]

def separateHorizonAndFlatnessDiagnosisDependencySteps : List StepId :=
  [.identifyStandardProblems, .deriveCausalDisconnection,
    .stateStandardSetup, .stateStandardCalculation,
    .assessFineTuning, .stateProblemIdentification]

def entropyProductionResolutionDependencySteps : List StepId :=
  [.deriveEntropyResolution, .stateEntropySetup,
    .stateEntropyCalculation]

def displacedCosmologicalHorizonDependencySteps : List StepId :=
  [.retainDisplacedHorizon, .stateEntropySetup,
    .stateEntropyCalculation]

def printedFalseVacuumSourceFormulaDependencySteps : List StepId :=
  [.retainVacuumSourceFormula, .stateVacuumSetup,
    .stateVacuumCalculation]

def actualNucleationSurvivalDependencySteps : List StepId :=
  [.deriveNucleationSourceFormula, .stateNucleationSetup,
    .statePoissonBirthProcess, .stateNucleationIntegration]

def retainedLateNucleationDependencySteps : List StepId :=
  [.deriveRetainedNucleationFormula, .stateRetainedNucleationSetup,
    .stateRetainedNucleationProcess, .stateRetainedNucleationCalculation]

def tunnelingExpansionDependenceSteps : List StepId :=
  [.deriveTunnelingExpansionFormula, .stateTunnelingNucleationCalculation]

def inflationaryProblemResolutionDependencySteps : List StepId :=
  [.realizeProblemResolution, .deriveEntropyResolution,
    .stateEntropySetup, .stateEntropyCalculation,
    .deriveAcceleratedExpansion, .stateVacuumSetup,
    .stateVacuumCalculation, .deriveReheatingEntropy]

def smoothedLocalPatchDependencySteps : List StepId :=
  [.deriveEnlargedPatch, .deriveAcceleratedExpansion,
    .stateVacuumSetup, .stateVacuumCalculation, .statePatchSetup,
    .stateSmoothingInputs, .statePatchCalculation]

def baryonRegenerationQualificationDependencySteps : List StepId :=
  [.deriveBaryonQualification, .deriveDilutedCharge,
    .deriveReheatingEntropy, .stateVacuumSetup,
    .stateVacuumCalculation, .stateChargeSetup,
    .stateDilutionCalculation, .stateBaryonSetup,
    .stateBaryonCalculation]

def printedMonopoleHorizonFormulaDependencySteps : List StepId :=
  [.retainMonopoleHorizonFormula, .stateMonopoleSetup]

def revisedStrongTransitionMonopoleFormulaDependencySteps : List StepId :=
  [.retainStrongTransitionMonopoleRevisionFormula, .stateMonopoleSetup]

def topologicalMonopoleQualificationDependencySteps : List StepId :=
  [.deriveMonopoleConclusion, .stateMonopoleSetup,
    .retainMonopoleHorizonFormula,
    .retainStrongTransitionMonopoleRevisionFormula,
    .stateMonopoleCalculation]

def nearlyCompleteConvertedVolumeDependencySteps : List StepId :=
  [.deriveNearlyCompleteConvertedVolume, .deriveNucleationSourceFormula,
    .stateNucleationSetup, .statePoissonBirthProcess, .stateNucleationIntegration,
    .deriveRetainedNucleationFormula, .stateRetainedNucleationSetup,
    .stateRetainedNucleationProcess, .stateRetainedNucleationCalculation,
    .stateIntegratedNucleationApproximation, .stateSelectedSpatialAveraging]

def convertedVolumeConnectivityDistinctionDependencySteps : List StepId :=
  [.deriveVolumeConnectivityDistinction, .deriveNearlyCompleteConvertedVolume,
    .deriveNucleationSourceFormula, .stateNucleationSetup, .statePoissonBirthProcess,
    .stateNucleationIntegration, .deriveRetainedNucleationFormula,
    .stateRetainedNucleationSetup, .stateRetainedNucleationProcess,
    .stateRetainedNucleationCalculation, .stateIntegratedNucleationApproximation,
    .stateSelectedSpatialAveraging, .stateExitSetup,
    .statePercolationExpectation, .statePercolationCalculation]

def originalFalseVacuumNonviabilityDependencySteps : List StepId :=
  [.assessOriginalNonviability, .stateExitSetup,
    .deriveAcceleratedExpansion, .stateVacuumSetup,
    .stateVacuumCalculation, .deriveInhomogeneousExit,
    .stateExitCalculation, .deriveClusterFailure,
    .derivePercolationOutcome, .statePercolationExpectation,
    .statePercolationCalculation, .stateClusterCalculation]

def conditionalUniformBubbleRepairDependencySteps : List StepId :=
  [.deriveConditionalRepair, .assessOriginalNonviability,
    .stateExitSetup, .deriveAcceleratedExpansion,
    .stateVacuumSetup, .stateVacuumCalculation,
    .deriveInhomogeneousExit, .stateExitCalculation,
    .deriveClusterFailure, .derivePercolationOutcome,
    .statePercolationExpectation, .statePercolationCalculation,
    .stateClusterCalculation, .stateModificationSetup,
    .stateModificationCalculation]

def unresolvedViableModificationDependencySteps : List StepId :=
  [.retainModificationObligation, .stateModificationRequirements,
    .retainTriggerObligation, .assessOriginalNonviability,
    .stateExitSetup, .deriveAcceleratedExpansion,
    .stateVacuumSetup, .stateVacuumCalculation,
    .deriveInhomogeneousExit, .stateExitCalculation,
    .deriveClusterFailure, .derivePercolationOutcome,
    .statePercolationExpectation, .statePercolationCalculation,
    .stateClusterCalculation, .stateModificationSetup,
    .stateModificationCalculation, .retainParticleProductionOmission]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .flatnessFormula,
     expectedSteps := printedStandardFlatnessFormulaDependencySteps },
   { claim := .standardProblems,
     expectedSteps := separateHorizonAndFlatnessDiagnosisDependencySteps },
   { claim := .entropyResolution,
     expectedSteps := entropyProductionResolutionDependencySteps },
   { claim := .displacedHorizon,
     expectedSteps := displacedCosmologicalHorizonDependencySteps },
   { claim := .vacuumSourceFormula,
     expectedSteps := printedFalseVacuumSourceFormulaDependencySteps },
   { claim := .nucleationSourceFormula,
     expectedSteps := actualNucleationSurvivalDependencySteps },
   { claim := .retainedNucleationFormula,
     expectedSteps := retainedLateNucleationDependencySteps },
   { claim := .tunnelingExpansionFormula,
     expectedSteps := tunnelingExpansionDependenceSteps },
   { claim := .mechanismResolution,
     expectedSteps := inflationaryProblemResolutionDependencySteps },
   { claim := .enlargedPatch,
     expectedSteps := smoothedLocalPatchDependencySteps },
   { claim := .baryonQualification,
     expectedSteps := baryonRegenerationQualificationDependencySteps },
   { claim := .monopoleHorizonFormula,
     expectedSteps := printedMonopoleHorizonFormulaDependencySteps },
   { claim := .strongTransitionMonopoleRevisionFormula,
     expectedSteps := revisedStrongTransitionMonopoleFormulaDependencySteps },
   { claim := .monopoleConclusion,
     expectedSteps := topologicalMonopoleQualificationDependencySteps },
   { claim := .volumeConnectivityDistinction,
     expectedSteps := convertedVolumeConnectivityDistinctionDependencySteps },
   { claim := .nearlyCompleteConvertedVolume,
     expectedSteps := nearlyCompleteConvertedVolumeDependencySteps },
   { claim := .nonviableOriginalScenario,
     expectedSteps := originalFalseVacuumNonviabilityDependencySteps },
   { claim := .conditionalRepair,
     expectedSteps := conditionalUniformBubbleRepairDependencySteps },
   { claim := .modificationOpen,
     expectedSteps := unresolvedViableModificationDependencySteps },
   { claim := .dilutedCharge,
     expectedSteps :=
       [.deriveDilutedCharge, .deriveReheatingEntropy, .stateVacuumSetup,
        .stateVacuumCalculation, .stateChargeSetup, .stateDilutionCalculation] },
   { claim := .inhomogeneousExit,
     expectedSteps :=
       [.deriveInhomogeneousExit, .stateExitSetup, .stateExitCalculation,
        .deriveClusterFailure, .derivePercolationOutcome, .statePercolationExpectation,
        .statePercolationCalculation, .stateClusterCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .flatnessFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .standardProblems,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .interpretiveInference] },
   { claim := .entropyResolution,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .displacedHorizon,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .vacuumSourceFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .nucleationSourceFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .retainedNucleationFormula,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple, .deferredCalculation] },
   { claim := .tunnelingExpansionFormula,
     expectedStatuses :=
       [.paperDerivation, .importedResult] },
   { claim := .mechanismResolution,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .enlargedPatch,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .importedResult, .authorExpectation] },
   { claim := .baryonQualification,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .monopoleHorizonFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .strongTransitionMonopoleRevisionFormula,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .monopoleConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .volumeConnectivityDistinction,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .controlledApproximation, .authorExpectation,
         .importedResult] },
   { claim := .nearlyCompleteConvertedVolume,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .nonviableOriginalScenario,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation,
         .deferredCalculation, .authorExpectation, .importedResult] },
   { claim := .conditionalRepair,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .physicalPrinciple,
         .deferredCalculation, .authorExpectation, .importedResult] },
   { claim := .modificationOpen,
     expectedStatuses :=
       [.openObligation, .interpretiveInference, .physicalPrinciple,
         .paperDerivation, .deferredCalculation, .authorExpectation,
         .importedResult] },
   { claim := .dilutedCharge,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .inhomogeneousExit,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference, .authorExpectation,
        .importedResult, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .standardProblems, expectedRoutes := [] },
   { route := .entropyResolution, expectedRoutes := [] },
   { route := .falseVacuumMechanism,
     expectedRoutes := [.entropyResolution] },
   { route := .localPatch,
     expectedRoutes := [.falseVacuumMechanism] },
   { route := .conservedQuantities,
     expectedRoutes := [.falseVacuumMechanism] },
   { route := .monopoles, expectedRoutes := [] },
   { route := .gracefulExit,
     expectedRoutes := [.falseVacuumMechanism] },
   { route := .modificationOutlook,
     expectedRoutes := [.gracefulExit] }]

inductive BoundaryId where
  | namedFlatnessFineTuningNotPrintedSourceFormulas
  | namedExponentialExpansionNotFalseVacuumSourceFormulas
  | zeroNaturalEngulfingCountNotSurvivalWithoutLocalFiniteness
  | auxiliaryBirthLabelNotCoveragePreservation
  | coordinateVolumeNotPhysicalNucleationIntensity
  | tunnelingFormNotGuaranteedLargeExpansion
  | convergentCorrectionNotExactExponentialDecay
  | pointProbabilityNotRealizedSpatialDensity
  | almostSureDensityNotSelectedHistoryTypicality
  | namedEntropyAmplificationNotPrintedScaleFactorRatio
  | horizonProblemNotFlatnessProblem
  | namedMonopoleHorizonBoundNotPrintedSourceFormulas
  | horizonBubbleRadiusNotMonopoleDensityEstimate
  | monopoleDensityEstimateNotPreskillObservation
  | revisedStrongTransitionBoundNotCoarseHorizonEstimate
  | stableTopologicalKnotNotMagneticMonopole
  | uncorrelatedBubbleFamilyNotCollectiveDefectProduction
  | exponentialExpansionNotTransitionCompletion
  | slowNucleationNotSubcriticalPercolation
  | nearlyCompleteConvertedVolumeNotPercolation
  | unboundedConvertedRegionNotPercolation
  | infinitePointCardinalityNotPercolation
  | percolationNotWholePhaseConnected
  | horizonAndFlatnessResolutionNotScenarioViability
  | displacedObservedHorizonNotHorizonAbsence
  | particleHorizonNotFutureEventHorizon
  | entropyDilutionNotBaryonRegeneration
  | conditionalBubbleRepairNotEstablishedModification
deriving DecidableEq, Repr

open InflationFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .particleHorizonNotFutureEventHorizon =>
      PaperFidelity.Separates
        (∀ reception : Real, 0 < reception →
          ∃ coordinate : Real, ¬RadiationHorizon.Reachable 1 reception coordinate)
        (∃ emission : Real, 0 < emission ∧ ∃ coordinate : Real,
          ∀ reception : Real, emission < reception →
            ¬RadiationHorizon.SignalFrom 1 emission reception coordinate)
  | .namedFlatnessFineTuningNotPrintedSourceFormulas =>
      PaperFidelity.Separates
        (StandardFlatnessFormulaReadout.Countermodels.NamedFlatnessFineTuningAt
          StandardFlatnessFormulaReadout.Countermodels.wrongNamedFlatnessFineTuning)
        (StandardFlatnessFormulaReadout.Countermodels.wrongNamedFlatnessFineTuning.SourceFormulaAt)
  | .namedExponentialExpansionNotFalseVacuumSourceFormulas =>
      PaperFidelity.Separates
        (FalseVacuumExpansionFormulaReadout.Countermodels.NamedExponentialExpansionAt
          FalseVacuumExpansionFormulaReadout.Countermodels.wrongNamedExpansion)
        (FalseVacuumExpansionFormulaReadout.Countermodels.wrongNamedExpansion.SourceFormulaAt)
  | .zeroNaturalEngulfingCountNotSurvivalWithoutLocalFiniteness =>
      PaperFidelity.Separates
        ((LightFrontNucleation.Countermodels.infiniteCoincidentBirths.engulfingBirthsAt
            LightFrontNucleation.Countermodels.unitStaticBackground 0 1).Infinite /\
          LightFrontNucleation.Countermodels.infiniteCoincidentBirths.engulfingCountAt
            LightFrontNucleation.Countermodels.unitStaticBackground 0 1 = 0)
        ((0 : LightFrontNucleation.CoordinateSpace) ∉
          LightFrontNucleation.Countermodels.infiniteCoincidentBirths.allConvertedAt
            LightFrontNucleation.Countermodels.unitStaticBackground 1)
  | .auxiliaryBirthLabelNotCoveragePreservation =>
      PaperFidelity.Separates
        ((LightFrontNucleation.Countermodels.isolatedAuxiliaryBirth.engulfingBirthsAt
            LightFrontNucleation.Countermodels.unitStaticBackground 0 1).Finite /\
          LightFrontNucleation.Countermodels.isolatedAuxiliaryBirth.occurs 0 /\
          ¬LightFrontNucleation.Countermodels.isolatedAuxiliaryBirth.realBirth 0)
        (LightFrontNucleation.Countermodels.isolatedAuxiliaryBirth.allConvertedAt
            LightFrontNucleation.Countermodels.unitStaticBackground 1 =
          LightFrontNucleation.Countermodels.isolatedAuxiliaryBirth.realConvertedAt
            LightFrontNucleation.Countermodels.unitStaticBackground 1)
  | .coordinateVolumeNotPhysicalNucleationIntensity =>
      PaperFidelity.Separates
        (LightFrontNucleation.Countermodels.rescaledStaticBackground.RegularAt /\
          LightFrontNucleation.Countermodels.rescaledStaticBackground.meanEngulfingCount 0 1 = Real.pi / 3)
        (LightFrontNucleation.Countermodels.coordinateOnlyMean
            LightFrontNucleation.Countermodels.rescaledStaticBackground 0 1 =
          LightFrontNucleation.Countermodels.rescaledStaticBackground.meanEngulfingCount 0 1)
  | .tunnelingFormNotGuaranteedLargeExpansion =>
      PaperFidelity.Separates
        (LightFrontNucleation.Countermodels.largeBarrierFastNucleation.PhysicalParametersAt /\
          LightFrontNucleation.Countermodels.largeBarrierFastNucleation.TunnelingFormulaAt /\
          LightFrontNucleation.Countermodels.largeBarrierFastNucleation.tunnelingPrefactor = 1 /\
          LightFrontNucleation.Countermodels.largeBarrierFastNucleation.barrierExponent = 10)
        (Real.exp 1 <= LightFrontNucleation.Countermodels.largeBarrierFastNucleation.expansionPerTimeConstant)
  | .convergentCorrectionNotExactExponentialDecay =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure LightFrontNucleation.Countermodels.exponentialControlLaw /\
          Filter.Tendsto LightFrontNucleation.Countermodels.delayedExponentCorrection Filter.atTop
            (nhds 1) /\
          ∀ time, 1 <= time ->
            LightFrontNucleation.Countermodels.delayedLifetimeSurvival time =
              Real.exp (-time + LightFrontNucleation.Countermodels.delayedExponentCorrection time))
        (∀ time, 0 <= time ->
          LightFrontNucleation.Countermodels.delayedLifetimeSurvival time = Real.exp (-time))
  | .pointProbabilityNotRealizedSpatialDensity =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure LightFrontNucleation.Countermodels.exponentialControlLaw /\
          (∀ point, LightFrontNucleation.Countermodels.pointConversionProbability point =
            LightFrontNucleation.Countermodels.pointConversionProbability 0) /\
          0 < LightFrontNucleation.Countermodels.pointConversionProbability 0 /\
          LightFrontNucleation.Countermodels.pointConversionProbability 0 < 1 /\
          ∀ sample, ConvertedRegionGeometry.SpatialDensityAt
            (LightFrontNucleation.Countermodels.globallySwitchedRegion sample)
            (if sample <= 1 then 1 else 0))
        (∃ sample, ConvertedRegionGeometry.SpatialDensityAt
          (LightFrontNucleation.Countermodels.globallySwitchedRegion sample)
          (LightFrontNucleation.Countermodels.pointConversionProbability 0))
  | .almostSureDensityNotSelectedHistoryTypicality =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure LightFrontNucleation.Countermodels.exponentialControlLaw /\
          (∀ᵐ sample ∂LightFrontNucleation.Countermodels.exponentialControlLaw,
            ConvertedRegionGeometry.SpatialDensityAt
              (LightFrontNucleation.Countermodels.nullExceptionalRegion sample) 1) /\
          ConvertedRegionGeometry.SpatialDensityAt
            (LightFrontNucleation.Countermodels.nullExceptionalRegion 0) 0)
        (ConvertedRegionGeometry.SpatialDensityAt
          (LightFrontNucleation.Countermodels.nullExceptionalRegion 0) 1)
  | .namedEntropyAmplificationNotPrintedScaleFactorRatio =>
      PaperFidelity.Separates
        (Countermodels.hasNamedEntropyDensityAmplification
          Countermodels.wrongEntropyScaleFactorModel)
        (Countermodels.retainsEquationThreeFourRatio
          Countermodels.wrongEntropyScaleFactorModel)
  | .horizonProblemNotFlatnessProblem =>
      PaperFidelity.Separates
        Countermodels.horizonOnlyProfile.HasHorizonProblem
        Countermodels.horizonOnlyProfile.HasFlatnessProblem
  | .namedMonopoleHorizonBoundNotPrintedSourceFormulas =>
      PaperFidelity.Separates
        (MonopoleHorizonFormulaReadout.Countermodels.NamedMonopoleHorizonBoundAt
          MonopoleHorizonFormulaReadout.Countermodels.namedBoundWithoutPrintedEquations)
        (MonopoleHorizonFormulaReadout.Countermodels.namedBoundWithoutPrintedEquations
          |>.SourceFormulaAt)
  | .horizonBubbleRadiusNotMonopoleDensityEstimate =>
      PaperFidelity.Separates
        (MonopoleHorizonFormulaReadout.Countermodels.horizonRadiusWithoutMonopoleDensity
          |>.EquationFourOneBubbleHorizonBoundAt)
        (MonopoleHorizonFormulaReadout.Countermodels.horizonRadiusWithoutMonopoleDensity
          |>.EquationFourTwoMonopoleDensityEstimateAt)
  | .monopoleDensityEstimateNotPreskillObservation =>
      PaperFidelity.Separates
        ((MonopoleHorizonFormulaReadout.Countermodels.densityEstimateWithoutPreskillObservation
            |>.EquationFourOneBubbleHorizonBoundAt) ∧
          (MonopoleHorizonFormulaReadout.Countermodels.densityEstimateWithoutPreskillObservation
            |>.EquationFourTwoMonopoleDensityEstimateAt))
        (MonopoleHorizonFormulaReadout.Countermodels.densityEstimateWithoutPreskillObservation
          |>.EquationFourThreePreskillAbundanceBoundAt)
  | .revisedStrongTransitionBoundNotCoarseHorizonEstimate =>
      PaperFidelity.Separates
        (StrongTransitionMonopoleRevisionReadout.Countermodels.revisedBoundWithoutCoarseEstimate
          |>.SourceRevisionAt)
        (StrongTransitionMonopoleRevisionReadout.Countermodels.revisedBoundWithoutCoarseEstimate
          |>.CoarseHorizonEstimateSatisfiedAt)
  | .stableTopologicalKnotNotMagneticMonopole =>
      PaperFidelity.Separates
        (Countermodels.topologicalHiggsKnot Countermodels.stableNeutralKnot ∧
          Countermodels.topologicallyStable Countermodels.stableNeutralKnot)
        (Countermodels.isMagneticMonopole Countermodels.stableNeutralKnot)
  | .uncorrelatedBubbleFamilyNotCollectiveDefectProduction =>
      PaperFidelity.Separates
        (Countermodels.hasDistinctUncorrelatedMembers
          Countermodels.selectedBubbleFamily)
        (Countermodels.familyProducesDefect
          Countermodels.selectedBubbleFamily)
  | .exponentialExpansionNotTransitionCompletion =>
      PaperFidelity.Separates
        Countermodels.expandingButIncomplete.Expanded
        Countermodels.expandingButIncomplete.TransitionCompleted
  | .slowNucleationNotSubcriticalPercolation =>
      PaperFidelity.Separates
        Countermodels.slowButNotSubcritical.Slow
        Countermodels.slowButNotSubcritical.BelowPercolationThreshold
  | .nearlyCompleteConvertedVolumeNotPercolation =>
      PaperFidelity.Separates
        Countermodels.fragmentedNearCompleteConversion.ArbitrarilyLargeConvertedFraction
        Countermodels.fragmentedNearCompleteConversion.EverPercolates
  | .unboundedConvertedRegionNotPercolation =>
      PaperFidelity.Separates
        (Countermodels.fragmentedNearCompleteConversion.PhysicalAt /\
          ¬Bornology.IsBounded (Countermodels.fragmentedNearCompleteConversion.convertedAt 1))
        Countermodels.fragmentedNearCompleteConversion.EverPercolates
  | .infinitePointCardinalityNotPercolation =>
      PaperFidelity.Separates
        ((ConvertedRegionGeometry.cube 0 (1 / 4)).Infinite /\
          Bornology.IsBounded (ConvertedRegionGeometry.cube 0 (1 / 4)))
        (ConvertedRegionGeometry.Percolates (ConvertedRegionGeometry.cube 0 (1 / 4)))
  | .percolationNotWholePhaseConnected =>
      PaperFidelity.Separates
        (ConvertedRegionGeometry.Percolates ConvertedRegionGeometry.splitConvertedRegion)
        (IsPreconnected ConvertedRegionGeometry.splitConvertedRegion)
  | .horizonAndFlatnessResolutionNotScenarioViability =>
      PaperFidelity.Separates
        (Countermodels.successfulInflationSolution.Solves
          .supercoolingExpansion .falseVacuumUniverse fun target =>
            target = .horizon ∨ target = .flatness)
        (Countermodels.nonviableInflation.Viable
          .supercoolingExpansion .falseVacuumUniverse)
  | .displacedObservedHorizonNotHorizonAbsence =>
      PaperFidelity.Separates
        Countermodels.displacedHorizon.HorizonBeyondObservedScale
        (¬Countermodels.displacedHorizon.HorizonExists)
  | .entropyDilutionNotBaryonRegeneration =>
      PaperFidelity.Separates
        Countermodels.dilutedWithoutRegeneration.DilutedByExpansion
        Countermodels.dilutedWithoutRegeneration.RegeneratedAfterReheating
  | .conditionalBubbleRepairNotEstablishedModification =>
      PaperFidelity.Separates
        Countermodels.uniformBubblesWithUnresolvedObligations.ConditionallyRepairsBubbleExit
        Countermodels.uniformBubblesWithUnresolvedObligations.ViableModificationEstablished

set_option maxRecDepth 300000 in
set_option maxHeartbeats 50000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedFlatnessFineTuningNotPrintedSourceFormulas =>
      exact
        StandardFlatnessFormulaReadout.Countermodels.named_flatness_fine_tuning_does_not_supply_source_formulas
  | namedExponentialExpansionNotFalseVacuumSourceFormulas =>
      exact
        FalseVacuumExpansionFormulaReadout.Countermodels.named_exponential_expansion_does_not_supply_false_vacuum_source_formulas
  | zeroNaturalEngulfingCountNotSurvivalWithoutLocalFiniteness =>
      exact
        LightFrontNucleation.Countermodels.zero_natural_count_without_local_finiteness_does_not_mean_survival
  | auxiliaryBirthLabelNotCoveragePreservation =>
      exact
        LightFrontNucleation.Countermodels.an_auxiliary_label_alone_does_not_preserve_the_converted_region
  | coordinateVolumeNotPhysicalNucleationIntensity =>
      exact
        LightFrontNucleation.Countermodels.coordinate_volume_alone_does_not_supply_the_physical_nucleation_intensity
  | tunnelingFormNotGuaranteedLargeExpansion =>
      exact
        LightFrontNucleation.Countermodels.tunneling_form_and_a_large_barrier_do_not_guarantee_large_expansion
  | convergentCorrectionNotExactExponentialDecay =>
      exact
        LightFrontNucleation.Countermodels.a_convergent_exponent_correction_does_not_give_exact_exponential_decay
  | pointProbabilityNotRealizedSpatialDensity =>
      exact
        LightFrontNucleation.Countermodels.point_probabilities_do_not_determine_a_realized_spatial_density
  | almostSureDensityNotSelectedHistoryTypicality =>
      exact
        LightFrontNucleation.Countermodels.almost_sure_spatial_density_does_not_select_a_typical_history
  | namedEntropyAmplificationNotPrintedScaleFactorRatio =>
      exact
        Countermodels.entropy_amplification_label_does_not_supply_equation_three_four_ratio
  | horizonProblemNotFlatnessProblem =>
      exact Countermodels.horizon_problem_does_not_imply_flatness_problem
  | namedMonopoleHorizonBoundNotPrintedSourceFormulas =>
      exact
        MonopoleHorizonFormulaReadout.Countermodels.named_monopole_horizon_bound_does_not_supply_printed_formulas
  | horizonBubbleRadiusNotMonopoleDensityEstimate =>
      exact
        MonopoleHorizonFormulaReadout.Countermodels.bubble_horizon_bound_does_not_supply_monopole_density_estimate
  | monopoleDensityEstimateNotPreskillObservation =>
      obtain ⟨horizon, density, notObservation⟩ :=
        MonopoleHorizonFormulaReadout.Countermodels.horizon_density_estimate_does_not_supply_preskill_observational_bound
      exact ⟨⟨horizon, density⟩, notObservation⟩
  | revisedStrongTransitionBoundNotCoarseHorizonEstimate =>
      exact
        StrongTransitionMonopoleRevisionReadout.Countermodels.revised_strong_transition_bound_does_not_imply_coarse_horizon_estimate
  | stableTopologicalKnotNotMagneticMonopole =>
      obtain ⟨knot, stable, notMonopole⟩ :=
        Countermodels.topological_stability_alone_does_not_define_magnetic_monopole
      exact ⟨⟨knot, stable⟩, notMonopole⟩
  | uncorrelatedBubbleFamilyNotCollectiveDefectProduction =>
      exact
        Countermodels.uncorrelated_bubble_family_without_collective_coalescence_does_not_produce_defect
  | exponentialExpansionNotTransitionCompletion =>
      exact
        Countermodels.exponential_expansion_does_not_imply_phase_transition_completion
  | slowNucleationNotSubcriticalPercolation =>
      exact Countermodels.slow_nucleation_does_not_establish_subcritical_percolation
  | nearlyCompleteConvertedVolumeNotPercolation =>
      obtain ⟨nearComplete, noPercolation, _unbounded⟩ :=
        Countermodels.arbitrarily_large_converted_fraction_does_not_imply_percolation
      exact ⟨nearComplete, noPercolation⟩
  | unboundedConvertedRegionNotPercolation =>
      obtain ⟨nearComplete, noPercolation, unbounded⟩ :=
        Countermodels.arbitrarily_large_converted_fraction_does_not_imply_percolation
      exact ⟨⟨nearComplete.1, unbounded 1 (by norm_num)⟩, noPercolation⟩
  | infinitePointCardinalityNotPercolation =>
      obtain ⟨infinite, bounded, noPercolation⟩ :=
        ConvertedRegionGeometry.a_bounded_cube_has_infinitely_many_points_without_percolating
          (1 / 4) (by norm_num)
      exact ⟨⟨infinite, bounded⟩, noPercolation⟩
  | percolationNotWholePhaseConnected =>
      exact ConvertedRegionGeometry.percolation_does_not_require_the_entire_phase_to_be_connected
  | horizonAndFlatnessResolutionNotScenarioViability =>
      exact Countermodels.solving_horizon_and_flatness_does_not_imply_viability
  | displacedObservedHorizonNotHorizonAbsence =>
      obtain ⟨horizonExists, beyondObserved⟩ :=
        Countermodels.resolving_observed_horizon_problem_does_not_remove_horizon
      exact ⟨beyondObserved, fun absent => absent horizonExists⟩
  | particleHorizonNotFutureEventHorizon =>
      exact RadiationHorizon.Countermodels.a_finite_particle_horizon_does_not_imply_a_future_event_horizon
  | entropyDilutionNotBaryonRegeneration =>
      exact Countermodels.entropy_dilution_does_not_supply_baryogenesis
  | conditionalBubbleRepairNotEstablishedModification =>
      obtain ⟨repair, _notTrigger, _notParticle, notViable⟩ :=
        Countermodels.conditional_bubble_repair_does_not_establish_modified_viability
      exact ⟨repair, notViable⟩

theorem fidelity_certificate
    {T : CosmologyTypes}
    (context : SemanticContext T)
    (standard : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardProblems)
    (entropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyResolution)
    (vacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .falseVacuumMechanism)
    (patch : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localPatch)
    (charges : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservedQuantities)
    (monopoles : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoles)
    (exit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gracefulExit)
    (modification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modificationOutlook) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | standardProblems => exact standard
  | entropyResolution => exact entropy
  | falseVacuumMechanism => exact vacuum
  | localPatch => exact patch
  | conservedQuantities => exact charges
  | monopoles => exact monopoles
  | gracefulExit => exact exit
  | modificationOutlook => exact modification

end Fidelity

namespace SemanticContext

theorem certified_mechanism_retains_actual_nucleation_survival
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .falseVacuumMechanism) :
    context.framework.ActualNucleationSourceFormulaAt context.initial context.phase context.rate := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .falseVacuumMechanism .nucleationSourceFormula (.atom .actualNucleationSourceFormula)
    certificate (by change ClaimId.nucleationSourceFormula ∈ falseVacuumMechanismRoute.outputs; decide) (by rfl)

theorem certified_mechanism_retains_the_scoped_late_nucleation_approximation
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .falseVacuumMechanism) :
    context.framework.RetainedNucleationSourceFormulaAt context.initial context.phase := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .falseVacuumMechanism .retainedNucleationFormula (.atom .retainedNucleationSourceFormula)
    certificate (by change ClaimId.retainedNucleationFormula ∈ falseVacuumMechanismRoute.outputs; decide) (by rfl)

theorem certified_mechanism_retains_tunneling_parameter_dependence
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .falseVacuumMechanism) :
    context.framework.TunnelingExpansionFormulaAt context.initial context.phase := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .falseVacuumMechanism .tunnelingExpansionFormula (.atom .tunnelingExpansionFormula)
    certificate (by change ClaimId.tunnelingExpansionFormula ∈ falseVacuumMechanismRoute.outputs; decide) (by rfl)

theorem certified_exit_route_retains_actual_spatial_density_and_connectivity
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gracefulExit) :
    (context.framework.phaseConversionHistory context.initial context.phase).ArbitrarilyLargeConvertedFraction /\
      ¬(context.framework.phaseConversionHistory context.initial context.phase).EverPercolates := by
  have result : context.interpretAtom .largeConvertedFractionWithoutPercolation :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .gracefulExit .volumeConnectivityDistinction (.atom .largeConvertedFractionWithoutPercolation)
      certificate (by change ClaimId.volumeConnectivityDistinction ∈ gracefulExitRoute.outputs; decide) (by rfl)
  exact result

theorem certified_exit_route_retains_nucleation_derived_volume_conversion
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gracefulExit) :
    (context.framework.phaseConversionHistory context.initial context.phase).ArbitrarilyLargeConvertedFraction := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .gracefulExit .nearlyCompleteConvertedVolume (.atom .nearlyCompleteConvertedVolume)
    certificate (by change ClaimId.nearlyCompleteConvertedVolume ∈ gracefulExitRoute.outputs; decide) (by rfl)

theorem certified_exit_route_retains_bounded_actual_components_at_every_positive_time
    {T : CosmologyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gracefulExit)
    (time : Real) (positive : 0 < time)
    (point : ConvertedRegionGeometry.Space)
    (converted : point ∈ (context.framework.phaseConversionHistory context.initial context.phase).convertedAt time) :
    Bornology.IsBounded (connectedComponentIn
      ((context.framework.phaseConversionHistory context.initial context.phase).convertedAt time) point) := by
  have noPercolation :=
    (context.certified_exit_route_retains_actual_spatial_density_and_connectivity certificate).2
  by_contra unbounded
  exact noPercolation ⟨time, positive, point, converted, unbounded⟩

end SemanticContext

end PhysicsLogic.Papers.Guth1981
