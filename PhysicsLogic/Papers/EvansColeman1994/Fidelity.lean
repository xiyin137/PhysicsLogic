import PhysicsLogic.Papers.EvansColeman1994.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for EvansColeman1994

Radiation-fluid threshold setup, printed equation-of-state and black-hole scaling formulas, numerical critical exponents, self-similar critical regions, causal-scope boundaries, and qualified naked-singularity suggestions remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994

open PhysicsLogic.Logic

namespace Fidelity

open RadiationFluidThresholdFormulaReadout.Countermodels
open Countermodels

def criticalScalingDependencySteps : List StepId :=
  [.inferCriticalScaling, .stateThresholdSetup, .calculateThresholdOutcomes,
   .fitBlackHoleMassScaling, .stateVanishingMassBridge]

def localSimilarityResultDependencySteps : List StepId :=
  [.inferLocalSimilarityResult, .stateSimilaritySetup, .calculateSelfSimilarSolution,
   .retainNonAsymptoticFlatness, .stateLocalScopeBridge]

def sonicCharacteristicDependencySteps : List StepId :=
  [.deriveSonicCharacteristic, .stateSimilaritySetup, .calculateSelfSimilarSolution]

def intermediateResultDependencySteps : List StepId :=
  [.inferIntermediateAsymptotic, .calculateIntermediateAsymptotic]

def singularityLimitsDependencySteps : List StepId :=
  [.deriveSingularityLimits, .importCurvatureCalculation,
   .stateIndexCalibration, .importLapseCalculation]

def observedRedshiftDependencySteps : List StepId :=
  [.deriveObservedRedshift, .stateIndexCalibration, .importLapseCalculation,
   .stateObserverTransport]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .stateThresholdSetup, .fitBlackHoleMassScaling,
   .inferCriticalScaling, .calculateThresholdOutcomes, .stateVanishingMassBridge,
   .inferLocalSimilarityResult, .stateSimilaritySetup, .calculateSelfSimilarSolution,
   .deriveSonicCharacteristic,
   .retainNonAsymptoticFlatness, .stateLocalScopeBridge, .inferIntermediateAsymptotic,
   .calculateIntermediateAsymptotic, .deriveSingularityLimits,
   .retainCriticalContinuationExpectation,
   .deriveNoncriticalNonpersistence,
   .importCurvatureCalculation, .stateIndexCalibration, .importLapseCalculation,
   .deriveObservedRedshift, .stateObserverTransport,
   .retainQualifiedSingularityInterpretation, .retainMeasureZeroExpectation,
   .retainCrossModelExponentInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .thresholdSetup, expectedSteps := [.stateThresholdSetup] },
   { claim := .outcomeCalculation, expectedSteps := [.calculateThresholdOutcomes] },
   { claim := .massCalculation, expectedSteps := [.fitBlackHoleMassScaling] },
   { claim := .limitBridge, expectedSteps := [.stateVanishingMassBridge] },
   { claim := .criticalScaling, expectedSteps := criticalScalingDependencySteps },
   { claim := .similaritySetup, expectedSteps := [.stateSimilaritySetup] },
   { claim := .similarityCalculation, expectedSteps := [.calculateSelfSimilarSolution] },
   { claim := .sonicCharacteristic, expectedSteps := sonicCharacteristicDependencySteps },
   { claim := .notAsymptoticallyFlat,
     expectedSteps := [.retainNonAsymptoticFlatness, .stateSimilaritySetup, .calculateSelfSimilarSolution] },
   { claim := .localScopeBridge, expectedSteps := [.stateLocalScopeBridge] },
   { claim := .localSimilarityResult, expectedSteps := localSimilarityResultDependencySteps },
   { claim := .intermediateCalculation, expectedSteps := [.calculateIntermediateAsymptotic] },
   { claim := .intermediateResult, expectedSteps := intermediateResultDependencySteps },
   { claim := .criticalContinuationExpectation, expectedSteps := [.retainCriticalContinuationExpectation] },
   { claim := .noncriticalNonpersistence, expectedSteps := [.deriveNoncriticalNonpersistence,
       .calculateIntermediateAsymptotic, .retainCriticalContinuationExpectation] },
   { claim := .curvatureCalculation, expectedSteps := [.importCurvatureCalculation] },
   { claim := .indexCalibration, expectedSteps := [.stateIndexCalibration] },
   { claim := .lapseCalculation, expectedSteps := [.importLapseCalculation] },
   { claim := .singularityLimits, expectedSteps := singularityLimitsDependencySteps },
   { claim := .observerTransport, expectedSteps := [.stateObserverTransport] },
   { claim := .observedRedshift, expectedSteps := observedRedshiftDependencySteps },
   { claim := .singularityInterpretation, expectedSteps := [.retainQualifiedSingularityInterpretation] },
   { claim := .measureZeroExpectation, expectedSteps := [.retainMeasureZeroExpectation] },
   { claim := .exponentInterpretation, expectedSteps := [.retainCrossModelExponentInterpretation] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .thresholdSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .outcomeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .massCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .limitBridge,
     expectedStatuses := [.conjecture] },
   { claim := .criticalScaling,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .conjecture] },
   { claim := .similaritySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .similarityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .sonicCharacteristic,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .notAsymptoticallyFlat,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .localScopeBridge,
     expectedStatuses := [.authorExpectation] },
   { claim := .localSimilarityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .authorExpectation] },
   { claim := .intermediateCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .intermediateResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .criticalContinuationExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .noncriticalNonpersistence,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .authorExpectation] },
   { claim := .curvatureCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .indexCalibration,
     expectedStatuses := [.openObligation] },
   { claim := .lapseCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .singularityLimits,
     expectedStatuses := [.paperDerivation, .importedResult, .openObligation] },
   { claim := .observerTransport,
     expectedStatuses := [.openObligation] },
   { claim := .observedRedshift,
     expectedStatuses := [.paperDerivation, .importedResult, .openObligation] },
   { claim := .singularityInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .measureZeroExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .exponentInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .controlledApproximation,
       .paperDerivation, .conjecture, .importedResult, .openObligation,
       .interpretiveInference, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .thresholdScaling, expectedRoutes := [] },
   { route := .localSelfSimilarConstruction, expectedRoutes := [] },
   { route := .intermediateAsymptotics, expectedRoutes := [] },
   { route := .qualifiedSingularity, expectedRoutes := [] },
   { route := .crossModelExponent, expectedRoutes := [] },
   { route := .completeAssessment, expectedRoutes := [.thresholdScaling, .localSelfSimilarConstruction, .intermediateAsymptotics, .qualifiedSingularity, .crossModelExponent] }]

inductive BoundaryId where
  | namedCriticalScalingNotPrintedRadiationFluidFormulas
  | localSelfSimilarityNotAsymptoticFlatness
  | nearCriticalApproachNotPersistentSimilarity
  | finiteMetricComparisonNotDynamicalSolution
  | calibratedSimilarityIndexNotExact
  | calibratedGeometryNotDynamicalSolution
  | numericalExponentAgreementNotUniversalityProof
  | radiationEquationOfStateNotSonicRegularity
  | centerRegularityNotSonicRegularity
  | centerRegularityNotBoundaryRegularity
  | centerRegularityNotFieldEquations
  | sonicRegularityNotSimilarityEigenvalue
  | outgoingCharacteristicNotIngoingBranch
  | properSoundSpeedNotCoordinateCharacteristic
  | vacuumDegeneracyNotAcousticSpeed
  | similarityEigenvalueNotMassScalingExponent
  | printedLocalGeometryNotAsymptoticFlatness
  | nonzeroAsymptoticMassRatioNotFiniteMassExterior
  | positiveThresholdNotPrintedCriticalStrength
  | massExponentNotPrintedFitCoefficient
  | singleGridFitNotSecondGridFit
  | finiteObservedMassRangeNotAllScaleLaw
  | nonzeroGapNotPreciselyCritical
  | nonzeroGapNotIntermediateScaleHierarchy
  | inhabitedIntermediateRegionNotPersistentSimilarity
  | controlledDepartureNotExactPowerLaw
  | finiteDepartureNotPermanentFailure
  | metricSamplesNotFullFluidAgreement
  | exteriorMismatchNotInnerDeparture
  | vanishingLapseNotUnitNormalization
  | criticalPointNullityDependsOnMeasure
  | positiveCurvatureNotSingularLimit
  | properClockNotCoordinateClock
  | densityScalingNotFieldBinding
  | lapseScalingNotBoundaryBinding
  | divergentReadoutNotGeometricCurvature
  | radiationMatterNotGeometricIdentity
  | vanishingLapseNotObservedRedshift
  | conservedPhotonEnergyNotReceivingClockControl
  | nullTrajectoryNotAffinePhotonTransport
  | geodesicTransportNotSelectedProfile
  | boundaryEmissionNeedsFutureGeometry
  | massExponentNotRedshiftExponent
  | finiteFitsNotZeroMassLimit
  | finitePolarEstimatorNotExactHorizon
  | calibratedThresholdNotExact
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCriticalScalingNotPrintedRadiationFluidFormulas =>
      PaperFidelity.Separates
        (NamedCriticalScalingOutputAt wrongNamedRadiationFluidScalingReadout)
        (wrongNamedRadiationFluidScalingReadout.SourceFormulaAt)
  | .localSelfSimilarityNotAsymptoticFlatness =>
      PaperFidelity.Separates
        (HasLocalSelfSimilarCriticalRegion radiationCriticalScopeBoundary)
        (HasFlatRadialTailAtComparisonTime radiationCriticalScopeBoundary)
  | .nearCriticalApproachNotPersistentSimilarity =>
      PaperFidelity.Separates
        (Intermediate.ObservedAgreement Intermediate.finitelyMatchingEvolution
          Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
          Intermediate.comparisonSamples {.radialMetric} (fun _ => 0))
        (Intermediate.PointwisePersistence Intermediate.finitelyMatchingEvolution
          Similarity.Profile.homotheticNonSolution)
  | .calibratedSimilarityIndexNotExact =>
      PaperFidelity.Separates
        (Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates)
        (Construction.calibratedKinematicProfile.index = Similarity.originalReport.similarityIndex)
  | .finiteMetricComparisonNotDynamicalSolution =>
      PaperFidelity.Separates
        (Intermediate.ObservedAgreement Intermediate.finitelyMatchingEvolution
          Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
          Intermediate.comparisonSamples {.radialMetric} (fun _ => 0))
        (Similarity.Profile.homotheticNonSolution.RadiationFieldEquations)
  | .calibratedGeometryNotDynamicalSolution =>
      PaperFidelity.Separates
        (Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates)
        (Construction.calibratedKinematicProfile.RadiationFieldEquations)
  | .numericalExponentAgreementNotUniversalityProof =>
      PaperFidelity.Separates
        (HasNumericallyAgreeingMatterExponents radiationCriticalScopeBoundary)
        (HasMathematicallyUniversalMatterExponent radiationCriticalScopeBoundary)
  | .radiationEquationOfStateNotSonicRegularity =>
      PaperFidelity.Separates
        (HasRadiationSoundSpeed Regularity.centerRegularProfile)
        (HasRegularAcousticSonicPoint Regularity.centerRegularProfile)
  | .centerRegularityNotSonicRegularity =>
      PaperFidelity.Separates
        (HasRegularSimilarityCenter Regularity.centerRegularProfile)
        (HasRegularAcousticSonicPoint Regularity.centerRegularProfile)
  | .centerRegularityNotBoundaryRegularity =>
      PaperFidelity.Separates
        (Regularity.RegularCenter Regularity.centerRegularProfile)
        (Regularity.RegularSimilarityBoundary Regularity.centerRegularProfile)
  | .centerRegularityNotFieldEquations =>
      PaperFidelity.Separates
        (Regularity.RegularCenter Regularity.centerRegularProfile)
        Regularity.centerRegularProfile.RadiationFieldEquations
  | .sonicRegularityNotSimilarityEigenvalue =>
      PaperFidelity.Separates
        (HasRegularAcousticSonicPoint Regularity.sonicButUncalibratedProfile)
        (Similarity.Within (1 / 1000) Regularity.sonicButUncalibratedProfile.index
          Similarity.originalReport.similarityIndex)
  | .outgoingCharacteristicNotIngoingBranch =>
      PaperFidelity.Separates
        (AcousticCharacteristics.Countermodels.nonunitRestRadiation.Admissible /\
          AcousticCharacteristics.Countermodels.nonunitRestRadiation.CharacteristicAt
            AcousticCharacteristics.Countermodels.nonunitRestRadiation.outgoingSpeed)
        (AcousticCharacteristics.Countermodels.nonunitRestRadiation.outgoingSpeed =
          AcousticCharacteristics.Countermodels.nonunitRestRadiation.ingoingSpeed)
  | .properSoundSpeedNotCoordinateCharacteristic =>
      PaperFidelity.Separates
        (AcousticCharacteristics.Countermodels.nonunitRestRadiation.Admissible /\
          (AcousticCharacteristics.Countermodels.nonunitRestRadiation.principalSymbol
            Similarity.Profile.radiationSoundSpeed).det = -(200 / 9))
        (AcousticCharacteristics.Countermodels.nonunitRestRadiation.CharacteristicAt
          Similarity.Profile.radiationSoundSpeed)
  | .vacuumDegeneracyNotAcousticSpeed =>
      PaperFidelity.Separates
        (0 < AcousticCharacteristics.Countermodels.vacuumState.lapse /\
          0 < AcousticCharacteristics.Countermodels.vacuumState.radialMetric /\
          AcousticCharacteristics.Countermodels.vacuumState.density = 0 /\
          ∀ speed, AcousticCharacteristics.Countermodels.vacuumState.CharacteristicAt speed)
        (0 = AcousticCharacteristics.Countermodels.vacuumState.ingoingSpeed ∨
          0 = AcousticCharacteristics.Countermodels.vacuumState.outgoingSpeed)
  | .similarityEigenvalueNotMassScalingExponent =>
      PaperFidelity.Separates
        (HasCalibratedSimilarityIndex
          Construction.calibratedKinematicProfile)
        (HasMassExponentAsSimilarityIndex
          Construction.calibratedKinematicProfile
          RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit)
  | .printedLocalGeometryNotAsymptoticFlatness =>
      PaperFidelity.Separates
        (Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates)
        (HasAsymptoticallyFlatSimilarityMetric
          Construction.calibratedKinematicProfile)
  | .nonzeroAsymptoticMassRatioNotFiniteMassExterior =>
      PaperFidelity.Separates
        (Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates)
        (HasVanishingAsymptoticMassRatio
          Construction.calibratedKinematicProfile)
  | .positiveThresholdNotPrintedCriticalStrength =>
      PaperFidelity.Separates
        (HasPositiveCriticalThreshold wrongPositiveCriticalThreshold)
        (HasPrintedCriticalThreshold wrongPositiveCriticalThreshold)
  | .massExponentNotPrintedFitCoefficient =>
      PaperFidelity.Separates
        (HasPrintedBlackHoleMassExponent wrongBlackHoleMassCoefficient)
        (HasPrintedBlackHoleMassCoefficient wrongBlackHoleMassCoefficient)
  | .singleGridFitNotSecondGridFit =>
      PaperFidelity.Separates
        (HasCoarseGridMassFit unconfirmedFineGridMassFit)
        (HasIndependentTwoGridMassFit unconfirmedFineGridMassFit)
  | .finiteObservedMassRangeNotAllScaleLaw =>
      PaperFidelity.Separates
        (HasObservedTwoDecadeMassScaling syntheticFiniteMassFit.report ∧
          syntheticFiniteMassFit.TwoGridFitAt)
        (HasBeyondObservedRangeMassScaling syntheticFiniteMassFit)
  | .nonzeroGapNotPreciselyCritical =>
      PaperFidelity.Separates
        (Intermediate.DepartureFit.Approximate ⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩)
        ((⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩ : Intermediate.DepartureFit).gap = 0)
  | .nonzeroGapNotIntermediateScaleHierarchy =>
      PaperFidelity.Separates
        (Intermediate.DepartureFit.Approximate ⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩)
        (Intermediate.ScaleWindow.Separated ⟨3, 3 / 5, 1 / 10⟩)
  | .inhabitedIntermediateRegionNotPersistentSimilarity =>
      PaperFidelity.Separates
        (Intermediate.comparisonWindow.Separated /\ Intermediate.comparisonSamples.Nonempty)
        (Intermediate.PointwisePersistence Intermediate.finitelyMatchingEvolution
          Similarity.Profile.homotheticNonSolution)
  | .controlledDepartureNotExactPowerLaw =>
      PaperFidelity.Separates
        (Intermediate.DepartureFit.Approximate ⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩)
        ((3 / 5 : Real) = 2 * (1 / 4 : Real) ^ (1 : Real))
  | .finiteDepartureNotPermanentFailure =>
      PaperFidelity.Separates
        (Intermediate.ObservedAgreement Intermediate.returningEvolution
            Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
            Intermediate.comparisonSamples {.radialMetric} (fun _ => 0) /\
          Intermediate.ObservedLaterDeparture Intermediate.returningEvolution
            Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
            Intermediate.comparisonSamples {.radialMetric} (fun _ => 0))
        (¬ Intermediate.PointwisePersistence Intermediate.returningEvolution
          Similarity.Profile.homotheticNonSolution)
  | .metricSamplesNotFullFluidAgreement =>
      PaperFidelity.Separates
        (Intermediate.ObservedAgreement Intermediate.sameMetricDifferentDensity
          Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
          Intermediate.comparisonSamples {.radialMetric} (fun _ => 0))
        (Intermediate.FiniteAgreement Intermediate.sameMetricDifferentDensity
          Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
          Intermediate.comparisonSamples (fun _ => 0))
  | .exteriorMismatchNotInnerDeparture =>
      PaperFidelity.Separates
        (Intermediate.ObservedAgreement Intermediate.exteriorOnlyMismatch
            Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
            Intermediate.comparisonSamples {.radialMetric} (fun _ => 0) /\
          Intermediate.LaterDeparture Intermediate.exteriorOnlyMismatch
            Similarity.Profile.homotheticNonSolution Intermediate.comparisonSamples (fun _ => 0))
        (Intermediate.ObservedLaterDeparture Intermediate.exteriorOnlyMismatch
          Similarity.Profile.homotheticNonSolution Intermediate.comparisonWindow
          Intermediate.comparisonSamples {.radialMetric} (fun _ => 0))
  | .vanishingLapseNotUnitNormalization =>
      PaperFidelity.Separates
        Singularity.nonunitLapseNormalization.LapseVanishes
        Singularity.nonunitLapseNormalization.UnitNormalizedLapse
  | .criticalPointNullityDependsOnMeasure =>
      PaperFidelity.Separates
        (MeasureTheory.volume ({0} : Set Real) = 0)
        ((MeasureTheory.Measure.dirac (0 : Real)) ({0} : Set Real) = 0)
  | .positiveCurvatureNotSingularLimit =>
      PaperFidelity.Separates
        (Singularity.boundedCurvature.RadiationCurvatureIdentity /\
          ∀ properTime, 0 < Singularity.boundedCurvature.ricciSquare properTime)
        Singularity.boundedCurvature.CurvatureDiverges
  | .properClockNotCoordinateClock =>
      PaperFidelity.Separates
        (SingularityFields.quadraticTrace.MatchesProfile SingularityFields.quadraticProfile /\
          SingularityFields.quadraticClock.IsProperFor SingularityFields.quadraticTrace)
        (SingularityFields.identityClock.IsProperFor SingularityFields.quadraticTrace)
  | .densityScalingNotFieldBinding =>
      PaperFidelity.Separates
        (SingularityFields.doubledDensityReadout.DensityScaling (2 * (1 / (4 * Real.pi))))
        (SingularityFields.DensityMatches SingularityFields.doubledDensityReadout
          SingularityFields.quadraticTrace SingularityFields.quadraticClock)
  | .lapseScalingNotBoundaryBinding =>
      PaperFidelity.Separates
        (Singularity.nonunitLapseNormalization.LapseAsymptotics 2)
        (SingularityFields.BoundaryLapseMatches Singularity.nonunitLapseNormalization
          Regularity.boundaryRegularProfile)
  | .vanishingLapseNotObservedRedshift =>
      PaperFidelity.Separates
        (Singularity.nonunitLapseNormalization.LapseVanishes /\
          Singularity.uncontrolledTransfer.PhysicalEndpoints /\
          Singularity.uncontrolledTransfer.EmissionMatches Singularity.nonunitLapseNormalization)
        Singularity.uncontrolledTransfer.FrequencyRatioVanishes
  | .divergentReadoutNotGeometricCurvature =>
      PaperFidelity.Separates
        (Curvature.InteriorGeometryRegular Regularity.centerRegularProfile /\
          Curvature.flatTrace.MatchesProfile Regularity.centerRegularProfile /\
          SingularityFields.identityClock.IsProperFor Curvature.flatTrace /\
          Curvature.ReadoutMatches Curvature.flatReadout Regularity.centerRegularProfile
            SingularityFields.identityClock /\
          SingularityFields.DensityMatches Curvature.unboundCurvatureReadout
            Curvature.flatTrace SingularityFields.identityClock /\
          Curvature.unboundCurvatureReadout.DensityScaling (1 / (4 * Real.pi)) /\
          Curvature.unboundCurvatureReadout.RadiationCurvatureIdentity /\
          Curvature.unboundCurvatureReadout.CurvatureDiverges)
        (Curvature.ReadoutMatches Curvature.unboundCurvatureReadout
          Regularity.centerRegularProfile SingularityFields.identityClock)
  | .radiationMatterNotGeometricIdentity =>
      PaperFidelity.Separates
        (Curvature.InteriorGeometryRegular Regularity.centerRegularProfile /\
          ∀ time radial, Regularity.centerRegularProfile.pressure time radial =
            Regularity.centerRegularProfile.density time radial / 3)
        (Curvature.RadiationIdentity Regularity.centerRegularProfile)
  | .conservedPhotonEnergyNotReceivingClockControl =>
      PaperFidelity.Separates
        (Singularity.nonunitLapseNormalization.LapseVanishes /\
          Singularity.collapsingReceivingClock.PhysicalEndpoints /\
          Singularity.collapsingReceivingClock.EmissionMatches Singularity.nonunitLapseNormalization /\
          Singularity.collapsingReceivingClock.CoordinateEnergyConserved)
        Singularity.collapsingReceivingClock.FrequencyRatioVanishes
  | .massExponentNotRedshiftExponent =>
      PaperFidelity.Separates
        (HasPrintedBlackHoleMassExponent
          RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit)
        (HasMassExponentDeterminedRedshift
          Construction.calibratedKinematicProfile
          RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit)
  | .nullTrajectoryNotAffinePhotonTransport =>
      PaperFidelity.Separates
        (PhotonPropagation.nonaffinePhoton.KinematicIn PhotonPropagation.flatSpacetime)
        (PhotonPropagation.nonaffinePhoton.PropagatesIn PhotonPropagation.flatSpacetime)
  | .geodesicTransportNotSelectedProfile =>
      PaperFidelity.Separates
        (PhotonPropagation.FamilyPropagates PhotonPropagation.flatSpacetime PhotonPropagation.flatPhoton 1)
        (PhotonPropagation.flatSpacetime.ExtendsProfile Similarity.Profile.homotheticNonSolution)
  | .boundaryEmissionNeedsFutureGeometry =>
      PaperFidelity.Separates
        (PhotonPropagation.flatSpacetime.ExtendsProfile Regularity.centerRegularProfile /\
          PhotonPropagation.FamilyPropagates PhotonPropagation.flatSpacetime PhotonPropagation.flatPhoton 1)
        (Filter.Eventually (fun radius => ((PhotonPropagation.flatPhoton radius).position 1).1 ≤ 0)
          Singularity.positiveApproach)
  | .finiteFitsNotZeroMassLimit =>
      PaperFidelity.Separates
        syntheticFiniteMassFit.TwoGridFitAt
        syntheticFiniteMassFit.fineCurve.VanishesAtThreshold
  | .finitePolarEstimatorNotExactHorizon =>
      PaperFidelity.Separates
        (finitePolarSliceExample.FiniteExteriorSliceAt ∧ finitePolarSliceExample.EstimatesFinalMassAt)
        (2 * finitePolarSliceExample.enclosedMass = finitePolarSliceExample.arealRadius)
  | .calibratedThresholdNotExact =>
      PaperFidelity.Separates
        (|calibratedThresholdExample -
            RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue| <
          (1 / 10000000000 : Real))
        (calibratedThresholdExample =
          RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedCriticalScalingNotPrintedRadiationFluidFormulas =>
      exact named_critical_scaling_does_not_supply_printed_radiation_fluid_formulas
  | localSelfSimilarityNotAsymptoticFlatness =>
      exact a_local_self_similar_critical_region_need_not_have_a_flat_radial_tail
  | nearCriticalApproachNotPersistentSimilarity =>
      exact Intermediate.finite_observed_metric_comparison_does_not_establish_full_persistence
  | finiteMetricComparisonNotDynamicalSolution =>
      exact Intermediate.finite_metric_agreement_does_not_solve_the_compared_profile
  | calibratedSimilarityIndexNotExact =>
      exact Construction.calibrated_geometry_does_not_make_the_index_exact
  | calibratedGeometryNotDynamicalSolution =>
      exact Construction.calibrated_geometry_does_not_solve_the_field_equations
  | numericalExponentAgreementNotUniversalityProof =>
      exact numerical_exponent_agreement_does_not_prove_universal_exponent
  | radiationEquationOfStateNotSonicRegularity =>
      exact radiation_equation_of_state_does_not_impose_acoustic_sonic_regularity
  | centerRegularityNotSonicRegularity =>
      exact regularity_at_the_center_does_not_imply_sonic_point_regularity
  | centerRegularityNotBoundaryRegularity =>
      exact Regularity.a_regular_center_does_not_impose_similarity_boundary_regularity
  | centerRegularityNotFieldEquations =>
      exact Regularity.a_regular_center_does_not_solve_the_radiation_field_equations
  | sonicRegularityNotSimilarityEigenvalue =>
      exact regular_acoustic_sonic_point_does_not_select_the_nonlinear_eigenvalue
  | outgoingCharacteristicNotIngoingBranch =>
      have result := AcousticCharacteristics.Countermodels.an_outgoing_characteristic_does_not_select_the_ingoing_branch
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | properSoundSpeedNotCoordinateCharacteristic =>
      have result := AcousticCharacteristics.Countermodels.proper_sound_speed_is_not_a_coordinate_characteristic
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | vacuumDegeneracyNotAcousticSpeed =>
      have result := AcousticCharacteristics.Countermodels.a_vacuum_determinant_does_not_identify_an_acoustic_speed
      exact ⟨⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩, result.2.2.2.2⟩
  | similarityEigenvalueNotMassScalingExponent =>
      exact calibrated_similarity_index_is_not_the_black_hole_mass_exponent
  | printedLocalGeometryNotAsymptoticFlatness =>
      exact calibrated_profile_geometry_does_not_have_a_flat_radial_tail
  | nonzeroAsymptoticMassRatioNotFiniteMassExterior =>
      exact metric_derived_nonzero_mass_tail_excludes_zero_ratio
  | positiveThresholdNotPrintedCriticalStrength =>
      exact a_positive_critical_strength_does_not_supply_the_published_threshold
  | massExponentNotPrintedFitCoefficient =>
      exact the_mass_exponent_does_not_supply_the_fitted_mass_coefficient
  | singleGridFitNotSecondGridFit =>
      exact one_discretization_scale_does_not_supply_a_second_mass_fit
  | finiteObservedMassRangeNotAllScaleLaw =>
      exact two_observed_mass_decades_do_not_supply_an_all_scale_mass_law
  | nonzeroGapNotPreciselyCritical =>
      exact ⟨Intermediate.a_controlled_departure_scale_need_not_equal_the_fitted_power_law.1,
        Intermediate.a_nonzero_parameter_gap_is_not_exact_criticality _ (by norm_num)⟩
  | nonzeroGapNotIntermediateScaleHierarchy =>
      exact Intermediate.an_approximate_departure_fit_does_not_supply_scale_separation
  | inhabitedIntermediateRegionNotPersistentSimilarity =>
      have witness := Intermediate.finite_field_agreement_does_not_establish_pointwise_critical_persistence
      exact ⟨⟨witness.1.2.1, witness.1.2.2.1⟩, witness.2⟩
  | controlledDepartureNotExactPowerLaw =>
      exact Intermediate.a_controlled_departure_scale_need_not_equal_the_fitted_power_law
  | finiteDepartureNotPermanentFailure =>
      have witness := Intermediate.finite_observed_departure_allows_return_to_the_profile
      exact ⟨⟨witness.1, witness.2.1⟩, fun absent => absent witness.2.2⟩
  | metricSamplesNotFullFluidAgreement =>
      exact Intermediate.metric_samples_do_not_determine_fluid_samples
  | exteriorMismatchNotInnerDeparture =>
      have witness := Intermediate.exterior_discrepancy_is_not_evidence_of_departure_at_the_inner_scale
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | vanishingLapseNotUnitNormalization =>
      exact Singularity.vanishing_lapse_does_not_determine_unit_normalization
  | criticalPointNullityDependsOnMeasure =>
      exact Singularity.a_single_critical_parameter_is_not_null_for_every_measure
  | positiveCurvatureNotSingularLimit =>
      have witness := Singularity.positive_curvature_and_the_radiation_identity_do_not_establish_a_singularity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | properClockNotCoordinateClock =>
      have witness := SingularityFields.coordinate_time_cannot_replace_proper_time_for_the_same_lapse
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | densityScalingNotFieldBinding =>
      exact SingularityFields.a_proper_time_density_limit_does_not_supply_the_same_field_binding
  | lapseScalingNotBoundaryBinding =>
      exact SingularityFields.lapse_asymptotics_alone_do_not_bind_the_boundary_field
  | divergentReadoutNotGeometricCurvature =>
      have witness := Curvature.a_divergent_radiation_readout_need_not_be_the_geometric_curvature
      have readout := Curvature.the_unbound_readout_has_the_same_density_scaling_and_radiation_formula
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1,
        readout.1, readout.2.1, readout.2.2.1, witness.2.2.2.2.1⟩, witness.2.2.2.2.2⟩
  | radiationMatterNotGeometricIdentity =>
      have witness := Curvature.radiation_matter_without_the_field_equations_does_not_give_the_geometric_identity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | vanishingLapseNotObservedRedshift =>
      have witness := Singularity.a_vanishing_lapse_does_not_alone_give_observed_redshift
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | conservedPhotonEnergyNotReceivingClockControl =>
      have witness := Singularity.conserved_coordinate_energy_still_requires_receiving_clock_control
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1⟩, witness.2.2.2.2⟩
  | massExponentNotRedshiftExponent =>
      exact the_black_hole_mass_exponent_does_not_determine_the_lapse_redshift
  | nullTrajectoryNotAffinePhotonTransport =>
      exact PhotonPropagation.nonaffine_null_kinematics_do_not_supply_photon_transport
  | geodesicTransportNotSelectedProfile =>
      exact PhotonPropagation.actual_geodesic_transport_does_not_identify_the_selected_profile
  | boundaryEmissionNeedsFutureGeometry =>
      have witness := PhotonPropagation.a_boundary_emission_family_is_not_confined_to_the_precritical_patch
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | finiteFitsNotZeroMassLimit =>
      exact two_exact_finite_grid_fits_do_not_establish_a_zero_threshold_mass
  | finitePolarEstimatorNotExactHorizon =>
      exact a_finite_mass_estimator_is_not_an_exact_apparent_horizon
  | calibratedThresholdNotExact =>
      exact a_calibrated_printed_threshold_need_not_be_exact

theorem fidelity_certificate
    {T : EvansColemanTypes}
    (context : SemanticContext T)
    (thresholdScaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdScaling)
    (localSelfSimilarConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSelfSimilarConstruction)
    (intermediateAsymptotics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intermediateAsymptotics)
    (qualifiedSingularity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedSingularity)
    (crossModelExponent : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .crossModelExponent)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | thresholdScaling => exact thresholdScaling
  | localSelfSimilarConstruction => exact localSelfSimilarConstruction
  | intermediateAsymptotics => exact intermediateAsymptotics
  | qualifiedSingularity => exact qualifiedSingularity
  | crossModelExponent => exact crossModelExponent
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.EvansColeman1994
