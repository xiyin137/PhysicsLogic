import PhysicsLogic.Papers.KolmogorovLocalStructure1941.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kolmogorov's 1941 Local Turbulence

The original argument concerns local conditional increment laws. Its local
isotropy and similarity assumptions remain hypotheses; dimensional scaling,
printed formulas, inertial-range conditions, later turbulence laws,
experimental confirmation, and theory/world grounding are not interchangeable.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KolmogorovLocalStructure1941

open PhysicsLogic.Logic

namespace Fidelity

def localDefinitionsDependencySteps : List StepId :=
  [.deriveDefinitionsResult, .stateRandomSetup, .qualifyConditionalVersions, .defineLocalHomogeneity,
    .defineLocalIsotropy, .distinguishWholeFlowIsotropy]

def localApplicabilityDependencySteps : List StepId :=
  [.deriveApplicabilityResult] ++ localDefinitionsDependencySteps ++
    [.stateHighReInteriorSetup, .advanceLocalIsotropyHypothesis,
      .stateSelectedLawCorrespondence, .retainCascadeHeuristic]

def isotropicMomentSetupDependencySteps : List StepId :=
  [.extractIsotropicMomentSetup] ++ localApplicabilityDependencySteps

def isotropicMomentDependencySteps : List StepId :=
  [.deriveIsotropicMomentResult] ++ isotropicMomentSetupDependencySteps ++
    [.supplyIsotropicMomentCalculation]

def incompressibleMomentDependencySteps : List StepId :=
  [.deriveMomentResult] ++ isotropicMomentDependencySteps ++
    [.stateIncompressibleMomentSetup,
      .supplyIncompressibilityMomentCalculation]

def firstSimilarityDependencySteps : List StepId :=
  [.deriveFirstSimilarityResult] ++ incompressibleMomentDependencySteps ++
    [.selectSimilarityEnsembles, .advanceFirstSimilarityHypothesis, .supplyDimensionalNormalization]

def inertialSimilarityDependencySteps : List StepId :=
  [.deriveInertialRangeResult] ++ firstSimilarityDependencySteps ++
    [.stateInertialRangeSetup, .selectPhysicalInertialLimitPath, .advanceSecondSimilarityHypothesis,
      .supplyInertialScalingCalculation]

def longitudinalTransverseRatioDependencySteps : List StepId :=
  [.deriveLongitudinalTransverseResult] ++
    inertialSimilarityDependencySteps ++
    [.stateViscousRangeSetup, .supplyLongitudinalTransverseCalculation]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDefinitionsResult, .stateRandomSetup, .qualifyConditionalVersions,
    .defineLocalHomogeneity, .defineLocalIsotropy,
    .distinguishWholeFlowIsotropy, .deriveApplicabilityResult,
    .stateHighReInteriorSetup, .advanceLocalIsotropyHypothesis,
    .stateSelectedLawCorrespondence, .retainCascadeHeuristic, .deriveMomentResult,
    .deriveIsotropicMomentResult, .extractIsotropicMomentSetup,
    .supplyIsotropicMomentCalculation, .stateIncompressibleMomentSetup,
    .supplyIncompressibilityMomentCalculation,
    .deriveFirstSimilarityResult, .selectSimilarityEnsembles, .advanceFirstSimilarityHypothesis,
    .supplyDimensionalNormalization, .deriveInertialRangeResult,
    .stateInertialRangeSetup, .selectPhysicalInertialLimitPath, .advanceSecondSimilarityHypothesis,
    .supplyInertialScalingCalculation,
    .deriveLongitudinalTransverseResult, .stateViscousRangeSetup,
    .supplyLongitudinalTransverseCalculation,
    .retainExperimentalTestability, .retainNonGlobalScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .randomSetup, expectedSteps := [.stateRandomSetup] },
   { claim := .conditionalVersions,
     expectedSteps := [.qualifyConditionalVersions, .stateRandomSetup] },
   { claim := .homogeneityDefinition,
     expectedSteps := [.defineLocalHomogeneity] },
   { claim := .isotropyDefinition,
     expectedSteps := [.defineLocalIsotropy] },
   { claim := .localDistinction,
     expectedSteps := [.distinguishWholeFlowIsotropy] },
   { claim := .definitionsResult,
     expectedSteps := localDefinitionsDependencySteps },
   { claim := .highReSetup,
     expectedSteps := [.stateHighReInteriorSetup] },
   { claim := .localHypothesis,
     expectedSteps := [.advanceLocalIsotropyHypothesis] },
   { claim := .lawCorrespondence,
     expectedSteps := [.stateSelectedLawCorrespondence] },
   { claim := .cascadeHeuristic,
     expectedSteps := [.retainCascadeHeuristic] },
   { claim := .applicabilityResult,
     expectedSteps := localApplicabilityDependencySteps },
   { claim := .isotropicSetup,
     expectedSteps := isotropicMomentSetupDependencySteps },
   { claim := .isotropicCalculation,
     expectedSteps := [.supplyIsotropicMomentCalculation] },
   { claim := .isotropicResult,
     expectedSteps := isotropicMomentDependencySteps },
   { claim := .momentSetup,
     expectedSteps := [.stateIncompressibleMomentSetup] },
   { claim := .incompressibilityCalculation,
     expectedSteps := [.supplyIncompressibilityMomentCalculation] },
   { claim := .momentResult,
     expectedSteps := incompressibleMomentDependencySteps },
   { claim := .similarityEnsembles,
     expectedSteps := [.selectSimilarityEnsembles] },
   { claim := .firstHypothesis,
     expectedSteps := [.advanceFirstSimilarityHypothesis] },
   { claim := .normalizationCalculation,
     expectedSteps := [.supplyDimensionalNormalization] },
   { claim := .firstResult,
     expectedSteps := firstSimilarityDependencySteps },
   { claim := .inertialSetup,
     expectedSteps := [.stateInertialRangeSetup] },
   { claim := .inertialLimitPath,
     expectedSteps := [.selectPhysicalInertialLimitPath] },
   { claim := .secondHypothesis,
     expectedSteps := [.advanceSecondSimilarityHypothesis] },
   { claim := .inertialCalculation,
     expectedSteps := [.supplyInertialScalingCalculation] },
   { claim := .inertialResult,
     expectedSteps := inertialSimilarityDependencySteps },
   { claim := .viscousSetup,
     expectedSteps := [.stateViscousRangeSetup] },
   { claim := .ratioCalculation,
     expectedSteps := [.supplyLongitudinalTransverseCalculation] },
   { claim := .ratioResult,
     expectedSteps := longitudinalTransverseRatioDependencySteps },
   { claim := .testability,
     expectedSteps := [.retainExperimentalTestability] },
   { claim := .nonGlobalScope,
     expectedSteps := [.retainNonGlobalScope] },
   { claim := .completeResult,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def physicallyQualifiedStatuses : List JustificationStatus :=
  [.logicalRule, .physicalPrinciple, .definition,
    .interpretiveInference, .authorExpectation, .controlledApproximation]

def physicallyQualifiedDerivationStatuses : List JustificationStatus :=
  physicallyQualifiedStatuses ++ [.paperDerivation]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .randomSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .conditionalVersions,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple] },
   { claim := .homogeneityDefinition,
     expectedStatuses := [.definition] },
   { claim := .isotropyDefinition,
     expectedStatuses := [.definition] },
   { claim := .localDistinction,
     expectedStatuses := [.interpretiveInference] },
   { claim := .definitionsResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .definition, .interpretiveInference] },
   { claim := .highReSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .localHypothesis,
     expectedStatuses := [.authorExpectation] },
   { claim := .lawCorrespondence,
     expectedStatuses := [.controlledApproximation] },
   { claim := .cascadeHeuristic,
     expectedStatuses := [.authorExpectation] },
   { claim := .applicabilityResult,
     expectedStatuses := physicallyQualifiedStatuses },
   { claim := .isotropicSetup,
     expectedStatuses := physicallyQualifiedStatuses },
   { claim := .isotropicCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .isotropicResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses },
   { claim := .momentSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .incompressibilityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .momentResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses },
   { claim := .similarityEnsembles,
     expectedStatuses := [.interpretiveInference] },
   { claim := .firstHypothesis,
     expectedStatuses := [.authorExpectation] },
   { claim := .normalizationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .firstResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses },
   { claim := .inertialSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .inertialLimitPath,
     expectedStatuses := [.interpretiveInference] },
   { claim := .secondHypothesis,
     expectedStatuses := [.authorExpectation] },
   { claim := .inertialCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .inertialResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses },
   { claim := .viscousSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ratioCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ratioResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses },
   { claim := .testability,
     expectedStatuses := [.interpretiveInference] },
   { claim := .nonGlobalScope,
     expectedStatuses := [.interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := physicallyQualifiedDerivationStatuses }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .localDefinitions, expectedRoutes := [] },
   { route := .localIsotropyApplicability,
     expectedRoutes := [.localDefinitions] },
   { route := .localMomentStructure,
     expectedRoutes := [.localIsotropyApplicability] },
   { route := .firstSimilarityScaling,
     expectedRoutes := [.localMomentStructure] },
   { route := .inertialRangeScaling,
     expectedRoutes := [.firstSimilarityScaling] },
   { route := .longitudinalTransverseRelations,
     expectedRoutes := [.localMomentStructure, .inertialRangeScaling] },
   { route := .completeAssessment,
     expectedRoutes := [.localDefinitions, .localIsotropyApplicability,
       .localMomentStructure, .firstSimilarityScaling,
       .inertialRangeScaling, .longitudinalTransverseRelations] }]

inductive BoundaryId where
  | namedNormalizationNotPrintedEquations
  | namedInertialRelationsNotPrintedEquations
  | localHomogeneityNotRotationalIsotropy
  | localHomogeneityNotMirrorIsotropy
  | localIsotropyNotWholeFlowIsotropy
  | conditionedPointNotUnconditionalMovingPoint
  | unconditionedHomogeneityNotConditionalHomogeneity
  | nonzeroVarianceNotExactEndpointIndependence
  | probabilityAccuracyNotSquaredMomentAccuracy
  | assignedDerivativeNotActualDerivative
  | inverseGradientFragmentNotUnitNormalization
  | literalProductReadingNotUnitNormalization
  | printedOuterRatioNotTime
  | smallInteriorPatchNotBuffered
  | crossingTimeWindowNotPrintedRatioWindow
  | unboundedSeparationNotFixedOuterInertialLimit
  | largeReynoldsAndIncompressibilityNotIsotropicCovariance
  | valueAsymptoticNotFourThirdsRatio
  | highReynoldsNumberNotInteriorApplicability
  | rippleHeuristicNotRigorousCascade
  | firstSimilarityNotSecondSimilarity
  | aboveViscousScaleNotInertialRange
  | selectedLawUniversalityNotWholeFlowIdentity
  | twoThirdsLawNotFiveThirdsSpectrum
  | twoThirdsLawNotFourFifthsThirdMoment
  | dimensionalExponentNotUniversalConstant
  | experimentalTestabilityNotConfirmation
  | experimentalTestabilityNotRigorousProof
  | technicalRoutesNotWorldGrounding
  | worldGroundingNotDimensionalCalculation
  | covarianceNotJointLaw
  | marginalsNotJointLaw
  | largeOffsetsNotPairwiseSeparation
  | coordinateChangeNotVelocityRescaling
  | spatialDilationNotPreservedDissipation
  | boundedLocalClassNotGlobalUniversalLaw
  | supportedNullVelocityNotPointwiseUniqueness
  | lawClassHomogeneityNotPointwiseHomogeneity
  | weakContinuityNotOffSupportUniqueness
  | finiteCellNotAtomicPointLaw
  | supportedWeakPointNotPositiveSingletonCell
  | admissibleCenterNotWholeCellAdmissibility
  | individualProbesNotSimultaneousUncountableAgreement
deriving DecidableEq, Repr

open LocalTurbulenceFramework.Countermodels
open MeasureTheory
open VelocityIncrements VelocityIncrements.Countermodels VelocityIncrements.SourceScaleAudit
open VelocityIncrements.ScaleRegimes VelocityIncrements.ScaleRegimes.Countermodels
open VelocityIncrements.SimilarityLaws VelocityIncrements.SimilarityLaws.Countermodels
open VelocityIncrements.ConditionalVersions VelocityIncrements.Countermodels.ConditionalAccess

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedNormalizationNotPrintedEquations =>
      PaperFidelity.Separates
        (NormalizationReadout.HasNamedNormalizationRelations
          namedNormalizationWithoutPrintedEquations)
        (NormalizationReadout.RetainsPrintedNormalizationEquations
          namedNormalizationWithoutPrintedEquations)
  | .namedInertialRelationsNotPrintedEquations =>
      PaperFidelity.Separates
        (InertialRatioReadout.HasNamedInertialAndRatioRelations
          namedInertialAndRatiosWithoutPrintedEquations)
        (InertialRatioReadout.RetainsPrintedInertialAndRatioEquations
          namedInertialAndRatiosWithoutPrintedEquations)
  | .localHomogeneityNotRotationalIsotropy =>
      PaperFidelity.Separates
        (LocallyHomogeneous (retainedDescription axialIncrement) Set.univ)
        (RotationallyCovariant (retainedDescription axialIncrement) Set.univ)
  | .localHomogeneityNotMirrorIsotropy =>
      PaperFidelity.Separates
        (LocallyHomogeneous (retainedDescription axialIncrement) Set.univ)
        (ReflectionCovariant (retainedDescription axialIncrement) Set.univ)
  | .localIsotropyNotWholeFlowIsotropy =>
      PaperFidelity.Separates
        (constantDrift.RegularOn Set.univ ∧
          constantDrift.IncompressibleOn Set.univ ∧
            (∀ count (base : Event) (relative : Fin count → Event),
              ConditionalFinitePointLawAt constantDrift
                (constantDriftConditional count base relative) base relative) ∧
            LocallyIsotropic (actualDescription constantDriftConditional) Set.univ)
        (WholeVelocityRotationallyCovariant constantDrift)
  | .conditionedPointNotUnconditionalMovingPoint =>
      PaperFidelity.Separates ConditionedPointControl
        (∀ᵐ sample ∂signLaw, CoincidesWithFrozenSourcePointAt sample)
  | .unconditionedHomogeneityNotConditionalHomogeneity =>
      PaperFidelity.Separates
        (shearVelocity.RegularOn Set.univ ∧
          shearVelocity.IncompressibleOn Set.univ ∧
            (∀ count (base : Event) (relative : Fin count → Event),
              ConditionalFinitePointLawAt shearVelocity
                (shearConditional count base relative) base relative) ∧
            UnconditionallyBaseIndependent shearVelocity)
        (LocallyHomogeneous (actualDescription shearConditional) Set.univ)
  | .nonzeroVarianceNotExactEndpointIndependence =>
      PaperFidelity.Separates
        (shearVelocity.RegularOn Set.univ ∧
          (∫ sample : Real, shearScalarIncrement sample ∂signLaw) = 0 ∧
            (∫ sample : Real, shearScalarIncrement sample ^ 2 ∂signLaw) = 1)
        ExactShearEndpointIndependence
  | .probabilityAccuracyNotSquaredMomentAccuracy =>
      PaperFidelity.Separates SelectedTailProbabilityAccuracy SelectedTailSquaredMomentAccuracy
  | .assignedDerivativeNotActualDerivative =>
      PaperFidelity.Separates SurrogateRadialDerivativeControl ActualRadialDerivativeEquation
  | .inverseGradientFragmentNotUnitNormalization =>
      PaperFidelity.Separates
        (GradientDissipation inverseGradientControl ∧
          InverseGradientScaleFragment inverseGradientControl ∧
            transformedViscosity inverseGradientControl = 1)
        (UnitNormalization inverseGradientControl)
  | .literalProductReadingNotUnitNormalization =>
      PaperFidelity.Separates
        (GradientDissipation literalProductControl ∧ LiteralProductScaleReading literalProductControl)
        (UnitNormalization literalProductControl)
  | .printedOuterRatioNotTime =>
      PaperFidelity.Separates
        (TransformsAsTimeInTheSelectedUnitChange crossingTime ∧
          crossingTime 4 2 = 2 ∧ 2 * crossingTime 4 2 = 4)
        (TransformsAsTimeInTheSelectedUnitChange printedOuterRatio)
  | .smallInteriorPatchNotBuffered =>
      PaperFidelity.Separates
        (nearBoundaryPatch.Nonempty ∧ SpatiallySmall (1 / 8) 4 nearBoundaryPatch ∧
          TemporallySmall (1 / 8) 1 nearBoundaryPatch ∧
          nearBoundaryPatch ⊆ interior finiteSpatialFlow)
        (spacetimeTube (1 / 4) (1 / 4) nearBoundaryPatch ⊆ finiteSpatialFlow)
  | .crossingTimeWindowNotPrintedRatioWindow =>
      PaperFidelity.Separates
        (SpatiallySmall (1 / 4) 4 clockProbe ∧
          TemporallySmall (1 / 4) (comparisonTime .explicitCrossingTimeCorrection clockScales) clockProbe)
        (TemporallySmall (1 / 4) (comparisonTime .literalPrintedRatio clockScales) clockProbe)
  | .unboundedSeparationNotFixedOuterInertialLimit =>
      PaperFidelity.Separates
        (Filter.Tendsto growingSlope Filter.atTop Filter.atTop)
        (Filter.Tendsto (fun index => growingSlope index / 4) Filter.atTop (nhds (0 : Real)))
  | .largeReynoldsAndIncompressibilityNotIsotropicCovariance =>
      PaperFidelity.Separates
        (polynomialPath.PhysicalWindow ∧
          ∀ index, (polynomialPath.incrementsAt index).IncompressibleOn Set.univ)
        (∀ index, (polynomialPath.incrementsAt index).IsotropicTensorOn (polynomialPath.localOffsetsAt index))
  | .valueAsymptoticNotFourThirdsRatio =>
      PaperFidelity.Separates
        (polynomialPath.PhysicalWindow ∧ polynomialPath.PositiveTwoThirdsLimit 1 ∧
          polynomialPath.RadialCalculationAlong)
        (Filter.Tendsto (fun index => polynomialPath.transverseAt index / polynomialPath.longitudinalAt index)
          Filter.atTop (nhds (4 / 3 : Real)))
  | .highReynoldsNumberNotInteriorApplicability =>
      PaperFidelity.Separates
        (ApplicabilityReadout.HasHighReynoldsNumber highReAtBoundary)
        (ApplicabilityReadout.HasLocalApplicability highReAtBoundary)
  | .rippleHeuristicNotRigorousCascade =>
      PaperFidelity.Separates
        (RippleCascadeReadout.HasNestedRippleHeuristic
          heuristicRippleCascade)
        (RippleCascadeReadout.HasRigorousCascadeMechanism
          heuristicRippleCascade)
  | .firstSimilarityNotSecondSimilarity =>
      PaperFidelity.Separates
        (SimilarityReadout.HasFirstSimilarity firstSimilarityOnly)
        (SimilarityReadout.HasSecondSimilarity firstSimilarityOnly)
  | .aboveViscousScaleNotInertialRange =>
      PaperFidelity.Separates
        (ScaleWindowReadout.IsAboveViscousScale tooLargeForLocalRange)
        (ScaleWindowReadout.IsInertialRange tooLargeForLocalRange)
  | .selectedLawUniversalityNotWholeFlowIdentity =>
      PaperFidelity.Separates
        (FlowUniversalityReadout.HasSelectedNormalizedLawAgreement
          selectedLawUniversality)
        (FlowUniversalityReadout.HasCompleteFlowIdentity
          selectedLawUniversality)
  | .twoThirdsLawNotFiveThirdsSpectrum =>
      PaperFidelity.Separates
        (ScalingConsequenceReadout.HasTwoThirdsSecondMomentLaw
          sourceScopedScaling)
        (ScalingConsequenceReadout.HasFiveThirdsEnergySpectrumLaw
          sourceScopedScaling)
  | .twoThirdsLawNotFourFifthsThirdMoment =>
      PaperFidelity.Separates
        (ScalingConsequenceReadout.HasTwoThirdsSecondMomentLaw
          sourceScopedScaling)
        (ScalingConsequenceReadout.HasFourFifthsThirdMomentLaw
          sourceScopedScaling)
  | .dimensionalExponentNotUniversalConstant =>
      PaperFidelity.Separates
        (DimensionalConstantReadout.HasTwoThirdsDimensionalScaling
          dimensionalArgumentOutput)
        (DimensionalConstantReadout.DeterminesUniversalConstant
          dimensionalArgumentOutput)
  | .experimentalTestabilityNotConfirmation =>
      PaperFidelity.Separates
        (ExperimentalAssessmentReadout.IsExperimentallyTestable
          testableOnly)
        (ExperimentalAssessmentReadout.IsEmpiricallyConfirmed
          testableOnly)
  | .experimentalTestabilityNotRigorousProof =>
      PaperFidelity.Separates
        (ExperimentalAssessmentReadout.IsExperimentallyTestable
          testableOnly)
        (ExperimentalAssessmentReadout.IsRigorouslyEstablished
          testableOnly)
  | .technicalRoutesNotWorldGrounding =>
      PaperFidelity.Separates
        (GroundingReadout.HasCompletedTechnicalRoutes
          completedTechnicalRoutes)
        (GroundingReadout.HasTheoryWorldGrounding completedTechnicalRoutes)
  | .worldGroundingNotDimensionalCalculation =>
      PaperFidelity.Separates
        (GroundingReadout.HasTheoryWorldGrounding groundedSelectedFlow)
        (GroundingReadout.HasDimensionalCalculation groundedSelectedFlow)
  | .covarianceNotJointLaw =>
      PaperFidelity.Separates
        (ordinaryEnsemble.Physical ∧ rareEnsemble.Physical ∧
          ordinaryEnsemble.viscosity = rareEnsemble.viscosity ∧
          ordinaryEnsemble.dissipation = rareEnsemble.dissipation ∧
          (∀ point component, shearVelocity.firstMoment point component = rareShear.firstMoment point component) ∧
          ∀ first second firstComponent secondComponent,
            shearVelocity.secondMoment first second firstComponent secondComponent =
              rareShear.secondMoment first second firstComponent secondComponent)
        (JointLawAgreement ordinaryEnsemble rareEnsemble Units.identity Units.identity)
  | .marginalsNotJointLaw =>
      PaperFidelity.Separates
        (IsProbabilityMeasure shearVelocity.law ∧ IsProbabilityMeasure polynomialShear.law ∧
          shearVelocity.JointlyMeasurable ∧ polynomialShear.JointlyMeasurable ∧
          shearVelocity.IncompressibleOn Set.univ ∧ polynomialShear.IncompressibleOn Set.univ ∧
          ∀ index : Fin 2, shearVelocity.finitePointLaw (fun _ : Fin 1 => pairedProbe index) =
            polynomialShear.finitePointLaw (fun _ : Fin 1 => pairedProbe index))
        (shearVelocity.finitePointLaw pairedProbe = polynomialShear.finitePointLaw pairedProbe)
  | .largeOffsetsNotPairwiseSeparation =>
      PaperFidelity.Separates
        (ordinaryEnsemble.Physical ∧ ordinaryEnsemble.AdmissibleConfiguration Units.identity closeOffsetPair ∧
          ∀ index, 10 * ordinaryEnsemble.viscousLength <
            ‖(Units.identity.physicalEvent (closeOffsetPair index)).1‖)
        (ordinaryEnsemble.InertialConfiguration Units.identity 10 closeOffsetPair)
  | .coordinateChangeNotVelocityRescaling =>
      PaperFidelity.Separates
        (ordinaryEnsemble.Physical ∧ lengthOnlyUnits.Positive ∧
          IsProbabilityMeasure ((rescaleField shearVelocity lengthOnlyUnits).finitePointLaw unitProbe))
        ((rescaleField shearVelocity lengthOnlyUnits).finitePointLaw unitProbe =
          shearVelocity.finitePointLaw (lengthOnlyUnits.physicalEvent ∘ unitProbe))
  | .spatialDilationNotPreservedDissipation =>
      PaperFidelity.Separates
        (ordinaryEnsemble.Physical ∧ wrongInertialClock.Positive ∧
          wrongInertialClock.length = (Units.inertial 2).length)
        (wrongInertialClock.dissipation ordinaryEnsemble.dissipation = ordinaryEnsemble.dissipation)
  | .boundedLocalClassNotGlobalUniversalLaw =>
      PaperFidelity.Separates
        (boundedEnsemble.Physical ∧ HasBoundedUniversalLaw insidePoint)
        (HasBoundedUniversalLaw outsidePoint)
  | .supportedNullVelocityNotPointwiseUniqueness =>
      PaperFidelity.Separates
        (uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
          (∀ count base (relative : Fin count → Event),
            ConditionalFinitePointLawAt uniformDrift
              (constantDriftConditional count base relative) base relative ∧
            ConditionalFinitePointLawAt uniformDrift
              (nullModifiedDriftConditional count base relative) base relative) ∧
          (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
          baseVelocityDistribution uniformDrift (0, 0) {0} = 0)
        (constantDriftConditional 1 (0, 0) shearProbe 0 =
          nullModifiedDriftConditional 1 (0, 0) shearProbe 0)
  | .lawClassHomogeneityNotPointwiseHomogeneity =>
      PaperFidelity.Separates
        (uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
          LawClassLocallyHomogeneous uniformDrift nullModifiedDriftConditional Set.univ)
        (LocallyHomogeneous (actualDescription nullModifiedDriftConditional) Set.univ)
  | .weakContinuityNotOffSupportUniqueness =>
      PaperFidelity.Separates
        (constantDrift.RegularOn Set.univ ∧ constantDrift.IncompressibleOn Set.univ ∧
          ConditionalFinitePointLawAt constantDrift
            (constantDriftConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
          ConditionalFinitePointLawAt constantDrift
            (smoothOffSupportConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
          WeaklyContinuousAt (constantDriftConditional 1 (0, 0) shearProbe) 0 ∧
          WeaklyContinuousAt (smoothOffSupportConditional 1 (0, 0) shearProbe) 0 ∧
          (0 : Space) ∉ (baseVelocityDistribution constantDrift (0, 0)).support)
        (constantDriftConditional 1 (0, 0) shearProbe 0 =
          smoothOffSupportConditional 1 (0, 0) shearProbe 0)
  | .finiteCellNotAtomicPointLaw =>
      PaperFidelity.Separates
        (shearVelocity.RegularOn Set.univ ∧ shearVelocity.IncompressibleOn Set.univ ∧
          ConditionalFinitePointLawAt shearVelocity
            (shearConditional 1 (axis 0, 0) shearProbe) (axis 0, 0) shearProbe ∧
          0 < baseVelocityDistribution shearVelocity (axis 0, 0) {axis 1} ∧
          FiniteMassConditioningCell (baseVelocityDistribution shearVelocity (axis 0, 0)) Set.univ ∧
          actualCellDistribution shearVelocity (axis 0, 0) shearProbe Set.univ =
            some (shearVelocity.unconditionalMovingLaw (axis 0, 0) shearProbe) ∧
          IsProbabilityMeasure (shearVelocity.unconditionalMovingLaw (axis 0, 0) shearProbe))
        (shearVelocity.unconditionalMovingLaw (axis 0, 0) shearProbe =
          shearConditional 1 (axis 0, 0) shearProbe (axis 1))
  | .supportedWeakPointNotPositiveSingletonCell =>
      PaperFidelity.Separates
        (uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
          ConditionalFinitePointLawAt uniformDrift
            (constantDriftConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
          (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
          WeaklyContinuousAt (constantDriftConditional 1 (0, 0) shearProbe) 0 ∧
          IsProbabilityMeasure (constantDriftConditional 1 (0, 0) shearProbe 0) ∧
          actualCellDistribution uniformDrift (0, 0) shearProbe {0} = none)
        (FiniteMassConditioningCell (baseVelocityDistribution uniformDrift (0, 0)) {0})
  | .admissibleCenterNotWholeCellAdmissibility =>
      PaperFidelity.Separates
        (localCellData.ActualSetup ∧
          (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
          FiniteMassConditioningCell (baseVelocityDistribution uniformDrift (0, 0)) Set.univ ∧
          ∃ radius : Real, 0 < radius ∧
            localCellData.PhysicallyAdmissibleConditioningCell (Metric.ball 0 radius))
        (localCellData.PhysicallyAdmissibleConditioningCell Set.univ)
  | .individualProbesNotSimultaneousUncountableAgreement =>
      PaperFidelity.Separates
        (uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
          ∀ radius : Real,
            ConditionalFinitePointLawAt uniformDrift (radiusSelectedConditional radius)
              (0, 0) (radiusProbe radius) ∧
            ∀ᵐ sample ∂uniformAmplitude,
              radiusSelectedConditional radius (sample • axis 0) =
                constantDriftConditional 1 (0, 0) (radiusProbe radius) (sample • axis 0))
        (∀ᵐ sample ∂uniformAmplitude, ∀ radius : Real,
          radiusSelectedConditional radius (sample • axis 0) =
            constantDriftConditional 1 (0, 0) (radiusProbe radius) (sample • axis 0))

private theorem source_anchors_are_complete :
    PaperFidelity.sourceAnchorsComplete routedArgument.argument = true := by
  decide +kernel

-- Citation strings are irrelevant to ID/status evaluation. Their actual
-- completeness is still checked independently by the kernel above.
attribute [local cbv_opaque] russianText englishText

set_option maxRecDepth 240000 in
set_option maxHeartbeats 34000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  unfold PaperFidelity.staticChecks
  rw [source_anchors_are_complete]
  simp only [Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first | decide_cbv | rfl

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedNormalizationNotPrintedEquations =>
      obtain ⟨named, _wrongLength, notPrinted⟩ :=
        named_normalization_relations_do_not_supply_printed_equations
      exact ⟨named, notPrinted⟩
  | namedInertialRelationsNotPrintedEquations =>
      exact named_inertial_and_ratio_relations_do_not_supply_printed_equations
  | localHomogeneityNotRotationalIsotropy =>
      obtain ⟨homogeneous, notRotation, _notMirror⟩ :=
        local_homogeneity_does_not_supply_local_isotropy
      exact ⟨homogeneous, notRotation⟩
  | localHomogeneityNotMirrorIsotropy =>
      obtain ⟨homogeneous, _notRotation, notMirror⟩ :=
        local_homogeneity_does_not_supply_local_isotropy
      exact ⟨homogeneous, notMirror⟩
  | localIsotropyNotWholeFlowIsotropy =>
      obtain ⟨regular, incompressible, actualKernels, localIsotropy, notWholeFlow⟩ :=
        local_isotropy_does_not_imply_whole_flow_taylor_isotropy
      exact ⟨⟨regular, incompressible, actualKernels, localIsotropy⟩, notWholeFlow⟩
  | conditionedPointNotUnconditionalMovingPoint =>
      exact a_conditioned_source_point_cannot_replace_sample_dependent_moving_points
  | unconditionedHomogeneityNotConditionalHomogeneity =>
      obtain ⟨regular, incompressible, actualKernels, unconditioned, notConditional⟩ :=
        unconditioned_homogeneity_does_not_supply_the_source_conditional_homogeneity
      exact ⟨⟨regular, incompressible, actualKernels, unconditioned⟩, notConditional⟩
  | nonzeroVarianceNotExactEndpointIndependence =>
      obtain ⟨centered, nonzeroVariance, notIndependent⟩ :=
        nonzero_shear_variance_rejects_exact_two_endpoint_independence
      exact ⟨⟨shear_is_regular_and_incompressible.1, centered, nonzeroVariance⟩, notIndependent⟩
  | probabilityAccuracyNotSquaredMomentAccuracy =>
      exact uniform_probability_accuracy_does_not_control_squared_velocity_moments
  | assignedDerivativeNotActualDerivative =>
      exact an_assigned_derivative_can_satisfy_the_relation_while_the_actual_derivative_does_not
  | inverseGradientFragmentNotUnitNormalization =>
      obtain ⟨dissipation, printed, unitViscosity, _nonunitDissipation, notUnit⟩ :=
        inverse_gradient_fragment_with_equation_fourteen_does_not_give_unit_dissipation
      exact ⟨⟨dissipation, printed, unitViscosity⟩, notUnit⟩
  | literalProductReadingNotUnitNormalization =>
      obtain ⟨dissipation, product, _viscosity, _dissipation, notUnit⟩ :=
        the_literal_product_reading_does_not_give_unit_normalization
      exact ⟨⟨dissipation, product⟩, notUnit⟩
  | printedOuterRatioNotTime =>
      obtain ⟨timeUnits, duration, crossing, notTime⟩ := the_printed_outer_ratio_is_not_the_crossing_time
      exact ⟨⟨timeUnits, duration, crossing⟩, notTime⟩
  | smallInteriorPatchNotBuffered =>
      obtain ⟨inhabited, spatial, temporal, inside, notBuffered⟩ :=
        a_small_interior_patch_can_fail_the_positive_boundary_buffer
      exact ⟨⟨inhabited, spatial, temporal, inside⟩, notBuffered⟩
  | crossingTimeWindowNotPrintedRatioWindow =>
      obtain ⟨spatial, crossing, notPrinted⟩ := changing_the_printed_outer_time_changes_the_admissible_window
      exact ⟨⟨spatial, crossing⟩, notPrinted⟩
  | unboundedSeparationNotFixedOuterInertialLimit =>
      exact fixed_outer_length_rejects_the_unbounded_physical_separation_reading
  | largeReynoldsAndIncompressibilityNotIsotropicCovariance =>
      obtain ⟨window, incompressible, notIsotropic⟩ :=
        arbitrarily_large_reynolds_and_actual_incompressibility_do_not_supply_isotropy
      exact ⟨⟨window, incompressible⟩, notIsotropic⟩
  | valueAsymptoticNotFourThirdsRatio =>
      obtain ⟨window, leading, radial, notRatio⟩ :=
        the_value_limit_and_selected_radial_identity_do_not_supply_the_four_thirds_ratio
      exact ⟨⟨window, leading, radial⟩, notRatio⟩
  | highReynoldsNumberNotInteriorApplicability =>
      obtain ⟨highRe, _atBoundary, notApplicable⟩ :=
        high_reynolds_number_alone_does_not_supply_local_applicability
      exact ⟨highRe, notApplicable⟩
  | rippleHeuristicNotRigorousCascade =>
      obtain ⟨heuristic, _nonzeroResidual, notRigorous⟩ :=
        nested_ripple_heuristic_does_not_prove_a_cascade_mechanism
      exact ⟨heuristic, notRigorous⟩
  | firstSimilarityNotSecondSimilarity =>
      obtain ⟨first, _unequalLaws, notSecond⟩ :=
        first_similarity_does_not_supply_second_similarity
      exact ⟨first, notSecond⟩
  | aboveViscousScaleNotInertialRange =>
      obtain ⟨above, _atOuterScale, notInertial⟩ :=
        separation_above_viscous_scale_alone_does_not_define_inertial_range
      exact ⟨above, notInertial⟩
  | selectedLawUniversalityNotWholeFlowIdentity =>
      obtain ⟨agreement, _unequalMeans, notIdentical⟩ :=
        universal_selected_increment_law_does_not_identify_complete_flows
      exact ⟨agreement, notIdentical⟩
  | twoThirdsLawNotFiveThirdsSpectrum =>
      obtain ⟨twoThirds, notSpectrum, _notThirdMoment⟩ :=
        two_thirds_second_moment_law_does_not_supply_later_spectrum_or_third_moment_laws
      exact ⟨twoThirds, notSpectrum⟩
  | twoThirdsLawNotFourFifthsThirdMoment =>
      obtain ⟨twoThirds, _notSpectrum, notThirdMoment⟩ :=
        two_thirds_second_moment_law_does_not_supply_later_spectrum_or_third_moment_laws
      exact ⟨twoThirds, notThirdMoment⟩
  | dimensionalExponentNotUniversalConstant =>
      obtain ⟨scaling, _distinctConstants, notDetermined⟩ :=
        dimensional_scaling_does_not_determine_the_universal_constant
      exact ⟨scaling, notDetermined⟩
  | experimentalTestabilityNotConfirmation =>
      obtain ⟨testable, notConfirmed, _notProved⟩ :=
        experimental_testability_does_not_supply_confirmation_or_proof
      exact ⟨testable, notConfirmed⟩
  | experimentalTestabilityNotRigorousProof =>
      obtain ⟨testable, _notConfirmed, notProved⟩ :=
        experimental_testability_does_not_supply_confirmation_or_proof
      exact ⟨testable, notProved⟩
  | technicalRoutesNotWorldGrounding =>
      obtain ⟨complete, _noEvidence, notGrounded⟩ :=
        completed_technical_routes_do_not_supply_theory_world_grounding
      exact ⟨complete, notGrounded⟩
  | worldGroundingNotDimensionalCalculation =>
      obtain ⟨grounded, _nonzeroResidual, notCalculated⟩ :=
        theory_world_grounding_does_not_perform_dimensional_calculation
      exact ⟨grounded, notCalculated⟩
  | covarianceNotJointLaw =>
      obtain ⟨first, second, viscosity, dissipation, means, covariances, notLaw⟩ :=
        identical_first_and_second_moments_do_not_determine_the_joint_law
      exact ⟨⟨first, second, viscosity, dissipation, means, covariances⟩, notLaw⟩
  | marginalsNotJointLaw =>
      obtain ⟨firstProbability, secondProbability, firstMeasurable, secondMeasurable,
        firstIncompressible, secondIncompressible, marginals, notJoint⟩ :=
        agreement_of_each_one_point_law_does_not_determine_the_joint_law
      exact ⟨⟨firstProbability, secondProbability, firstMeasurable, secondMeasurable,
        firstIncompressible, secondIncompressible, marginals⟩, notJoint⟩
  | largeOffsetsNotPairwiseSeparation =>
      obtain ⟨physical, admissible, offsets, notPairs⟩ :=
        large_offsets_do_not_supply_large_pairwise_separation
      exact ⟨⟨physical, admissible, offsets⟩, notPairs⟩
  | coordinateChangeNotVelocityRescaling =>
      obtain ⟨physical, units, probability, notCoordinateOnly⟩ :=
        coordinate_rescaling_alone_does_not_rescale_the_joint_velocity_law
      exact ⟨⟨physical, units, probability⟩, notCoordinateOnly⟩
  | spatialDilationNotPreservedDissipation =>
      obtain ⟨physical, units, spatial, notPreserved⟩ :=
        spatial_dilation_alone_does_not_preserve_actual_dissipation
      exact ⟨⟨physical, units, spatial⟩, notPreserved⟩
  | boundedLocalClassNotGlobalUniversalLaw =>
      obtain ⟨physical, supported, notGlobal⟩ :=
        bounded_local_realization_does_not_supply_an_unsupported_universal_law
      exact ⟨⟨physical, supported⟩, notGlobal⟩
  | supportedNullVelocityNotPointwiseUniqueness =>
      obtain ⟨regular, incompressible, versions, supported, null, notEqual⟩ :=
        a_supported_null_velocity_does_not_fix_its_pointwise_conditional_law
      exact ⟨⟨regular, incompressible, versions, supported, null⟩, notEqual⟩
  | lawClassHomogeneityNotPointwiseHomogeneity =>
      obtain ⟨regular, incompressible, lawClass, notPointwise⟩ :=
        law_class_homogeneity_does_not_give_pointwise_homogeneity
      exact ⟨⟨regular, incompressible, lawClass⟩, notPointwise⟩
  | weakContinuityNotOffSupportUniqueness =>
      obtain ⟨regular, incompressible, first, second, firstContinuous, secondContinuous,
        unsupported, notEqual⟩ :=
        weak_continuity_without_velocity_support_does_not_fix_the_conditional_law
      exact ⟨⟨regular, incompressible, first, second, firstContinuous, secondContinuous,
        unsupported⟩, notEqual⟩
  | finiteCellNotAtomicPointLaw =>
      obtain ⟨regular, incompressible, version, atom, cell, law, computed, normalized, notEqual⟩ :=
        a_finite_resolution_cell_does_not_equal_even_a_unique_atomic_point_law
      have actual := conditioning_on_all_velocities_recovers_the_actual_unconditional_law
        shearVelocity (axis 0, 0) shearProbe _ version
      have lawEq := Option.some.inj (computed.symm.trans actual)
      subst law
      exact ⟨⟨regular, incompressible, version, atom, cell, computed, normalized⟩, notEqual⟩
  | supportedWeakPointNotPositiveSingletonCell =>
      obtain ⟨regular, incompressible, version, supported, continuous, normalized, notCell, absent⟩ :=
        a_supported_weak_conditional_value_does_not_give_a_positive_singleton_cell
      exact ⟨⟨regular, incompressible, version, supported, continuous, normalized, absent⟩, notCell⟩
  | admissibleCenterNotWholeCellAdmissibility =>
      obtain ⟨setup, supported, cell, localCell, notWhole⟩ :=
        an_admissible_center_does_not_admit_the_whole_positive_velocity_cell
      exact ⟨⟨setup, supported, cell, localCell⟩, notWhole⟩
  | individualProbesNotSimultaneousUncountableAgreement =>
      obtain ⟨regular, incompressible, everyProbe, notSimultaneous⟩ :=
        individual_probe_agreement_does_not_give_simultaneous_uncountable_agreement
      exact ⟨⟨regular, incompressible, everyProbe⟩, notSimultaneous⟩

theorem fidelity_certificate
    {T : Kolmogorov1941Types}
    (context : SemanticContext T)
    (definitions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localDefinitions)
    (applicability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localIsotropyApplicability)
    (moments : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localMomentStructure)
    (firstSimilarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstSimilarityScaling)
    (inertialSimilarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inertialRangeScaling)
    (ratios : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longitudinalTransverseRelations)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | localDefinitions => exact definitions
  | localIsotropyApplicability => exact applicability
  | localMomentStructure => exact moments
  | firstSimilarityScaling => exact firstSimilarity
  | inertialRangeScaling => exact inertialSimilarity
  | longitudinalTransverseRelations => exact ratios
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.KolmogorovLocalStructure1941
