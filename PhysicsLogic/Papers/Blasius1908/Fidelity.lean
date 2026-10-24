import PhysicsLogic.Papers.Blasius1908.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Blasius 1908

Small friction, thin-layer reduction, flat-plate similarity, numerical profile
matching, drag, separation onset, start protocols, convergence control, and
quantitative wake accuracy remain distinct source-grounded propositions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Blasius1908

open PhysicsLogic.Logic

namespace Fidelity

def smallFrictionProgramDependencySteps : List StepId :=
  [.deriveProgramResult, .stateProblem, .supplyInheritedCalculation]

def thinLayerReductionDependencySteps : List StepId :=
  [.deriveReductionResult] ++ smallFrictionProgramDependencySteps ++
    [.supplyReductionCalculation]

def separationMechanismDependencySteps : List StepId :=
  [.deriveMechanismResult] ++ thinLayerReductionDependencySteps ++
    [.supplyMechanismCalculation, .retainMechanismScope]

def flatPlateSimilarityDependencySteps : List StepId :=
  [.deriveSimilarityResult] ++ thinLayerReductionDependencySteps ++
    [.statePlateSetup, .supplySimilarityCalculation]

def flatPlateDragFormulaDependencySteps : List StepId :=
  [.deriveDragFormula] ++ flatPlateSimilarityDependencySteps ++
    [.supplyMatchingCalculation, .supplyDragCalculation]

def flatPlateResultDependencySteps : List StepId :=
  [.derivePlateResult] ++ flatPlateSimilarityDependencySteps ++
    [.supplyMatchingCalculation, .supplyDragCalculation,
      .deriveDragFormula, .retainPlateScope]

def steadySeparationDependencySteps : List StepId :=
  [.deriveSteadyResult] ++ separationMechanismDependencySteps ++
    [.supplySteadyCalculation, .retainSteadyScope]

def impulsiveStartDependencySteps : List StepId :=
  [.deriveImpulsiveResult] ++ thinLayerReductionDependencySteps ++
    [.supplyImpulsiveCalculation, .retainImpulsiveScope]

def acceleratedScopeDependencySteps : List StepId :=
  [.assembleAcceleratedScope, .assessAcceleratedApproximation,
    .retainSeriesConvergenceScope]

def acceleratedStartDependencySteps : List StepId :=
  [.deriveAcceleratedResult] ++ impulsiveStartDependencySteps ++
    [.supplyAcceleratedCalculation] ++ acceleratedScopeDependencySteps

def cylinderApplicationsDependencySteps : List StepId :=
  [.deriveCylinderResult] ++ steadySeparationDependencySteps ++
    [.deriveImpulsiveResult, .supplyImpulsiveCalculation,
      .retainImpulsiveScope, .deriveAcceleratedResult,
      .supplyAcceleratedCalculation] ++ acceleratedScopeDependencySteps ++
    [.supplyCylinderCalculation, .retainCylinderScope]

def completePaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveProgramResult, .stateProblem,
    .supplyInheritedCalculation, .deriveReductionResult,
    .supplyReductionCalculation, .deriveMechanismResult,
    .supplyMechanismCalculation, .retainMechanismScope,
    .deriveSimilarityResult, .statePlateSetup,
    .supplySimilarityCalculation, .derivePlateResult,
    .supplyMatchingCalculation, .supplyDragCalculation,
    .deriveDragFormula, .retainPlateScope, .deriveSteadyResult,
    .supplySteadyCalculation, .retainSteadyScope,
    .deriveImpulsiveResult, .supplyImpulsiveCalculation,
    .retainImpulsiveScope, .deriveAcceleratedResult,
    .supplyAcceleratedCalculation, .assembleAcceleratedScope,
    .assessAcceleratedApproximation, .retainSeriesConvergenceScope,
    .deriveCylinderResult, .supplyCylinderCalculation,
    .retainCylinderScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .problem, expectedSteps := [.stateProblem] },
   { claim := .inheritedCalculation,
     expectedSteps := [.supplyInheritedCalculation] },
   { claim := .programResult,
     expectedSteps := smallFrictionProgramDependencySteps },
   { claim := .reductionCalculation,
     expectedSteps := [.supplyReductionCalculation] },
   { claim := .reductionResult,
     expectedSteps := thinLayerReductionDependencySteps },
   { claim := .mechanismCalculation,
     expectedSteps := [.supplyMechanismCalculation] },
   { claim := .mechanismScope,
     expectedSteps := [.retainMechanismScope] },
   { claim := .mechanismResult,
     expectedSteps := separationMechanismDependencySteps },
   { claim := .plateSetup, expectedSteps := [.statePlateSetup] },
   { claim := .similarityCalculation,
     expectedSteps := [.supplySimilarityCalculation] },
   { claim := .similarityResult,
     expectedSteps := flatPlateSimilarityDependencySteps },
   { claim := .similarityFormula,
     expectedSteps := [.deriveSimilarityFormula] ++
       flatPlateSimilarityDependencySteps },
   { claim := .matchingCalculation,
     expectedSteps := [.supplyMatchingCalculation] },
   { claim := .dragCalculation,
     expectedSteps := [.supplyDragCalculation] },
   { claim := .dragFormula,
     expectedSteps := flatPlateDragFormulaDependencySteps },
   { claim := .plateScope, expectedSteps := [.retainPlateScope] },
   { claim := .plateResult,
     expectedSteps := flatPlateResultDependencySteps },
   { claim := .steadyCalculation,
     expectedSteps := [.supplySteadyCalculation] },
   { claim := .steadyScope, expectedSteps := [.retainSteadyScope] },
   { claim := .steadyResult,
     expectedSteps := steadySeparationDependencySteps },
   { claim := .impulsiveCalculation,
     expectedSteps := [.supplyImpulsiveCalculation] },
   { claim := .impulsiveScope, expectedSteps := [.retainImpulsiveScope] },
   { claim := .impulsiveResult,
     expectedSteps := impulsiveStartDependencySteps },
   { claim := .acceleratedCalculation,
     expectedSteps := [.supplyAcceleratedCalculation] },
   { claim := .accelerationAssessment,
     expectedSteps := [.assessAcceleratedApproximation] },
   { claim := .convergenceScope,
     expectedSteps := [.retainSeriesConvergenceScope] },
   { claim := .acceleratedScope,
     expectedSteps := acceleratedScopeDependencySteps },
   { claim := .acceleratedResult,
     expectedSteps := acceleratedStartDependencySteps },
   { claim := .cylinderCalculation,
     expectedSteps := [.supplyCylinderCalculation] },
   { claim := .cylinderScope, expectedSteps := [.retainCylinderScope] },
   { claim := .cylinderResult,
     expectedSteps := cylinderApplicationsDependencySteps },
   { claim := .completeResult,
     expectedSteps := completePaperDependencySteps },
   { claim := .epistemicScope,
     expectedSteps := [.retainEpistemicScope] },
   { claim := .qualifiedResult,
     expectedSteps := [.deriveQualifiedResult] ++
       completePaperDependencySteps ++ [.retainEpistemicScope] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .problem, expectedStatuses := [.physicalPrinciple] },
   { claim := .inheritedCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .programResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult] },
   { claim := .reductionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .reductionResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation] },
   { claim := .mechanismCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .mechanismScope,
     expectedStatuses := [.openObligation] },
   { claim := .mechanismResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation] },
   { claim := .plateSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .similarityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .similarityResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation] },
   { claim := .similarityFormula,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .importedResult] },
   { claim := .matchingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dragCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dragFormula,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .importedResult] },
   { claim := .plateScope,
     expectedStatuses := [.controlledApproximation] },
   { claim := .plateResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .controlledApproximation] },
   { claim := .steadyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .steadyScope,
     expectedStatuses := [.controlledApproximation] },
   { claim := .steadyResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation,
       .controlledApproximation] },
   { claim := .impulsiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .impulsiveScope,
     expectedStatuses := [.openObligation] },
   { claim := .impulsiveResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation] },
   { claim := .acceleratedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .accelerationAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .convergenceScope,
     expectedStatuses := [.openObligation] },
   { claim := .acceleratedScope,
     expectedStatuses := [.logicalRule, .controlledApproximation,
       .openObligation] },
   { claim := .acceleratedResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation,
       .controlledApproximation] },
   { claim := .cylinderCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .cylinderScope,
     expectedStatuses := [.controlledApproximation] },
   { claim := .cylinderResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation,
       .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation,
       .controlledApproximation] },
   { claim := .epistemicScope,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .importedResult, .paperDerivation, .openObligation,
       .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .smallFrictionProgram, expectedRoutes := [] },
   { route := .thinLayerReduction,
     expectedRoutes := [.smallFrictionProgram] },
   { route := .separationMechanism,
     expectedRoutes := [.thinLayerReduction] },
   { route := .flatPlateSimilarity,
     expectedRoutes := [.thinLayerReduction] },
   { route := .flatPlateDrag,
     expectedRoutes := [.flatPlateSimilarity] },
   { route := .steadySeparation,
     expectedRoutes := [.separationMechanism] },
   { route := .impulsiveStart,
     expectedRoutes := [.thinLayerReduction] },
   { route := .acceleratedStart,
     expectedRoutes := [.impulsiveStart] },
   { route := .cylinderApplications,
     expectedRoutes := [.steadySeparation, .impulsiveStart,
       .acceleratedStart] },
   { route := .completeAssessment,
     expectedRoutes := [.smallFrictionProgram, .thinLayerReduction,
       .separationMechanism, .flatPlateSimilarity, .flatPlateDrag,
       .steadySeparation, .impulsiveStart, .acceleratedStart,
       .cylinderApplications] }]

open BlasiusFramework.Countermodels
open FlatPlateDragFormulaReadout.Countermodels

inductive BoundaryId where
  | smallFrictionNotGlobalViscousIrrelevance
  | potentialFailuresNotHelmholtzPressureBoundaryFailure
  | adheringThinLayerNotReducedBoundaryEquations
  | tangentialNoSlipNotWallImpermeability
  | stationaryNoSlipNotOuterVelocityRecovery
  | impermeabilityNotTangentialNoSlip
  | inheritedOuterPressureNotSeparationOnset
  | positiveCoordinatePressureGradientNotFlowDirectedRise
  | zeroWallShearNotNearWallFlowReversal
  | namedFlatPlateSimilarityNotPrintedBoundaryProblem
  | namedFlatPlateDragNotPrintedDragFormulas
  | zeroPressureGradientNotFlatPlateProfile
  | similarityReductionNotNumericalProfileMatching
  | truncatedPressureNotExactPressure
  | separationOnsetNotDevelopedWake
  | impulsiveStartNotUniformAcceleration
  | uniformAccelerationNotImpulsiveStart
  | correctedSeparationZeroNotAllSeriesConvergence
  | frictionIndependentOnsetNotFrictionIndependentThickness
  | frictionIndependentOnsetNotFrictionIndependentDrag
  | calculatedFlowFigureNotQuantitativelyAccurateWake
  | completedModelClaimNotTheoryGrounding
  | completedModelClaimNotPhysicalWorldGrounding
  | smallViscosityNotDiscardedTermControl
  | smallPressureVariationNotPressureGradientMatching
  | controlledFullFlowNotExactReducedEquation
  | unsteadyViscousBalanceNotSteadyBalance
  | actualWallMatchingAndBracketNotProfileEquation
  | reportedBracketNotWallCalibration
  | roundedReportNotExactWallForce
  | integrableWallForceNotBoundedLeadingEdgeStress
  | actualSimilarityKinematicsNotMomentum
  | nonunitSimilarityScalesNotMomentum
  | equationScalingNotSelectedFlowSimilarity
  | localWallFlowNotConstantOuterStream
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .actualSimilarityKinematicsNotMomentum =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.RetainedSimilarityFieldControl (2653 / 2000) ∧
          FlatPlateProfileControls.reportedBracket (2653 / 2000))
        ((FlatPlateProfileControls.profileGeometry (2653 / 2000)).InteriorMomentumEquation)
  | .nonunitSimilarityScalesNotMomentum =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.nonunitTrial.PhysicalParameters ∧
          (∀ x, 0 < x ->
            (FlatPlateProfileControls.nonunitTrial.tangential x 0 = 0 ∧
              FlatPlateProfileControls.nonunitTrial.normal x 0 = 0) ∧
              Filter.Tendsto (FlatPlateProfileControls.nonunitTrial.tangential x)
                Filter.atTop (nhds 6)) ∧
          FlatPlateProfileControls.nonunitTrial.fields.RegularAt 0 1 (4 / 3) ∧
          FlatPlateProfileControls.nonunitTrial.fields.continuityResidual 0 1 (4 / 3) = 0)
        (FlatPlateProfileControls.nonunitTrial.fields.retainedTangentialResidual 0 1 (4 / 3) = 0)
  | .equationScalingNotSelectedFlowSimilarity =>
      PaperFidelity.Separates
        (SimilaritySelectionControl.ScalingClosedLocalWallFamilyAt ∧
          SimilaritySelectionControl.LocalWallFlowAt 1 ∧
          (SimilaritySelectionControl.shear 1).tangential 0 1 1 = 1 ∧
          (SimilaritySelectionControl.shear 2).tangential 0 1 1 = 2)
        (SimilaritySelectionControl.SelectedFlowSelfSimilarAt 1)
  | .localWallFlowNotConstantOuterStream =>
      PaperFidelity.Separates
        (SimilaritySelectionControl.LocalWallFlowAt 1)
        (Filter.Tendsto ((SimilaritySelectionControl.shear 1).tangential 0 1)
          Filter.atTop (nhds 6))
  | .actualWallMatchingAndBracketNotProfileEquation =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.RetainedProfileControl (2653 / 2000) ∧
          FlatPlateProfileControls.reportedBracket (2653 / 2000))
        (FlatPlateProfileControls.ProfileEquationAt (2653 / 2000))
  | .reportedBracketNotWallCalibration =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.RetainedProfileControl 2 ∧
          FlatPlateProfileControls.reportedBracket (2653 / 2000))
        ((2653 / 2000 : Real) = FlatPlateProfileControls.second 2 0)
  | .roundedReportNotExactWallForce =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.RetainedProfileControl (2653 / 2000) ∧
          FlatPlateProfileControls.reportedBracket (2653 / 2000))
        ((FlatPlateProfileControls.wall (2653 / 2000)).symmetricTwoFaceDrag =
          (1327 : Real) / 1000 * 2 * Real.sqrt 9)
  | .integrableWallForceNotBoundedLeadingEdgeStress =>
      PaperFidelity.Separates
        (FlatPlateProfileControls.RetainedProfileControl 2)
        (∃ bound : Real, ∀ x, 0 < x → x ≤ 9 → (FlatPlateProfileControls.wall 2).traction x ≤ bound)
  | .smallViscosityNotDiscardedTermControl =>
      PaperFidelity.Separates
        ((0 : Real) < (1 / 10 : Real) ^ 2 ∧ (1 / 10 : Real) ^ 2 < 1)
        (|(1 / 10 : Real) ^ 2 *
          PhysicsLogic.Framework.BoundaryLayerFieldReduction.dxx (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.rapidStreamwiseProfile (1 / 10)) 0 0 0| ≤
            (1 / 10 : Real) ^ 2)
  | .smallPressureVariationNotPressureGradientMatching =>
      PaperFidelity.Separates
        (∀ x y, y ∈ Set.Icc (0 : Real) (1 / 10) ->
          |PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingPressure (1 / 10) 0 x y -
            PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingEdgePressure (1 / 10) x| ≤ (1 / 10 : Real) ^ 2)
        (∀ x y, y ∈ Set.Icc (0 : Real) (1 / 10) ->
          |PhysicsLogic.Framework.BoundaryLayerFieldReduction.dx (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingPressure (1 / 10)) 0 x y -
            deriv (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingEdgePressure (1 / 10)) x| ≤ (1 / 10 : Real) ^ 2)
  | .controlledFullFlowNotExactReducedEquation =>
      PaperFidelity.Separates
        ((PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.harmonicPotentialFlow (1 / 10)).NonvacuousControlledReductionAt
          0 0 (1 / 10) (2 * (1 / 10 : Real) ^ 2))
        ((PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.harmonicPotentialFlow (1 / 10)).retainedTangentialResidual
          0 0 (1 / 10) = 0)
  | .unsteadyViscousBalanceNotSteadyBalance =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.unsteadyWallLayer.NonvacuousControlledReductionAt 0 0 (1 / 10) 0 ∧
          ∀ time x, PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.unsteadyWallLayer.tangential time x 0 = 0 ∧
            PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.unsteadyWallLayer.normal time x 0 = 0)
        (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.unsteadyWallLayer.steadyTangentialResidual 0 0 (1 / 10) = 0)
  | .smallFrictionNotGlobalViscousIrrelevance =>
      PaperFidelity.Separates
        blasiusFrictionContrastReadout.HasSmallFrictionLayerContrastAt
        blasiusFrictionContrastReadout.HasGloballyNegligibleFrictionAt
  | .potentialFailuresNotHelmholtzPressureBoundaryFailure =>
      PaperFidelity.Separates
        (PotentialHelmholtzObstructionReadout.HasPotentialAdherenceFailureAt
            potentialFailuresWithoutHelmholtzPressureBoundaryFailure ∧
          PotentialHelmholtzObstructionReadout.HasPotentialVorticityFailureAt
            potentialFailuresWithoutHelmholtzPressureBoundaryFailure)
        (PotentialHelmholtzObstructionReadout.HasHelmholtzPressureBoundaryFailureAt
          potentialFailuresWithoutHelmholtzPressureBoundaryFailure)
  | .adheringThinLayerNotReducedBoundaryEquations =>
      PaperFidelity.Separates
        (HasAdheringThinLayerAt adheringThinLayerWithoutReducedEquations)
        (RealizesReducedBoundaryEquationsAt
          adheringThinLayerWithoutReducedEquations)
  | .tangentialNoSlipNotWallImpermeability =>
      PaperFidelity.Separates
        (blasiusTangentialWallMatchingWithPenetration.HasWallTangentialMatchingAt ∧
          blasiusTangentialWallMatchingWithPenetration.HasOuterTangentialMatchingAt)
        blasiusTangentialWallMatchingWithPenetration.HasWallNormalMatchingAt
  | .stationaryNoSlipNotOuterVelocityRecovery =>
      PaperFidelity.Separates
        (blasiusStationaryWallWithoutOuterRecovery.HasWallTangentialMatchingAt ∧
          blasiusStationaryWallWithoutOuterRecovery.HasWallNormalMatchingAt)
        blasiusStationaryWallWithoutOuterRecovery.HasOuterTangentialMatchingAt
  | .impermeabilityNotTangentialNoSlip =>
      PaperFidelity.Separates
        (blasiusImpermeableOuterMatchWithTangentialSlip.HasWallNormalMatchingAt ∧
          blasiusImpermeableOuterMatchWithTangentialSlip.HasOuterTangentialMatchingAt)
        blasiusImpermeableOuterMatchWithTangentialSlip.HasWallTangentialMatchingAt
  | .inheritedOuterPressureNotSeparationOnset =>
      PaperFidelity.Separates
        (InheritsOuterPressureAt inheritedPressureWithoutSeparation)
        (HasCalculatedSeparationOnsetAt inheritedPressureWithoutSeparation)
  | .positiveCoordinatePressureGradientNotFlowDirectedRise =>
      PaperFidelity.Separates
        (ReducedDirectionalPressureReadout.HasPositiveCoordinatePressureGradientAt
          positiveCoordinateGradientOpposingPhysicalFlow)
        (ReducedDirectionalPressureReadout.HasFlowDirectedAdversePressureRiseAt
          positiveCoordinateGradientOpposingPhysicalFlow)
  | .zeroWallShearNotNearWallFlowReversal =>
      PaperFidelity.Separates
        (ReducedWallShearReversalReadout.HasZeroWallShearAt
          zeroWallShearWithoutNearWallReversal)
        (ReducedWallShearReversalReadout.HasNearWallFlowReversalAt
          zeroWallShearWithoutNearWallReversal)
  | .namedFlatPlateSimilarityNotPrintedBoundaryProblem =>
      PaperFidelity.Separates
        (hasNamedFlatPlateSimilarity wrongPrintedFlatPlateBoundaryValueModel)
        (retainsPrintedFlatPlateBoundaryValueProblem
          wrongPrintedFlatPlateBoundaryValueModel)
  | .namedFlatPlateDragNotPrintedDragFormulas =>
      PaperFidelity.Separates
        (NamedFlatPlateDragCalculationAt wrongNamedFlatPlateDragCalculation)
        wrongNamedFlatPlateDragCalculation.SourceFormulaAt
  | .zeroPressureGradientNotFlatPlateProfile =>
      PaperFidelity.Separates
        (HasZeroPressureGradientAt zeroPressureWithoutFlatPlateProfile)
        (RealizesFlatPlateProfileAt zeroPressureWithoutFlatPlateProfile)
  | .similarityReductionNotNumericalProfileMatching =>
      PaperFidelity.Separates
        (RealizesFlatPlateSimilarityAt similarityWithoutNumericalMatching)
        (RealizesNumericalProfileMatchingAt
          similarityWithoutNumericalMatching)
  | .truncatedPressureNotExactPressure =>
      PaperFidelity.Separates
        (HasTruncatedPressureExpansionAt truncatedPressureWithOmittedTerm)
        (IsQuantitativelyExactPressureAt truncatedPressureWithOmittedTerm)
  | .separationOnsetNotDevelopedWake =>
      PaperFidelity.Separates
        (HasZeroWallShearOnsetAt separationOnsetWithoutDevelopedWake)
        (HasDevelopedSeparatedWakeAt separationOnsetWithoutDevelopedWake)
  | .impulsiveStartNotUniformAcceleration =>
      PaperFidelity.Separates
        impulsiveStartReadout.HasImpulsiveInitialConditionAt
        impulsiveStartReadout.HasUniformAccelerationAt
  | .uniformAccelerationNotImpulsiveStart =>
      PaperFidelity.Separates
        uniformlyAcceleratedStartReadout.HasUniformAccelerationAt
        uniformlyAcceleratedStartReadout.HasImpulsiveInitialConditionAt
  | .correctedSeparationZeroNotAllSeriesConvergence =>
      PaperFidelity.Separates
        (HasCorrectedSeparationZeroAt correctedZeroOutsideOneSeriesRadius)
        (HasEverySelectedSeriesConvergentAt correctedZeroOutsideOneSeriesRadius)
  | .frictionIndependentOnsetNotFrictionIndependentThickness =>
      PaperFidelity.Separates
        (HasFrictionIndependentReducedOnsetAt
          invariantOnsetWithFrictionDependentLayerAndDrag)
        (HasFrictionIndependentThicknessAt
          invariantOnsetWithFrictionDependentLayerAndDrag)
  | .frictionIndependentOnsetNotFrictionIndependentDrag =>
      PaperFidelity.Separates
        (HasFrictionIndependentReducedOnsetAt
          invariantOnsetWithFrictionDependentLayerAndDrag)
        (HasFrictionIndependentResistanceAt
          invariantOnsetWithFrictionDependentLayerAndDrag)
  | .calculatedFlowFigureNotQuantitativelyAccurateWake =>
      PaperFidelity.Separates
        (HasCalculatedFlowFigureAt calculatedFigureWithoutQuantitativeAccuracy)
        (IsQuantitativelyAccurateSeparatedFlowAt
          calculatedFigureWithoutQuantitativeAccuracy)
  | .completedModelClaimNotTheoryGrounding =>
      PaperFidelity.Separates
        (completedButUngrounded.modelEntails () () ())
        (completedButUngrounded.theoryEntails () () ())
  | .completedModelClaimNotPhysicalWorldGrounding =>
      PaperFidelity.Separates
        (completedButUngrounded.modelEntails () () ())
        (completedButUngrounded.trueIn () () ())

set_option maxRecDepth 400000 in
set_option maxHeartbeats 220000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualSimilarityKinematicsNotMomentum =>
      exact FlatPlateProfileControls.a_reported_bracket_and_actual_similarity_fields_still_do_not_solve_momentum
  | nonunitSimilarityScalesNotMomentum =>
      obtain ⟨regular, continuity, residual⟩ :=
        FlatPlateProfileControls.the_nonunit_trial_has_a_strictly_nonzero_actual_momentum_residual
      exact ⟨⟨FlatPlateProfileControls.the_nonunit_trial_retains_the_original_similarity_normalization.1,
        FlatPlateProfileControls.the_nonunit_trial_matches_the_actual_wall_and_outer_stream,
        regular, continuity⟩, ne_of_lt residual⟩
  | equationScalingNotSelectedFlowSimilarity =>
      exact SimilaritySelectionControl.local_equation_covariance_does_not_select_a_self_similar_flow
  | localWallFlowNotConstantOuterStream =>
      exact SimilaritySelectionControl.the_local_shear_control_does_not_match_a_constant_outer_stream
  | actualWallMatchingAndBracketNotProfileEquation =>
      exact FlatPlateProfileControls.a_reported_coefficient_bracket_does_not_solve_the_profile_equation
  | reportedBracketNotWallCalibration =>
      exact FlatPlateProfileControls.a_reported_coefficient_does_not_calibrate_an_independent_wall_profile
  | roundedReportNotExactWallForce =>
      exact FlatPlateProfileControls.the_rounded_two_face_report_is_not_the_actual_force
  | integrableWallForceNotBoundedLeadingEdgeStress =>
      exact FlatPlateProfileControls.an_integrable_leading_edge_stress_need_not_be_bounded
  | smallViscosityNotDiscardedTermControl =>
      have actual := PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.small_viscosity_does_not_control_discarded_streamwise_diffusion
        (epsilon := (1 / 10 : Real)) (by norm_num) (by norm_num)
      refine ⟨⟨actual.1, actual.2.1⟩, ?_⟩
      rw [actual.2.2]
      norm_num
  | smallPressureVariationNotPressureGradientMatching =>
      have actual := PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.uniformly_small_pressure_variation_can_have_order_one_gradient_mismatch
        (epsilon := (1 / 10 : Real)) (by norm_num)
      refine ⟨fun x y point => actual.1 0 x y point, ?_⟩
      intro gradients
      have atWall := gradients 0 0 (by norm_num)
      rw [actual.2] at atWall
      norm_num at atWall
  | controlledFullFlowNotExactReducedEquation =>
      exact PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.exact_full_flow_can_have_a_controlled_but_nonzero_reduced_residual
        (epsilon := (1 / 10 : Real)) (by norm_num)
  | unsteadyViscousBalanceNotSteadyBalance =>
      have actual := PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.actual_unsteady_boundary_balance_does_not_supply_a_steady_balance
      refine ⟨⟨actual.1, ?_⟩, actual.2⟩
      intro time x
      exact (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.unsteady_wall_layer_solves_full_equations_with_a_stationary_wall time x 0).2
  | smallFrictionNotGlobalViscousIrrelevance =>
      exact small_friction_does_not_make_friction_globally_irrelevant
  | potentialFailuresNotHelmholtzPressureBoundaryFailure =>
      exact
        ⟨⟨potential_theory_failures_do_not_supply_helmholtz_pressure_boundary_failure.1,
            potential_theory_failures_do_not_supply_helmholtz_pressure_boundary_failure.2.1⟩,
          potential_theory_failures_do_not_supply_helmholtz_pressure_boundary_failure.2.2⟩
  | adheringThinLayerNotReducedBoundaryEquations =>
      exact adherence_and_thinness_do_not_perform_reduction
  | tangentialNoSlipNotWallImpermeability =>
      obtain ⟨tangential, outer, notNormal⟩ :=
        tangential_no_slip_does_not_supply_wall_impermeability
      exact ⟨⟨tangential, outer⟩, notNormal⟩
  | stationaryNoSlipNotOuterVelocityRecovery =>
      obtain ⟨tangential, normal, notOuter⟩ :=
        stationary_no_slip_does_not_supply_outer_velocity_recovery
      exact ⟨⟨tangential, normal⟩, notOuter⟩
  | impermeabilityNotTangentialNoSlip =>
      obtain ⟨normal, outer, notTangential⟩ :=
        impermeability_and_outer_recovery_do_not_supply_tangential_no_slip
      exact ⟨⟨normal, outer⟩, notTangential⟩
  | inheritedOuterPressureNotSeparationOnset =>
      exact outer_pressure_inheritance_does_not_calculate_separation
  | positiveCoordinatePressureGradientNotFlowDirectedRise =>
      exact
        positive_coordinate_gradient_does_not_supply_flow_directed_pressure_rise
  | zeroWallShearNotNearWallFlowReversal =>
      exact zero_wall_shear_does_not_supply_near_wall_flow_reversal
  | namedFlatPlateSimilarityNotPrintedBoundaryProblem =>
      exact
        named_flat_plate_similarity_does_not_supply_printed_boundary_value_problem
  | namedFlatPlateDragNotPrintedDragFormulas =>
      exact named_flat_plate_drag_calculation_does_not_supply_source_formulas
  | zeroPressureGradientNotFlatPlateProfile =>
      exact zero_pressure_gradient_does_not_supply_flat_plate_profile
  | similarityReductionNotNumericalProfileMatching =>
      exact similarity_reduction_does_not_supply_numerical_matching
  | truncatedPressureNotExactPressure =>
      exact truncated_pressure_expansion_need_not_be_quantitatively_exact
  | separationOnsetNotDevelopedWake =>
      exact onset_criterion_does_not_model_developed_wake
  | impulsiveStartNotUniformAcceleration =>
      exact ⟨impulsive_and_accelerated_starts_are_not_interchangeable.1,
        impulsive_and_accelerated_starts_are_not_interchangeable.2.1⟩
  | uniformAccelerationNotImpulsiveStart =>
      exact ⟨impulsive_and_accelerated_starts_are_not_interchangeable.2.2.1,
        impulsive_and_accelerated_starts_are_not_interchangeable.2.2.2⟩
  | correctedSeparationZeroNotAllSeriesConvergence =>
      exact corrected_zero_does_not_prove_every_series_converges
  | frictionIndependentOnsetNotFrictionIndependentThickness =>
      exact
        ⟨reduced_onset_independence_does_not_globalize_to_thickness_or_drag.1,
          reduced_onset_independence_does_not_globalize_to_thickness_or_drag.2.1⟩
  | frictionIndependentOnsetNotFrictionIndependentDrag =>
      exact
        ⟨reduced_onset_independence_does_not_globalize_to_thickness_or_drag.1,
          reduced_onset_independence_does_not_globalize_to_thickness_or_drag.2.2⟩
  | calculatedFlowFigureNotQuantitativelyAccurateWake =>
      exact calculated_figure_need_not_be_quantitative_separated_flow
  | completedModelClaimNotTheoryGrounding =>
      exact ⟨technical_completion_does_not_supply_grounding.1,
        technical_completion_does_not_supply_grounding.2.1⟩
  | completedModelClaimNotPhysicalWorldGrounding =>
      exact ⟨technical_completion_does_not_supply_grounding.1,
        technical_completion_does_not_supply_grounding.2.2⟩

theorem fidelity_certificate
    {T : Blasius1908Types}
    (context : SemanticContext T)
    (program : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallFrictionProgram)
    (reduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thinLayerReduction)
    (mechanism : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separationMechanism)
    (similarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateSimilarity)
    (drag : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateDrag)
    (steady : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .steadySeparation)
    (impulsive : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .impulsiveStart)
    (accelerated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .acceleratedStart)
    (cylinder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cylinderApplications)
    (assessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | smallFrictionProgram => exact program
  | thinLayerReduction => exact reduction
  | separationMechanism => exact mechanism
  | flatPlateSimilarity => exact similarity
  | flatPlateDrag => exact drag
  | steadySeparation => exact steady
  | impulsiveStart => exact impulsive
  | acceleratedStart => exact accelerated
  | cylinderApplications => exact cylinder
  | completeAssessment => exact assessment

end Fidelity

end PhysicsLogic.Papers.Blasius1908
