import PhysicsLogic.Papers.Minkowski1908.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Minkowski1908

All original source claims preserve finite-c quadratic formulas, Michelson evidence, the separately assumed world postulate, four-dimensional causal geometry, point-charge dynamics, restricted gravity analogy, and unproved universal expectations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels

def finiteCInvarianceDependencySteps : List StepId :=
  [.deriveFiniteCInvariance, .stateFiniteCSetup, .calculateFiniteCGroup]

def finiteCFormulaDependencySteps : List StepId :=
  [.retainFiniteCQuadraticFormulaPackage, .deriveFiniteCInvariance, .stateFiniteCSetup,
   .calculateFiniteCGroup]

def preferredDirectionNotDetectedDependencySteps : List StepId :=
  [.inferPreferredDirectionNotDetected, .stateMichelsonSetup, .calculateMichelsonEvidence]

def worldLineKinematicsDependencySteps : List StepId :=
  [.deriveWorldLineKinematics, .deriveFiniteCInvariance, .stateFiniteCSetup,
   .calculateFiniteCGroup, .stateWorldPostulate, .stateWorldLineSetup, .calculateContraction]

def causalProperTimeGeometryDependencySteps : List StepId :=
  [.deriveCausalProperTimeGeometry, .deriveWorldLineKinematics, .deriveFiniteCInvariance,
   .stateFiniteCSetup, .calculateFiniteCGroup, .stateWorldPostulate, .stateWorldLineSetup,
   .calculateContraction, .stateCausalSetup, .calculateCausalProperTimeGeometry]

def fourDimensionalDynamicsDependencySteps : List StepId :=
  [.deriveFourDynamics, .deriveCausalProperTimeGeometry, .deriveWorldLineKinematics,
   .deriveFiniteCInvariance, .stateFiniteCSetup, .calculateFiniteCGroup, .stateWorldPostulate,
   .stateWorldLineSetup, .calculateContraction, .stateCausalSetup,
   .calculateCausalProperTimeGeometry, .stateDynamicsSetup, .calculateFourDynamics]

def pointChargeElectrodynamicsDependencySteps : List StepId :=
  [.derivePointChargeElectrodynamics, .deriveCausalProperTimeGeometry,
   .deriveWorldLineKinematics, .deriveFiniteCInvariance, .stateFiniteCSetup,
   .calculateFiniteCGroup, .stateWorldPostulate, .stateWorldLineSetup, .calculateContraction,
   .stateCausalSetup, .calculateCausalProperTimeGeometry, .statePointChargeSetup,
   .calculatePointChargeElectrodynamics]

def qualifiedGravityProposalDependencySteps : List StepId :=
  [.deriveQualifiedGravityProposal, .derivePointChargeElectrodynamics,
   .deriveCausalProperTimeGeometry, .deriveWorldLineKinematics, .deriveFiniteCInvariance,
   .stateFiniteCSetup, .calculateFiniteCGroup, .stateWorldPostulate, .stateWorldLineSetup,
   .calculateContraction, .stateCausalSetup, .calculateCausalProperTimeGeometry,
   .statePointChargeSetup, .calculatePointChargeElectrodynamics, .stateGravityProposal,
   .stateInertialSource, .calculateGravityApproximation, .retainUniversalGravityLimitation]

def closingInterpretationDependencySteps : List StepId :=
  [.composeClosingInterpretation, .stateUniversalExpectation,
   .stateFutureConfirmationExpectation, .retainWorldPostulateDerivationLimitation]

def completePaperConclusionsDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveFiniteCInvariance, .stateFiniteCSetup,
   .calculateFiniteCGroup, .inferPreferredDirectionNotDetected, .stateMichelsonSetup,
   .calculateMichelsonEvidence, .deriveWorldLineKinematics, .stateWorldPostulate,
   .stateWorldLineSetup, .calculateContraction, .deriveCausalProperTimeGeometry,
   .stateCausalSetup, .calculateCausalProperTimeGeometry, .deriveFourDynamics,
   .stateDynamicsSetup, .calculateFourDynamics, .derivePointChargeElectrodynamics,
   .statePointChargeSetup, .calculatePointChargeElectrodynamics,
   .deriveQualifiedGravityProposal, .stateGravityProposal, .stateInertialSource,
   .calculateGravityApproximation, .retainUniversalGravityLimitation,
   .composeClosingInterpretation, .stateUniversalExpectation,
   .stateFutureConfirmationExpectation, .retainWorldPostulateDerivationLimitation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteCSetup, expectedSteps := [.stateFiniteCSetup] },
   { claim := .finiteCGroupCalculation, expectedSteps := [.calculateFiniteCGroup] },
   { claim := .finiteCInvariance, expectedSteps := finiteCInvarianceDependencySteps },
   { claim := .finiteCFormula, expectedSteps := finiteCFormulaDependencySteps },
   { claim := .michelsonEvidenceSetup, expectedSteps := [.stateMichelsonSetup] },
   { claim := .michelsonEvidenceCalculation, expectedSteps := [.calculateMichelsonEvidence] },
   { claim := .preferredDirectionNotDetected, expectedSteps := preferredDirectionNotDetectedDependencySteps },
   { claim := .worldPostulate, expectedSteps := [.stateWorldPostulate] },
   { claim := .worldLineKinematicSetup, expectedSteps := [.stateWorldLineSetup] },
   { claim := .contractionCalculation, expectedSteps := [.calculateContraction] },
   { claim := .worldLineKinematics, expectedSteps := worldLineKinematicsDependencySteps },
   { claim := .causalGeometrySetup, expectedSteps := [.stateCausalSetup] },
   { claim := .causalProperTimeCalculation, expectedSteps := [.calculateCausalProperTimeGeometry] },
   { claim := .causalProperTimeGeometry, expectedSteps := causalProperTimeGeometryDependencySteps },
   { claim := .dynamicsSetup, expectedSteps := [.stateDynamicsSetup] },
   { claim := .fourDynamicsCalculation, expectedSteps := [.calculateFourDynamics] },
   { claim := .fourDimensionalDynamics, expectedSteps := fourDimensionalDynamicsDependencySteps },
   { claim := .pointChargeSetup, expectedSteps := [.statePointChargeSetup] },
   { claim := .pointChargeCalculation, expectedSteps := [.calculatePointChargeElectrodynamics] },
   { claim := .pointChargeElectrodynamics, expectedSteps := pointChargeElectrodynamicsDependencySteps },
   { claim := .gravityProposal, expectedSteps := [.stateGravityProposal] },
   { claim := .inertialSource, expectedSteps := [.stateInertialSource] },
   { claim := .gravityCalculation, expectedSteps := [.calculateGravityApproximation] },
   { claim := .universalGravityNotEstablished, expectedSteps := [.retainUniversalGravityLimitation] },
   { claim := .qualifiedGravityProposal, expectedSteps := qualifiedGravityProposalDependencySteps },
   { claim := .universalWorldPostulateExpectation, expectedSteps := [.stateUniversalExpectation] },
   { claim := .futureConfirmationExpectation, expectedSteps := [.stateFutureConfirmationExpectation] },
   { claim := .universalWorldPostulateNotDerived, expectedSteps := [.retainWorldPostulateDerivationLimitation] },
   { claim := .closingInterpretation, expectedSteps := closingInterpretationDependencySteps },
   { claim := .completePaperConclusions, expectedSteps := completePaperConclusionsDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteCSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteCGroupCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .finiteCInvariance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .finiteCFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .michelsonEvidenceSetup,
     expectedStatuses := [.importedResult] },
   { claim := .michelsonEvidenceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .preferredDirectionNotDetected,
     expectedStatuses := [.interpretiveInference, .importedResult, .deferredCalculation] },
   { claim := .worldPostulate,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .worldLineKinematicSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .contractionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .worldLineKinematics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .causalGeometrySetup,
     expectedStatuses := [.definition] },
   { claim := .causalProperTimeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .causalProperTimeGeometry,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .dynamicsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fourDynamicsCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .fourDimensionalDynamics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .pointChargeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .pointChargeCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .pointChargeElectrodynamics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .importedResult] },
   { claim := .gravityProposal,
     expectedStatuses := [.authorExpectation] },
   { claim := .inertialSource,
     expectedStatuses := [.controlledApproximation] },
   { claim := .gravityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .universalGravityNotEstablished,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedGravityProposal,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .importedResult, .authorExpectation, .controlledApproximation, .openObligation] },
   { claim := .universalWorldPostulateExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .futureConfirmationExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .universalWorldPostulateNotDerived,
     expectedStatuses := [.openObligation] },
   { claim := .closingInterpretation,
     expectedStatuses := [.interpretiveInference, .authorExpectation, .openObligation] },
   { claim := .completePaperConclusions,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .deferredCalculation, .interpretiveInference, .importedResult, .definition, .authorExpectation, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finiteCInvariance, expectedRoutes := [] },
   { route := .michelsonEvidence, expectedRoutes := [] },
   { route := .worldLineKinematics, expectedRoutes := [.finiteCInvariance] },
   { route := .causalProperTimeGeometry, expectedRoutes := [.worldLineKinematics] },
   { route := .fourDimensionalDynamics, expectedRoutes := [.causalProperTimeGeometry] },
   { route := .pointChargeElectrodynamics, expectedRoutes := [.causalProperTimeGeometry] },
   { route := .qualifiedGravityProposal, expectedRoutes := [.pointChargeElectrodynamics] },
   { route := .closingInterpretation, expectedRoutes := [] },
   { route := .completePaper, expectedRoutes := [.finiteCInvariance, .michelsonEvidence, .worldLineKinematics, .causalProperTimeGeometry, .fourDimensionalDynamics, .pointChargeElectrodynamics, .qualifiedGravityProposal, .closingInterpretation] }]

inductive BoundaryId where
  | namedFiniteCGroupNotPrintedQuadraticFormula
  | michelsonNullResultNotWorldPostulate
  | covarianceNotPhysicalFrameIdentification
  | worldPostulateNotForceLaw
  | relativeElectromagneticSplitNotAbsentField
  | approximateKeplerAgreementNotUniversalGravity
  | positiveLightSpeedNotSubluminalBoost
  | subluminalBoostNotHyperbolicNormalization
  | hyperbolicNormalizationNotSpatialCoordinate
  | transformedSpatialCoordinateNotTransformedTime
  | preservedQuadraticValueNotUpperSheet
  | preservedTimelikePointNotPreservedLightRay
  | invariantLightRayNotRodContraction
  | oneRodContractionNotReciprocalContraction
  | timelikeIntervalNotProperTimeValue
  | properTimeNotFourVelocityComponents
  | normalizedFourVelocityNotOrthogonalAcceleration
  | futureNullIntervalNotTimelikeInterval
  | spacelikeIntervalNotReversingFrame
  | oneFrameFutureNotSecondFrameFuture
  | positiveMassNotTemporalFourMomentum
  | temporalMomentumNotSpatialMomentum
  | fourMomentumNotTemporalFourForce
  | temporalFourForceNotOrthogonalSpatialForce
  | nullRetardationNotUniqueIntersection
  | uniqueIntersectionNotChargePotential
  | chargePotentialNotTwoChargeProduct
  | electricChargeProductNotGravityMassProduct
  | testedGravityApproximationNotUntestedCase
deriving DecidableEq, Repr

open OriginalFiniteBoostReadout
open OriginalConeProperTimeReadout
open OriginalFourForceRetardedChargeReadout

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedFiniteCGroupNotPrintedQuadraticFormula =>
      PaperFidelity.Separates
        (0 < namedFiniteCGroupWithoutPrintedFormula.finiteCValue ∧ namedFiniteCGroupWithoutPrintedFormula.PreservesSelectedQuadraticValue)
        (SpacetimeContext.FiniteCUpperHyperboloidFormulaAt namedFiniteCGroupWithoutPrintedFormula.finiteCValue namedFiniteCGroupWithoutPrintedFormula.firstXValue namedFiniteCGroupWithoutPrintedFormula.firstYValue namedFiniteCGroupWithoutPrintedFormula.firstZValue namedFiniteCGroupWithoutPrintedFormula.firstTValue)
  | .michelsonNullResultNotWorldPostulate =>
      PaperFidelity.Separates
        nullResultWithoutWorldPostulate.HasMichelsonNullResult
        nullResultWithoutWorldPostulate.HasWorldPostulateSpeedBound
  | .covarianceNotPhysicalFrameIdentification =>
      PaperFidelity.Separates
        covarianceWithoutPhysicalIdentification.HasCovariantLawForm
        covarianceWithoutPhysicalIdentification.RepresentsSamePhysicalSituation
  | .worldPostulateNotForceLaw =>
      PaperFidelity.Separates
        geometryWithoutDynamics.HasTimelikeMaterialWorldline
        geometryWithoutDynamics.HasPointMassForceLaw
  | .relativeElectromagneticSplitNotAbsentField =>
      PaperFidelity.Separates
        relativeSplitWithNonzeroField.HasFrameRelativeElectricMagneticSplit
        relativeSplitWithNonzeroField.HasAbsentElectromagneticField
  | .approximateKeplerAgreementNotUniversalGravity =>
      PaperFidelity.Separates
        qualifiedGravityProposalOnly.HasApproximateKeplerAgreement
        qualifiedGravityProposalOnly.HasUniversalGravityAgreement
  | .positiveLightSpeedNotSubluminalBoost =>
      PaperFidelity.Separates
        (0 < positiveLightSpeedWithSuperluminalBoost.lightSpeedValue)
        (positiveLightSpeedWithSuperluminalBoost.dimensionlessBoostValue < 1)
  | .subluminalBoostNotHyperbolicNormalization =>
      PaperFidelity.Separates
        (subluminalBoostWithWrongNormalization.dimensionlessBoostValue < 1)
        (subluminalBoostWithWrongNormalization.boostFactorValue ^ 2 *
          (1 - subluminalBoostWithWrongNormalization.dimensionlessBoostValue ^ 2) = 1)
  | .hyperbolicNormalizationNotSpatialCoordinate =>
      PaperFidelity.Separates
        (normalizedBoostWithWrongSpatialImage.boostFactorValue ^ 2 *
          (1 - normalizedBoostWithWrongSpatialImage.dimensionlessBoostValue ^ 2) = 1)
        (normalizedBoostWithWrongSpatialImage.transformedXValue =
          normalizedBoostWithWrongSpatialImage.boostFactorValue *
            (normalizedBoostWithWrongSpatialImage.originalXValue -
              normalizedBoostWithWrongSpatialImage.dimensionlessBoostValue *
                normalizedBoostWithWrongSpatialImage.lightSpeedValue *
                  normalizedBoostWithWrongSpatialImage.originalTimeValue))
  | .transformedSpatialCoordinateNotTransformedTime =>
      PaperFidelity.Separates
        (correctSpatialImageWithWrongTimeImage.transformedXValue =
          correctSpatialImageWithWrongTimeImage.boostFactorValue *
            (correctSpatialImageWithWrongTimeImage.originalXValue -
              correctSpatialImageWithWrongTimeImage.dimensionlessBoostValue *
                correctSpatialImageWithWrongTimeImage.lightSpeedValue *
                  correctSpatialImageWithWrongTimeImage.originalTimeValue))
        (correctSpatialImageWithWrongTimeImage.transformedTimeValue =
          correctSpatialImageWithWrongTimeImage.boostFactorValue *
            (correctSpatialImageWithWrongTimeImage.originalTimeValue -
              correctSpatialImageWithWrongTimeImage.dimensionlessBoostValue *
                correctSpatialImageWithWrongTimeImage.originalXValue /
                  correctSpatialImageWithWrongTimeImage.lightSpeedValue))
  | .preservedQuadraticValueNotUpperSheet =>
      PaperFidelity.Separates
        (preservedHyperboloidOnLowerSheet.lightSpeedValue ^ 2 *
          preservedHyperboloidOnLowerSheet.transformedTimeValue ^ 2 -
            preservedHyperboloidOnLowerSheet.transformedXValue ^ 2 = 1)
        (0 < preservedHyperboloidOnLowerSheet.transformedTimeValue)
  | .preservedTimelikePointNotPreservedLightRay =>
      PaperFidelity.Separates
        (preservedHyperboloidWithWrongLightImage.lightSpeedValue ^ 2 *
          preservedHyperboloidWithWrongLightImage.transformedTimeValue ^ 2 -
            preservedHyperboloidWithWrongLightImage.transformedXValue ^ 2 = 1)
        (preservedHyperboloidWithWrongLightImage.lightSpeedValue ^ 2 *
          preservedHyperboloidWithWrongLightImage.transformedLightTimeValue ^ 2 -
            preservedHyperboloidWithWrongLightImage.transformedLightXValue ^ 2 = 0)
  | .invariantLightRayNotRodContraction =>
      PaperFidelity.Separates
        (invariantLightRayWithoutRodContraction.lightSpeedValue ^ 2 *
          invariantLightRayWithoutRodContraction.transformedLightTimeValue ^ 2 -
            invariantLightRayWithoutRodContraction.transformedLightXValue ^ 2 = 0)
        (invariantLightRayWithoutRodContraction.firstContractedLengthValue *
          invariantLightRayWithoutRodContraction.boostFactorValue =
            invariantLightRayWithoutRodContraction.firstRestLengthValue)
  | .oneRodContractionNotReciprocalContraction =>
      PaperFidelity.Separates
        (firstContractedRodWithoutReciprocalSecondRod.firstContractedLengthValue *
          firstContractedRodWithoutReciprocalSecondRod.boostFactorValue =
            firstContractedRodWithoutReciprocalSecondRod.firstRestLengthValue)
        (firstContractedRodWithoutReciprocalSecondRod.secondContractedLengthValue *
          firstContractedRodWithoutReciprocalSecondRod.boostFactorValue =
            firstContractedRodWithoutReciprocalSecondRod.secondRestLengthValue)
  | .timelikeIntervalNotProperTimeValue =>
      PaperFidelity.Separates
        (0 < timelikeSeparationWithWrongProperTime.lightSpeedValue ^ 2 *
          timelikeSeparationWithWrongProperTime.timelikeTimeSeparationValue ^ 2 -
            timelikeSeparationWithWrongProperTime.timelikeSpaceSeparationValue ^ 2)
        (timelikeSeparationWithWrongProperTime.properTimeValue ^ 2 =
          timelikeSeparationWithWrongProperTime.timelikeTimeSeparationValue ^ 2 -
            timelikeSeparationWithWrongProperTime.timelikeSpaceSeparationValue ^ 2 /
              timelikeSeparationWithWrongProperTime.lightSpeedValue ^ 2)
  | .properTimeNotFourVelocityComponents =>
      PaperFidelity.Separates
        (properTimeWithWrongFourVelocity.properTimeValue ^ 2 =
          properTimeWithWrongFourVelocity.timelikeTimeSeparationValue ^ 2 -
            properTimeWithWrongFourVelocity.timelikeSpaceSeparationValue ^ 2 /
              properTimeWithWrongFourVelocity.lightSpeedValue ^ 2)
        (properTimeWithWrongFourVelocity.fourVelocityTimeValue =
          properTimeWithWrongFourVelocity.timelikeTimeSeparationValue /
            properTimeWithWrongFourVelocity.properTimeValue)
  | .normalizedFourVelocityNotOrthogonalAcceleration =>
      PaperFidelity.Separates
        (normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2 *
          normalizedVelocityWithNonorthogonalAcceleration.fourVelocityTimeValue ^ 2 -
            normalizedVelocityWithNonorthogonalAcceleration.fourVelocitySpaceValue ^ 2 =
              normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2)
        (normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2 *
            normalizedVelocityWithNonorthogonalAcceleration.fourVelocityTimeValue *
              normalizedVelocityWithNonorthogonalAcceleration.fourAccelerationTimeValue -
          normalizedVelocityWithNonorthogonalAcceleration.fourVelocitySpaceValue *
            normalizedVelocityWithNonorthogonalAcceleration.fourAccelerationSpaceValue = 0)
  | .futureNullIntervalNotTimelikeInterval =>
      PaperFidelity.Separates
        (physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.lightSpeedValue ^ 2 *
          physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightTimeValue ^ 2 -
            physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightSpaceValue ^ 2 = 0)
        (0 < physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.lightSpeedValue ^ 2 *
          physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightTimeValue ^ 2 -
            physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightSpaceValue ^ 2)
  | .spacelikeIntervalNotReversingFrame =>
      PaperFidelity.Separates
        (spacelikeIntervalWithoutReversedFrameOrder.lightSpeedValue ^ 2 *
          spacelikeIntervalWithoutReversedFrameOrder.spacelikeTimeFirstFrameValue ^ 2 -
            spacelikeIntervalWithoutReversedFrameOrder.spacelikeSpaceValue ^ 2 < 0)
        (spacelikeIntervalWithoutReversedFrameOrder.spacelikeTimeSecondFrameValue < 0)
  | .oneFrameFutureNotSecondFrameFuture =>
      PaperFidelity.Separates
        (0 < futureEventWithPastSecondFrameLabel.futureTimeFirstFrameValue)
        (0 < futureEventWithPastSecondFrameLabel.futureTimeSecondFrameValue)
  | .positiveMassNotTemporalFourMomentum =>
      PaperFidelity.Separates
        (0 < positiveMassWithWrongTemporalMomentum.mechanicalMassValue)
        (positiveMassWithWrongTemporalMomentum.fourMomentumTimeValue =
          positiveMassWithWrongTemporalMomentum.mechanicalMassValue *
            positiveMassWithWrongTemporalMomentum.fourVelocityTimeValue)
  | .temporalMomentumNotSpatialMomentum =>
      PaperFidelity.Separates
        (temporalMomentumWithWrongSpatialMomentum.fourMomentumTimeValue =
          temporalMomentumWithWrongSpatialMomentum.mechanicalMassValue *
            temporalMomentumWithWrongSpatialMomentum.fourVelocityTimeValue)
        (temporalMomentumWithWrongSpatialMomentum.fourMomentumSpaceValue =
          temporalMomentumWithWrongSpatialMomentum.mechanicalMassValue *
            temporalMomentumWithWrongSpatialMomentum.fourVelocitySpaceValue)
  | .fourMomentumNotTemporalFourForce =>
      PaperFidelity.Separates
        (fourMomentumWithWrongTemporalForce.fourMomentumTimeValue =
          fourMomentumWithWrongTemporalForce.mechanicalMassValue *
            fourMomentumWithWrongTemporalForce.fourVelocityTimeValue)
        (fourMomentumWithWrongTemporalForce.fourForceTimeValue =
          fourMomentumWithWrongTemporalForce.mechanicalMassValue *
            fourMomentumWithWrongTemporalForce.fourAccelerationTimeValue)
  | .temporalFourForceNotOrthogonalSpatialForce =>
      PaperFidelity.Separates
        (temporalFourForceWithNonorthogonalSpatialForce.fourForceTimeValue =
          temporalFourForceWithNonorthogonalSpatialForce.mechanicalMassValue *
            temporalFourForceWithNonorthogonalSpatialForce.fourAccelerationTimeValue)
        (temporalFourForceWithNonorthogonalSpatialForce.lightSpeedValue ^ 2 *
            temporalFourForceWithNonorthogonalSpatialForce.fourVelocityTimeValue *
              temporalFourForceWithNonorthogonalSpatialForce.fourForceTimeValue -
          temporalFourForceWithNonorthogonalSpatialForce.fourVelocitySpaceValue *
            temporalFourForceWithNonorthogonalSpatialForce.fourForceSpaceValue = 0)
  | .nullRetardationNotUniqueIntersection =>
      PaperFidelity.Separates
        (nullRetardationWithTwoIntersections.lightSpeedValue ^ 2 *
          nullRetardationWithTwoIntersections.retardedTimeSeparationValue ^ 2 -
            nullRetardationWithTwoIntersections.retardedXSeparationValue ^ 2 -
              nullRetardationWithTwoIntersections.retardedYSeparationValue ^ 2 = 0)
        (nullRetardationWithTwoIntersections.retardedIntersectionCountValue = 1)
  | .uniqueIntersectionNotChargePotential =>
      PaperFidelity.Separates
        (uniqueRetardedIntersectionWithWrongPotential.retardedIntersectionCountValue = 1)
        (uniqueRetardedIntersectionWithWrongPotential.scalarPotentialValue =
          uniqueRetardedIntersectionWithWrongPotential.sourceChargeValue /
            uniqueRetardedIntersectionWithWrongPotential.selectedDistanceValue)
  | .chargePotentialNotTwoChargeProduct =>
      PaperFidelity.Separates
        (scalarPotentialWithWrongChargeProduct.scalarPotentialValue =
          scalarPotentialWithWrongChargeProduct.sourceChargeValue /
            scalarPotentialWithWrongChargeProduct.selectedDistanceValue)
        (scalarPotentialWithWrongChargeProduct.chargeProductValue =
          scalarPotentialWithWrongChargeProduct.sourceChargeValue *
            scalarPotentialWithWrongChargeProduct.testChargeValue)
  | .electricChargeProductNotGravityMassProduct =>
      PaperFidelity.Separates
        (physicalFourForceAndThreeFourFiveRetardedCharge.chargeProductValue =
          physicalFourForceAndThreeFourFiveRetardedCharge.sourceChargeValue *
            physicalFourForceAndThreeFourFiveRetardedCharge.testChargeValue)
        (physicalFourForceAndThreeFourFiveRetardedCharge.chargeProductValue =
          physicalFourForceAndThreeFourFiveRetardedCharge.massProductValue)
  | .testedGravityApproximationNotUntestedCase =>
      PaperFidelity.Separates
        (physicalFourForceAndThreeFourFiveRetardedCharge.testedGravityResidualValue = 0)
        (physicalFourForceAndThreeFourFiveRetardedCharge.untestedGravityResidualValue = 0)

set_option maxRecDepth 1100000 in
set_option maxHeartbeats 850000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedFiniteCGroupNotPrintedQuadraticFormula =>
      have witness := named_finite_c_group_preservation_does_not_supply_the_printed_formula
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | michelsonNullResultNotWorldPostulate =>
      exact michelson_null_result_does_not_deduce_the_world_postulate
  | covarianceNotPhysicalFrameIdentification =>
      exact covariance_alone_does_not_identify_frames_physically
  | worldPostulateNotForceLaw =>
      exact the_world_postulate_does_not_supply_a_force_law
  | relativeElectromagneticSplitNotAbsentField =>
      exact a_frame_relative_electric_magnetic_split_does_not_remove_the_field
  | approximateKeplerAgreementNotUniversalGravity =>
      exact approximate_kepler_agreement_does_not_establish_universal_gravity
  | positiveLightSpeedNotSubluminalBoost =>
      exact a_positive_light_speed_does_not_make_a_selected_boost_subluminal
  | subluminalBoostNotHyperbolicNormalization =>
      exact a_subluminal_boost_does_not_fix_its_hyperbolic_normalization
  | hyperbolicNormalizationNotSpatialCoordinate =>
      exact hyperbolic_normalization_does_not_supply_the_transformed_spatial_coordinate
  | transformedSpatialCoordinateNotTransformedTime =>
      exact the_transformed_spatial_coordinate_does_not_fix_transformed_time
  | preservedQuadraticValueNotUpperSheet =>
      exact preserving_the_quadratic_value_does_not_select_the_upper_hyperboloid_sheet
  | preservedTimelikePointNotPreservedLightRay =>
      exact preserving_one_timelike_hyperboloid_point_does_not_preserve_a_selected_light_ray
  | invariantLightRayNotRodContraction =>
      exact invariant_light_propagation_does_not_supply_the_selected_rod_contraction
  | oneRodContractionNotReciprocalContraction =>
      exact one_contracted_rod_does_not_supply_the_reciprocal_contraction
  | timelikeIntervalNotProperTimeValue =>
      exact a_timelike_interval_does_not_fix_an_unrelated_proper_time_value
  | properTimeNotFourVelocityComponents =>
      exact the_proper_time_value_does_not_fix_the_four_velocity_components
  | normalizedFourVelocityNotOrthogonalAcceleration =>
      exact normalized_four_velocity_does_not_make_an_independent_acceleration_orthogonal
  | futureNullIntervalNotTimelikeInterval =>
      exact a_future_null_interval_is_not_a_timelike_interval
  | spacelikeIntervalNotReversingFrame =>
      exact a_spacelike_interval_does_not_by_itself_supply_a_reversing_frame
  | oneFrameFutureNotSecondFrameFuture =>
      exact future_order_in_one_frame_does_not_validate_an_unconstrained_second_frame
  | positiveMassNotTemporalFourMomentum =>
      exact positive_mechanical_mass_does_not_fix_temporal_four_momentum
  | temporalMomentumNotSpatialMomentum =>
      exact temporal_four_momentum_does_not_fix_spatial_four_momentum
  | fourMomentumNotTemporalFourForce =>
      exact four_momentum_does_not_supply_the_temporal_four_force
  | temporalFourForceNotOrthogonalSpatialForce =>
      exact the_temporal_four_force_does_not_make_an_independent_force_orthogonal
  | nullRetardationNotUniqueIntersection =>
      exact a_null_retarded_separation_does_not_prove_unique_source_intersection
  | uniqueIntersectionNotChargePotential =>
      exact a_unique_retarded_intersection_does_not_fix_the_charge_over_distance_potential
  | chargePotentialNotTwoChargeProduct =>
      exact the_source_charge_potential_does_not_fix_the_two_charge_product
  | electricChargeProductNotGravityMassProduct =>
      exact the_electric_charge_product_is_not_the_proposed_mass_product
  | testedGravityApproximationNotUntestedCase =>
      exact one_successful_gravity_approximation_does_not_control_an_untested_case

theorem fidelity_certificate
    {T : MinkowskiTypes}
    (context : SemanticContext T)
    (finiteCInvariance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteCInvariance)
    (michelsonEvidence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .michelsonEvidence)
    (worldLineKinematics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .worldLineKinematics)
    (causalProperTimeGeometry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalProperTimeGeometry)
    (fourDimensionalDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalDynamics)
    (pointChargeElectrodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pointChargeElectrodynamics)
    (qualifiedGravityProposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedGravityProposal)
    (closingInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .closingInterpretation)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finiteCInvariance => exact finiteCInvariance
  | michelsonEvidence => exact michelsonEvidence
  | worldLineKinematics => exact worldLineKinematics
  | causalProperTimeGeometry => exact causalProperTimeGeometry
  | fourDimensionalDynamics => exact fourDimensionalDynamics
  | pointChargeElectrodynamics => exact pointChargeElectrodynamics
  | qualifiedGravityProposal => exact qualifiedGravityProposal
  | closingInterpretation => exact closingInterpretation
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.Minkowski1908
