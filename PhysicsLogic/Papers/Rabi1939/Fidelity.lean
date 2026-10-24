import PhysicsLogic.Papers.Rabi1939.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Rabi's 1939 Molecular-Beam Resonance

The independently reviewed ledgers distinguish the printed Larmor and driven
transition formulas, transition normalization derived from the detuning
envelope and squared sine, opposite signed moments indistinguishable to the
pure oscillating field, direction-selective rotating fields, refocusing and
detector readout, calibrated
isotope observation, nuclear moment assignment, absolute-versus-relative
precision, unresolved line shape, and qualified comparison with hyperfine
theory.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rabi1939

open PhysicsLogic.Logic
open PhysicsLogic.Framework
open scoped BigOperators

namespace Fidelity

def printedResonanceDynamicsFormulaDependencySteps : List StepId :=
  [.retainResonanceFormula, .stateDynamicsSetup,
    .supplyDynamicsCalculation]

def derivedNormalizedTransitionProbabilityDependencySteps : List StepId :=
  [.deriveNormalizedTransitionProbability, .retainResonanceFormula,
    .stateDynamicsSetup, .supplyDynamicsCalculation]

def derivedOscillatingSignedMomentAmbiguityDependencySteps : List StepId :=
  [.deriveOscillatingSignedMomentAmbiguity, .retainResonanceFormula,
    .stateDynamicsSetup, .supplyDynamicsCalculation]

def drivenResonanceTransitionDependencySteps : List StepId :=
  [.deriveDynamicsResult, .stateDynamicsSetup,
    .supplyDynamicsCalculation]

def beamRefocusingReadoutDependencySteps : List StepId :=
  [.deriveReadoutResult, .stateReadoutSetup, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation,
    .supplyReadoutCalculation, .deriveMolecularBeamReduction,
    .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation]

def molecularForceReductionDependencySteps : List StepId :=
  [.deriveMolecularBeamReduction, .stateReadoutSetup, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation, .supplyReadoutCalculation,
    .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation]

def calibratedBeamObservationDependencySteps : List StepId :=
  [.deriveObservationResult, .stateObservationSetup,
    .deriveReadoutResult, .stateReadoutSetup, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation,
    .supplyReadoutCalculation, .deriveMolecularBeamReduction,
    .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
    .supplyObservationCalculation]

def printedNuclearMomentFormulaDependencySteps : List StepId :=
  [.retainNuclearMomentFormula, .stateMomentSetup,
    .deriveObservationResult, .stateObservationSetup,
    .deriveReadoutResult, .stateReadoutSetup, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation,
    .supplyReadoutCalculation, .deriveMolecularBeamReduction,
    .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation, .supplyObservationCalculation,
    .supplyMomentCalculation]

def physicalIsotopeMomentInferenceDependencySteps : List StepId :=
  [.deriveMomentResult, .stateMomentSetup, .deriveObservationResult,
    .stateObservationSetup, .deriveReadoutResult, .stateReadoutSetup,
    .deriveDynamicsResult, .stateDynamicsSetup,
    .supplyDynamicsCalculation, .supplyReadoutCalculation,
    .deriveMolecularBeamReduction, .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
    .supplyObservationCalculation, .supplyMomentCalculation]

def molecularHighFieldPrecisionDependencySteps : List StepId :=
  [.deriveMolecularMomentPrecision, .stateMolecularHighFieldSetup,
    .supplyMolecularInteractionCalculation]

def qualifiedPrecisionAndMethodScopeDependencySteps : List StepId :=
  [.derivePrecisionResult, .deriveMomentResult, .stateMomentSetup,
    .deriveObservationResult, .stateObservationSetup,
    .deriveReadoutResult, .stateReadoutSetup, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation,
    .supplyReadoutCalculation, .deriveMolecularBeamReduction,
    .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation, .supplyObservationCalculation,
    .supplyMomentCalculation, .statePrecisionAssessment,
    .stateReportedPrecision, .stateTentativeShiftAssessment,
    .stateLineShapeScope, .stateMethodScope, .deriveMolecularMomentPrecision,
    .stateMolecularHighFieldSetup, .supplyMolecularInteractionCalculation]

def openHyperfineComparisonDependencySteps : List StepId :=
  [.deriveDiscussionResult, .derivePrecisionResult, .deriveMomentResult,
    .stateMomentSetup, .deriveObservationResult,
    .stateObservationSetup, .deriveReadoutResult, .stateReadoutSetup,
    .deriveDynamicsResult, .stateDynamicsSetup,
    .supplyDynamicsCalculation, .supplyReadoutCalculation,
    .deriveMolecularBeamReduction, .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
    .supplyObservationCalculation, .supplyMomentCalculation,
    .statePrecisionAssessment, .stateReportedPrecision, .stateTentativeShiftAssessment,
    .stateLineShapeScope, .stateMethodScope,
    .deriveMolecularMomentPrecision, .stateMolecularHighFieldSetup,
    .supplyMolecularInteractionCalculation,
    .stateDirectComparison, .stateAlternativeInterpretation,
    .stateUnresolvedComparison, .stateModelComparison]

def completeQualifiedSpectroscopyDependencySteps : List StepId :=
  [.composeCompleteConclusion, .deriveDynamicsResult,
    .stateDynamicsSetup, .supplyDynamicsCalculation,
    .deriveReadoutResult, .stateReadoutSetup, .supplyReadoutCalculation,
    .deriveMolecularBeamReduction, .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
    .deriveObservationResult, .stateObservationSetup,
    .supplyObservationCalculation, .deriveMomentResult,
    .stateMomentSetup, .supplyMomentCalculation,
    .deriveRepresentationResult, .stateRepresentationSetup,
    .derivePrecisionResult, .statePrecisionAssessment,
    .stateReportedPrecision, .stateTentativeShiftAssessment,
    .stateLineShapeScope, .stateMethodScope, .deriveMolecularMomentPrecision,
    .stateMolecularHighFieldSetup, .supplyMolecularInteractionCalculation, .deriveDiscussionResult,
    .stateDirectComparison, .stateAlternativeInterpretation,
    .stateUnresolvedComparison, .stateModelComparison]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dynamicsFormula,
     expectedSteps := printedResonanceDynamicsFormulaDependencySteps },
   { claim := .dynamicsProbability,
     expectedSteps := derivedNormalizedTransitionProbabilityDependencySteps },
   { claim := .dynamicsSignAmbiguity,
     expectedSteps := derivedOscillatingSignedMomentAmbiguityDependencySteps },
   { claim := .dynamicsResult,
     expectedSteps := drivenResonanceTransitionDependencySteps },
   { claim := .readoutResult,
     expectedSteps := beamRefocusingReadoutDependencySteps },
   { claim := .forceReduction,
     expectedSteps := molecularForceReductionDependencySteps },
   { claim := .observationResult,
     expectedSteps := calibratedBeamObservationDependencySteps },
   { claim := .momentFormula,
     expectedSteps := printedNuclearMomentFormulaDependencySteps },
   { claim := .momentResult,
     expectedSteps := physicalIsotopeMomentInferenceDependencySteps },
   { claim := .molecularPrecision,
     expectedSteps := molecularHighFieldPrecisionDependencySteps },
   { claim := .precisionResult,
     expectedSteps := qualifiedPrecisionAndMethodScopeDependencySteps },
   { claim := .discussionResult,
     expectedSteps := openHyperfineComparisonDependencySteps },
   { claim := .completeConclusion,
     expectedSteps := completeQualifiedSpectroscopyDependencySteps },
   { claim := .representationResult,
     expectedSteps :=
       [.deriveRepresentationResult, .stateRepresentationSetup, .deriveMomentResult,
        .stateMomentSetup, .deriveObservationResult, .stateObservationSetup,
        .deriveReadoutResult, .stateReadoutSetup, .deriveDynamicsResult,
        .stateDynamicsSetup, .supplyDynamicsCalculation, .supplyReadoutCalculation,
        .deriveMolecularBeamReduction, .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
        .supplyObservationCalculation, .supplyMomentCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dynamicsFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .dynamicsProbability,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .dynamicsSignAmbiguity,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .dynamicsResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .readoutResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .forceReduction,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .observationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .momentFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .momentResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .molecularPrecision,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .precisionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .controlledApproximation, .authorExpectation, .openObligation] },
   { claim := .discussionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .controlledApproximation, .authorExpectation, .openObligation,
         .interpretiveInference] },
   { claim := .completeConclusion,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .physicalPrinciple,
         .deferredCalculation, .controlledApproximation,
         .authorExpectation, .openObligation, .interpretiveInference] },
   { claim := .representationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .resonantTransitionDynamics, expectedRoutes := [] },
   { route := .beamRefocusingReadout,
     expectedRoutes := [.resonantTransitionDynamics] },
   { route := .calibratedObservation,
     expectedRoutes := [.beamRefocusingReadout] },
   { route := .isotopeMomentInference,
     expectedRoutes := [.calibratedObservation] },
   { route := .precisionAndMethodScope,
     expectedRoutes := [.isotopeMomentInference] },
   { route := .qualifiedDiscussion,
     expectedRoutes := [.precisionAndMethodScope] }]

inductive BoundaryId where
  | exactNuclearFrequencyNotNuclearForce
  | matchedEndpointNotSameSelectedInitialRay
  | zeroMeanSpectatorNotMeanApertureAcceptance
  | nuclearMarginalNotControlledNuclearReorientation
  | matchedSpectatorNotPreparedTransmission
  | forceErrorBudgetNotApertureDecisionWithoutMargin
  | electronicFirstOrderNeutralityNotNoOtherCouplings
  | smallMolecularMomentErrorNotPulseAgreement
  | selectedHighFieldPrecisionNotArbitraryValidFieldPrecision
  | majoranaReconstructionNotLiteral1939Definedness
  | majoranaReconstructionNotLiteral1937Transition
  | polynomialFullReversalNotTotalizedTangent
  | auxiliaryProbabilityNotMultipletDetectorLoss
  | multipletReorientationNotApertureRejection
  | multipletLossNotPairIdentification
  | gyromagneticMatchNotEqualMagneticMoment
  | multipletMeanLossNotEveryAccurateReading
  | multipletObservedDropNotResolvedReorientation
  | meanSignalLossNotEveryAdmissibleObservation
  | unresolvedObservedLossNotNonzeroTransition
  | equalGradientsNotMatchedRefocusing
  | changedProjectionNotApertureRejection
  | positiveProbabilityNotDetectorLoss
  | unpopulatedResolvableTransitionNotResponsiveBeam
  | baselineVelocityLawNotPerfectTransmission
  | baselineVelocityLawNotDrivenVelocityLaw
  | signalDropNotTransitionWithoutBackgroundControl
  | equalSeparateWeakeningNotMatchedGeometry
  | coherentWeakFieldProbabilityNotExactLaboratoryEvolution
  | exactCorotatingHistoryNotFullOscillatingHistory
  | weakDetuningNotReciprocalRatioAgreement
  | namedResonanceOutputsNotPrintedLarmorFormula
  | namedResonanceOutputsNotPrintedTransitionFormula
  | positiveFieldsNotAdmissibleTransitionProbability
  | boundedTransitionNotNormalizedOutcomeComplement
  | negativeSignedMomentNotNegativeMeasuredMagnitude
  | positiveMagnitudeNotZeroSignedMoment
  | pureOscillatingDataNotPositiveSignedMoment
  | pureOscillatingDataNotNegativeSignedMoment
  | singleRotatingSenseNotBothMomentSigns
  | positiveSignedMomentNotNegativeSenseSelection
  | negativeSignedMomentNotPositiveSenseSelection
  | namedNuclearMomentNotPrintedFormulaPackage
  | controlledDriveNotTransitionCalculation
  | calculatedResponseNotTransitionRepresentation
  | establishedTransitionNotPhysicalDetectorReadout
  | detectorReadoutNotResonanceLocation
  | locatedResonanceNotSpectroscopicQuantity
  | commonCalibrationNotExactAbsoluteMoment
  | internalRatioNotAbsoluteStandardControl
  | boundedScaleErrorsNotCommonScaleCancellation
  | symmetricNarrowLineNotSmallDisplacement
deriving DecidableEq, Repr

open ResonanceFormulaReadout.Countermodels
open BeamRefocusing.Countermodels
open MagneticSublevels
open MultipletBeam.Countermodels
open MolecularRegime MolecularRegime.PulseDiagnostic

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .symmetricNarrowLineNotSmallDisplacement =>
      PaperFidelity.Separates
        LineMinimumProfile.displaced.SymmetricOnePercentDipAt
        (abs LineMinimumProfile.displaced.center <= 3 / 1000)
  | .commonCalibrationNotExactAbsoluteMoment =>
      PaperFidelity.Separates
        (FieldCalibration.Countermodels.sourceScaleOffset.Reports (13 / 4) (41 / 50) ∧
          FieldCalibration.Countermodels.sourceScaleOffset.CommonScaleAt ∧
          FieldCalibration.Countermodels.sourceScaleOffset.HalfPercentScaleBoundAt)
        (FieldCalibration.Countermodels.sourceScaleOffset.firstActual = 13 / 4)
  | .internalRatioNotAbsoluteStandardControl =>
      PaperFidelity.Separates
        (FieldCalibration.Countermodels.unconstrainedCommonScale.Reports (13 / 4) (41 / 50) ∧
          FieldCalibration.Countermodels.unconstrainedCommonScale.CommonScaleAt ∧
          FieldCalibration.Countermodels.unconstrainedCommonScale.firstEstimate /
              FieldCalibration.Countermodels.unconstrainedCommonScale.secondEstimate =
            FieldCalibration.Countermodels.unconstrainedCommonScale.firstActual /
              FieldCalibration.Countermodels.unconstrainedCommonScale.secondActual)
        FieldCalibration.Countermodels.unconstrainedCommonScale.HalfPercentScaleBoundAt
  | .boundedScaleErrorsNotCommonScaleCancellation =>
      PaperFidelity.Separates
        (FieldCalibration.Countermodels.unequalScaleOffsets.Reports (13 / 4) (41 / 50) ∧
          FieldCalibration.Countermodels.unequalScaleOffsets.HalfPercentScaleBoundAt)
        (FieldCalibration.Countermodels.unequalScaleOffsets.firstEstimate /
            FieldCalibration.Countermodels.unequalScaleOffsets.secondEstimate =
          FieldCalibration.Countermodels.unequalScaleOffsets.firstActual /
            FieldCalibration.Countermodels.unequalScaleOffsets.secondActual)
  | .exactNuclearFrequencyNotNuclearForce =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.spectrum.PhysicalAt 1000 ∧
          MolecularForce.Countermodels.spectrum.UniformInteractionGapBoundAt 1000 0 ∧
          (∀ branch spectator, MolecularForce.Countermodels.spectrum.gapFrequency 1000 branch spectator =
            MolecularForce.Countermodels.withoutSpectator.gapFrequency 1000 branch spectator) ∧
          MolecularForce.EnergySlopeAt MolecularForce.Countermodels.spectrum 1000 1 0
            (MolecularForce.Countermodels.totalProjection 1 0))
        (MolecularForce.Countermodels.totalProjection 1 0 = MolecularForce.Countermodels.nuclearProjection 1)
  | .matchedEndpointNotSameSelectedInitialRay =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.matchedApparatus.PhysicalAt ∧
          MolecularForce.Countermodels.matchedApparatus.MatchedGradientGeometryAt ∧
          (MolecularForce.Countermodels.matchedApparatus.atDetector
            (MolecularForce.Countermodels.moleculeRay 1 1 0 0)).position =
          (MolecularForce.Countermodels.matchedApparatus.atDetector
            (MolecularForce.Countermodels.nuclearOnlyRay 1 1)).position)
        (MolecularForce.Countermodels.matchedApparatus.collimatedInitialSlope
            (MolecularForce.Countermodels.moleculeRay 1 1 0 0) =
          MolecularForce.Countermodels.matchedApparatus.collimatedInitialSlope
            (MolecularForce.Countermodels.nuclearOnlyRay 1 1))
  | .zeroMeanSpectatorNotMeanApertureAcceptance =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.mismatchedApparatus.PhysicalAt ∧
          (∀ spectator, 0 < MolecularForce.Countermodels.spectatorWeight spectator) ∧
          (∑ spectator, MolecularForce.Countermodels.spectatorWeight spectator) = 1 ∧
          (∑ spectator, MolecularForce.Countermodels.spectatorWeight spectator *
            MolecularForce.Countermodels.spectatorProjection spectator) = 0)
        ((∑ spectator, MolecularForce.Countermodels.spectatorWeight spectator *
            MolecularForce.Countermodels.mismatchedApparatus.acceptance
              (MolecularForce.Countermodels.moleculeRay 1 1 spectator spectator)) =
          MolecularForce.Countermodels.mismatchedApparatus.acceptance
            (MolecularForce.Countermodels.nuclearOnlyRay 1 1))
  | .nuclearMarginalNotControlledNuclearReorientation =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.nuclearBeam.PhysicalAt ∧
          MolecularForce.Countermodels.nuclearBeam.ControlledDetectorAt ∧
          (MolecularForce.Countermodels.jointBeam true).SecularForceSetupAt ∧
          (MolecularForce.Countermodels.jointBeam true).ForceCalculationAt ∧
          (∀ speed, (MolecularForce.Countermodels.jointBeam true).NuclearMarginalCalculationAt speed) ∧
          MolecularForce.Countermodels.jointSpectatorPulse.conjTranspose *
            MolecularForce.Countermodels.jointSpectatorPulse = 1 ∧
          (∀ speed initial spectator outcome,
            ((MolecularForce.Countermodels.jointBeam true).jointTransition speed initial spectator outcome).toReal =
              Complex.normSq (MolecularForce.Countermodels.jointSpectatorPulse outcome (initial, spectator))) ∧
          (MolecularForce.Countermodels.jointBeam true).drivenSignal <
            (MolecularForce.Countermodels.jointBeam true).baselineSignal)
        (¬(∀ᵐ speed ∂MolecularForce.Countermodels.nuclearBeam.sourceMeasure,
          MolecularForce.Countermodels.nuclearBeam.PopulatedReorientationAbsentAt speed))
  | .matchedSpectatorNotPreparedTransmission =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.nuclearBeam.PhysicalAt ∧
          MolecularForce.Countermodels.directionFilteredBeam.SecularForceSetupAt ∧
          MolecularForce.Countermodels.directionFilteredBeam.ForceCalculationAt ∧
          MolecularForce.Countermodels.directionFilteredBeam.JointSpectatorControlAt 1 ∧
          MolecularForce.average (MolecularForce.Countermodels.directionFilteredBeam.spectatorPopulation 1 1)
            (MolecularForce.Countermodels.directionFilteredBeam.transmission 1 1) = 1 / 2)
        (MolecularForce.Countermodels.directionFilteredBeam.PreparedTransmissionCalculationAt 1)
  | .forceErrorBudgetNotApertureDecisionWithoutMargin =>
      PaperFidelity.Separates
        (MolecularForce.Countermodels.nuclearBeam.PhysicalAt ∧
          (MolecularForce.Countermodels.jointBeam true).SecularForceSetupAt ∧
          (MolecularForce.Countermodels.jointBeam true).ForceCalculationAt ∧
          |(MolecularForce.Countermodels.matchedApparatus.atDetector
              ((MolecularForce.Countermodels.jointBeam true).ray 1 1 0 (1, 1))).position -
            (MolecularForce.Countermodels.matchedApparatus.atDetector
              (MolecularForce.Countermodels.nuclearBeam.ray 1 1 1)).position| ≤
            2 * (MolecularForce.Countermodels.jointBeam true).detectorScale 1 ∧
          MolecularForce.Countermodels.matchedApparatus.acceptance
            (MolecularForce.Countermodels.nuclearBeam.ray 1 1 1) = 1)
        (MolecularForce.Countermodels.matchedApparatus.acceptance
            ((MolecularForce.Countermodels.jointBeam true).ray 1 1 0 (1, 1)) =
          MolecularForce.Countermodels.matchedApparatus.acceptance
            (MolecularForce.Countermodels.nuclearBeam.ray 1 1 1))
  | .electronicFirstOrderNeutralityNotNoOtherCouplings =>
      PaperFidelity.Separates mixedElectronicSector.FirstOrderNeutralAt
        (mixedElectronicSector.momentOperator * mixedElectronicSector.projector = 0)
  | .smallMolecularMomentErrorNotPulseAgreement =>
      PaperFidelity.Separates
        (∃ carrier : Real, shiftedSpectrum.PhysicalAt carrier ∧
          shiftedSpectrum.UniformInteractionGapBoundAt carrier (4 / (2 * Real.pi)) ∧
          |shiftedSpectrum.inferredMomentMagnitude carrier 0 () - shiftedSpectrum.actualMomentMagnitude| /
            shiftedSpectrum.actualMomentMagnitude < 1 / 1000 ∧
          CoherentTwoState.NonvacuousCoherentTransitionAt (pulseFromSpectrum unperturbedSpectrum carrier)
            CoherentTwoState.lowerState ((pulseFromSpectrum unperturbedSpectrum carrier).mulVec CoherentTwoState.lowerState) 1 ∧
          CoherentTwoState.NonvacuousCoherentTransitionAt (pulseFromSpectrum shiftedSpectrum carrier)
            CoherentTwoState.lowerState ((pulseFromSpectrum shiftedSpectrum carrier).mulVec CoherentTwoState.lowerState) (9 / 25))
        (∀ carrier : Real, shiftedSpectrum.PhysicalAt carrier ->
          shiftedSpectrum.UniformInteractionGapBoundAt carrier (4 / (2 * Real.pi)) ->
          |shiftedSpectrum.inferredMomentMagnitude carrier 0 () - shiftedSpectrum.actualMomentMagnitude| /
            shiftedSpectrum.actualMomentMagnitude < 1 / 1000 ->
          |CoherentTwoState.transitionProbability ((pulseFromSpectrum unperturbedSpectrum carrier).mulVec CoherentTwoState.lowerState) -
            CoherentTwoState.transitionProbability ((pulseFromSpectrum shiftedSpectrum carrier).mulVec CoherentTwoState.lowerState)| < 1 / 2)
  | .selectedHighFieldPrecisionNotArbitraryValidFieldPrecision =>
      PaperFidelity.Separates
        (RegimeCountermodels.boundedCase.EstablishedAt ∧
          RegimeCountermodels.boundedCase.UniformFieldFamilyCalculationAt)
        (∀ epsilon : Real, 0 < epsilon -> ∃ field,
          ({ RegimeCountermodels.boundedCase with field := field, relativeTolerance := epsilon } : HighFieldCase 1 Unit).EstablishedAt)
  | .majoranaReconstructionNotLiteral1939Definedness =>
      PaperFidelity.Separates
        (RotationNormalizedAt (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) ∧
          fromAuxiliaryProbability 3 (1 / 2) 0 0 = 1 / 8)
        (Rabi1939PrintedExpressionDefinedAt 3 (Real.sqrt (1 / 2)) 0 0)
  | .majoranaReconstructionNotLiteral1937Transition =>
      PaperFidelity.Separates
        (RotationNormalizedAt (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) ∧
          probability 1 (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 1 = 1 / 2)
        (rabi1937FiniteSupportPrintedProbability 1 (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 1 =
          probability 1 (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 1)
  | .polynomialFullReversalNotTotalizedTangent =>
      PaperFidelity.Separates
        (RotationNormalizedAt 0 1 ∧ probability 3 0 1 0 3 = 1)
        (majoranaTangentProbability 3 0 1 0 3 = probability 3 0 1 0 3)
  | .auxiliaryProbabilityNotMultipletDetectorLoss =>
      PaperFidelity.Separates
        ((beam 1 0).PhysicalAt ∧ (sourcePulse 1).EquationTwoWeakOscillatingTransitionAt ∧
          (beam 1 0).baselineSignal = 1 ∧ (beam 1 0).drivenSignal = 1 / 8)
        ((beam 1 0).baselineSignal - (beam 1 0).drivenSignal = (beam 1 0).auxiliaryProbability 1)
  | .multipletReorientationNotApertureRejection =>
      PaperFidelity.Separates
        ((beam 5 0).PhysicalAt ∧ (sourcePulse 5).EquationTwoWeakOscillatingTransitionAt ∧
          (beam 5 0).ControlledDetectorAt ∧ (beam 5 0).channelIntensity 0 3 = 1 / 8)
        ((beam 5 0).drivenSignal < (beam 5 0).baselineSignal)
  | .multipletLossNotPairIdentification =>
      PaperFidelity.Separates
        ((beam 1 0).PhysicalAt ∧ (beam 1 1).PhysicalAt ∧
          (beam 1 0).baselineSignal = (beam 1 1).baselineSignal ∧
            (beam 1 0).drivenSignal = (beam 1 1).drivenSignal ∧
              (beam 1 0).drivenSignal < (beam 1 0).baselineSignal ∧
                (beam 1 0).channelIntensity 0 3 = 1 / 8)
        (0 < (beam 1 1).channelIntensity 0 3)
  | .gyromagneticMatchNotEqualMagneticMoment =>
      PaperFidelity.Separates
        ((sourcePulse 1).EquationOneLarmorFrequencyAt ∧
          (sourcePulse 1).spinHalfReference.EquationOneLarmorFrequencyAt ∧
            (sourcePulse 1).spinHalfReference.angularMomentumMagnitude = 1 / 2 ∧
              (sourcePulse 1).spinHalfReference.magneticMoment = 1)
        ((sourcePulse 1).spinHalfReference.magneticMoment = (sourcePulse 1).magneticMoment)
  | .meanSignalLossNotEveryAdmissibleObservation =>
      PaperFidelity.Separates
        (partlyResolvedBeam.PhysicalAt ∧
          partlyResolvedBeam.drivenSignal < partlyResolvedBeam.baselineSignal ∧
          unresolvedMeanLossReading.AccurateFor partlyResolvedBeam)
        (unresolvedMeanLossReading.drivenReading < unresolvedMeanLossReading.baselineReading)
  | .multipletMeanLossNotEveryAccurateReading =>
      PaperFidelity.Separates
        ((beam 1 0).PhysicalAt ∧ (beam 1 0).ControlledDetectorAt ∧
          (beam 1 0).drivenSignal < (beam 1 0).baselineSignal ∧
          (beam 1 0).ObservationAccurateAt unresolvedMultipletMeanReading)
        (unresolvedMultipletMeanReading.drivenReading < unresolvedMultipletMeanReading.baselineReading)
  | .multipletObservedDropNotResolvedReorientation =>
      PaperFidelity.Separates
        (zeroPulseBeam.PhysicalAt ∧ zeroPulseBeam.ControlledDetectorAt ∧
          zeroPulseBeam.ObservationAccurateAt unresolvedMultipletObservedReading ∧
          unresolvedMultipletObservedReading.drivenReading < unresolvedMultipletObservedReading.baselineReading)
        (¬(∀ᵐ speed ∂zeroPulseBeam.sourceMeasure, zeroPulseBeam.PopulatedReorientationAbsentAt speed))
  | .unresolvedObservedLossNotNonzeroTransition =>
      PaperFidelity.Separates
        (controlledBeamWithoutTransitions.PhysicalAt ∧
          controlledBeamWithoutTransitions.ControlledDetectorAt ∧
          unresolvedObservedLossReading.AccurateFor controlledBeamWithoutTransitions ∧
          unresolvedObservedLossReading.drivenReading < unresolvedObservedLossReading.baselineReading)
        (¬(∀ᵐ packet ∂controlledBeamWithoutTransitions.sourceMeasure,
          controlledBeamWithoutTransitions.transitionProbability packet = 0))
  | .equalGradientsNotMatchedRefocusing =>
      PaperFidelity.Separates
        (equalGradients.PhysicalAt ∧ slowRay.PhysicalAt ∧
          equalGradients.firstGradientMagnitude = equalGradients.secondGradientMagnitude)
        ((equalGradients.atDetector slowRay.unchanged).position = 0)
  | .changedProjectionNotApertureRejection =>
      PaperFidelity.Separates
        (matchedApparatus.PhysicalAt ∧ matchedApparatus.MatchedGradientGeometryAt ∧
          fastRay.PhysicalAt ∧ fastRay.projectionBefore ≠ fastRay.projectionAfter ∧
            (matchedApparatus.atDetector fastRay).position = 2 / 9)
        (matchedApparatus.acceptance fastRay = 0)
  | .positiveProbabilityNotDetectorLoss =>
      PaperFidelity.Separates
        (unresolvedOnlyBeam.PhysicalAt ∧
          (∀ᵐ packet ∂unresolvedOnlyBeam.sourceMeasure,
            unresolvedOnlyBeam.transitionProbability packet = 1 / 2) ∧
          unresolvedOnlyBeam.baselineIntensity = 1 ∧ unresolvedOnlyBeam.drivenIntensity = 1)
        (unresolvedOnlyBeam.drivenIntensity < unresolvedOnlyBeam.baselineIntensity)
  | .unpopulatedResolvableTransitionNotResponsiveBeam =>
      PaperFidelity.Separates
        (unpopulatedResponse.PhysicalAt ∧
          unpopulatedResponse.transitionProbability slowPacket = 1 ∧
          matchedApparatus.acceptance slowRay = 0 ∧
          unpopulatedResponse.referenceIntensity = 1 ∧
          unpopulatedResponse.drivenIntensity = unpopulatedResponse.baselineIntensity)
        unpopulatedResponse.ResponsivePopulationAt
  | .baselineVelocityLawNotPerfectTransmission =>
      PaperFidelity.Separates
        (uniformBaselineLoss.PhysicalAt ∧
          uniformBaselineLoss.apparatus.MatchedGradientGeometryAt ∧
          uniformBaselineLoss.BaselineVelocityLawPreservedAt ∧
          uniformBaselineLoss.baselineIntensity = 19 / 10)
        (uniformBaselineLoss.baselineIntensity = uniformBaselineLoss.referenceIntensity)
  | .baselineVelocityLawNotDrivenVelocityLaw =>
      PaperFidelity.Separates
        (partlyResolvedBeam.PhysicalAt ∧ partlyResolvedBeam.BaselineVelocityLawPreservedAt ∧
          partlyResolvedBeam.baselineVelocityMean id = 2 ∧
          partlyResolvedBeam.drivenVelocityMean id = 7 / 3)
        (partlyResolvedBeam.drivenVelocityMean id = partlyResolvedBeam.baselineVelocityMean id)
  | .signalDropNotTransitionWithoutBackgroundControl =>
      PaperFidelity.Separates
        (backgroundDriftWithoutTransitions.drivenSignal <
            backgroundDriftWithoutTransitions.baselineSignal ∧
          0 < backgroundDriftWithoutTransitions.detectorGain ∧
          backgroundDriftWithoutTransitions.drivenIntensity =
            backgroundDriftWithoutTransitions.baselineIntensity ∧
          0 < backgroundDriftWithoutTransitions.baselineIntensity)
        (¬(∀ᵐ packet ∂backgroundDriftWithoutTransitions.sourceMeasure,
          backgroundDriftWithoutTransitions.transitionProbability packet = 0))
  | .equalSeparateWeakeningNotMatchedGeometry =>
      PaperFidelity.Separates
        (equalGradients.PhysicalAt ∧ slowRay.PhysicalAt ∧
          firstMagnetOnly.acceptance slowRay.unchanged = 0 ∧
          secondMagnetOnly.acceptance slowRay.unchanged = 0 ∧
          firstMagnetOnly.acceptance slowRay.unchanged =
            secondMagnetOnly.acceptance slowRay.unchanged)
        equalGradients.MatchedGradientGeometryAt
  | .coherentWeakFieldProbabilityNotExactLaboratoryEvolution =>
      PaperFidelity.Separates
        (weakResonantCoherentSource.oscillatingFieldAmplitude /
            weakResonantCoherentSource.staticFieldMagnitude = (1 : Real) / 100 ∧
          CoherentTwoState.NonvacuousCoherentTransitionAt
            weakResonantCoherentSource.printedPulseMatrix CoherentTwoState.lowerState
            (weakResonantCoherentSource.printedPulseMatrix.mulVec
              CoherentTwoState.lowerState) 1)
        (weakResonantCoherentSource.oscillatingLaboratoryGeneratorAt 0 =
          weakResonantCoherentSource.corotatingLaboratoryGeneratorAt 0)
  | .exactCorotatingHistoryNotFullOscillatingHistory =>
      PaperFidelity.Separates
        (CoherentTwoState.SolvesTimeDependentSchrodingerAt weakResonantCoherentSource.corotatingLaboratoryGeneratorAt
            (weakResonantCoherentSource.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState) ∧
          ∀ time, CoherentTwoState.NormalizedAt
            (weakResonantCoherentSource.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState time))
        (CoherentTwoState.SolvesTimeDependentSchrodingerAt weakResonantCoherentSource.oscillatingLaboratoryGeneratorAt
          (weakResonantCoherentSource.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState))
  | .weakDetuningNotReciprocalRatioAgreement =>
      PaperFidelity.Separates
        (weakDetunedRatioSource.EquationTwoWeakOscillatingTransitionAt ∧
          0 < weakDetunedRatioSource.interactionTime ∧
          0 < weakDetunedRatioSource.transitionProbability)
        (weakDetunedRatioSource.equationTwoFrequencyRatioValueAt =
          weakDetunedRatioSource.original1937FrequencyRatioValue)
  | .namedResonanceOutputsNotPrintedLarmorFormula =>
      PaperFidelity.Separates
        (ResonanceFormulaReadout.Countermodels.NamedResonanceOutputsAt
          ResonanceFormulaReadout.Countermodels.wrongNamedOutputs)
        (ResonanceFormulaReadout.Countermodels.wrongNamedOutputs.EquationOneLarmorFrequencyAt)
  | .namedResonanceOutputsNotPrintedTransitionFormula =>
      PaperFidelity.Separates
        (ResonanceFormulaReadout.Countermodels.NamedResonanceOutputsAt
          ResonanceFormulaReadout.Countermodels.wrongNamedOutputs)
        (ResonanceFormulaReadout.Countermodels.wrongNamedOutputs.EquationTwoWeakOscillatingTransitionAt)
  | .positiveFieldsNotAdmissibleTransitionProbability =>
      PaperFidelity.Separates
        (positiveFieldsWithUnphysicalProbability.PhysicalFieldFrequencyDomainAt ∧
          0 <
            positiveFieldsWithUnphysicalProbability.equationTwoDetuningFactorValueAt)
        positiveFieldsWithUnphysicalProbability.PhysicalFormulaDomainAt
  | .boundedTransitionNotNormalizedOutcomeComplement =>
      PaperFidelity.Separates
        (0 ≤ boundedTransitionWithoutOutcomeComplement.transitionProbabilityValue ∧
          boundedTransitionWithoutOutcomeComplement.transitionProbabilityValue ≤ 1)
        boundedTransitionWithoutOutcomeComplement.NormalizedOutcomeProbabilitiesAt
  | .negativeSignedMomentNotNegativeMeasuredMagnitude =>
      PaperFidelity.Separates
        (negativeMomentWithWrongMagnitude.PhysicalFieldFrequencyDomainAt ∧
          negativeMomentWithWrongMagnitude.signedMagneticMoment < 0)
        negativeMomentWithWrongMagnitude.EquationOneLarmorFrequencyAt
  | .positiveMagnitudeNotZeroSignedMoment =>
      PaperFidelity.Separates
        (positiveMagnitudeWithZeroSignedMoment.PhysicalFieldFrequencyDomainAt ∧
          0 < positiveMagnitudeWithZeroSignedMoment.magneticMoment)
        positiveMagnitudeWithZeroSignedMoment.EquationOneLarmorFrequencyAt
  | .pureOscillatingDataNotPositiveSignedMoment =>
      PaperFidelity.Separates
        (positiveSignedMomentSource.PureOscillatingObservationsAgreeAt
          negativeSignedMomentSource)
        (0 < negativeSignedMomentSource.signedMagneticMoment)
  | .pureOscillatingDataNotNegativeSignedMoment =>
      PaperFidelity.Separates
        (positiveSignedMomentSource.PureOscillatingObservationsAgreeAt
          negativeSignedMomentSource)
        (positiveSignedMomentSource.signedMagneticMoment < 0)
  | .singleRotatingSenseNotBothMomentSigns =>
      PaperFidelity.Separates
        (positiveSignedMomentSource.PureOscillatingObservationsAgreeAt
            negativeSignedMomentSource ∧
          positiveSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1)
        (negativeSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1)
  | .positiveSignedMomentNotNegativeSenseSelection =>
      PaperFidelity.Separates
        (positiveSignedMomentSource.EquationOneLarmorFrequencyAt ∧
          positiveSignedMomentSource.EquationTwoWeakOscillatingTransitionAt)
        (positiveSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt
          (-1))
  | .negativeSignedMomentNotPositiveSenseSelection =>
      PaperFidelity.Separates
        (negativeSignedMomentSource.EquationOneLarmorFrequencyAt ∧
          negativeSignedMomentSource.EquationTwoWeakOscillatingTransitionAt)
        (negativeSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1)
  | .namedNuclearMomentNotPrintedFormulaPackage =>
      PaperFidelity.Separates
        (NuclearMomentFormulaReadout.Countermodels.NamedNuclearMomentCalculationAt
          NuclearMomentFormulaReadout.Countermodels.wrongNamedNuclearMomentCalculation)
        (NuclearMomentFormulaReadout.Countermodels.wrongNamedNuclearMomentCalculation.SourceFormulaAt)
  | .controlledDriveNotTransitionCalculation =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.driveWithoutCalculationModel.ControlledTransitionSetup
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.driveWithoutCalculationModel.drivenResponseCalculatedAt
          () () () () () () ())
  | .calculatedResponseNotTransitionRepresentation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.responseWithoutRepresentationModel.drivenResponseCalculatedAt
          () () () () () () ())
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.responseWithoutRepresentationModel.responseRepresentsTransitionAt
          () () () () ())
  | .establishedTransitionNotPhysicalDetectorReadout =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.transitionWithoutReadoutModel.DrivenTransitionResult
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.transitionWithoutReadoutModel.transitionReadoutEstablishedAt
          () () () ())
  | .detectorReadoutNotResonanceLocation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.readoutWithoutResonanceLocationModel.transitionReadoutEstablishedAt
          () () () ())
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.readoutWithoutResonanceLocationModel.readoutLocatesResonanceAt
          () () () () ())
  | .locatedResonanceNotSpectroscopicQuantity =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.locatedResonanceWithoutQuantityModel.ResonanceReadoutResult
        (PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.locatedResonanceWithoutQuantityModel.spectroscopicQuantityExtractedAt
          () () () () ())

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | symmetricNarrowLineNotSmallDisplacement =>
      exact LineMinimumProfile.a_narrow_symmetric_dip_does_not_bound_its_displacement
  | commonCalibrationNotExactAbsoluteMoment =>
      obtain ⟨reported, common, bound, different⟩ :=
        FieldCalibration.Countermodels.source_sized_common_error_preserves_estimates_but_not_exact_moments
      exact ⟨⟨reported, common, bound⟩, different⟩
  | internalRatioNotAbsoluteStandardControl =>
      obtain ⟨reported, common, ratio, unbounded⟩ :=
        FieldCalibration.Countermodels.internal_ratio_agreement_does_not_bound_the_absolute_standard
      exact ⟨⟨reported, common, ratio⟩, unbounded⟩
  | boundedScaleErrorsNotCommonScaleCancellation =>
      obtain ⟨reported, bounds, different⟩ :=
        FieldCalibration.Countermodels.two_bounded_scale_errors_need_not_cancel_in_a_ratio
      exact ⟨⟨reported, bounds⟩, different⟩
  | exactNuclearFrequencyNotNuclearForce =>
      have physical := MolecularForce.Countermodels.both_spin_spectra_are_physical_with_exact_nuclear_gap_control
        1000 (by norm_num)
      have force := MolecularForce.Countermodels.deleting_spectator_energy_changes_the_actual_force_projection 1000 1 0
      refine ⟨⟨physical.1, physical.2.2.1, ?_, force.2.1⟩, force.2.2⟩
      intro branch spectator
      have frequencies := MolecularForce.Countermodels.both_spectra_give_the_same_actual_nuclear_frequencies
        1000 branch spectator
      exact frequencies.1.trans frequencies.2.symm
  | matchedEndpointNotSameSelectedInitialRay =>
      have geometry := MolecularForce.Countermodels.the_apparatuses_are_physical_but_only_one_is_matched
      have rays := MolecularForce.Countermodels.cancellation_of_the_endpoint_does_not_preserve_the_selected_initial_ray
      refine ⟨⟨geometry.1, geometry.2.2.1, rays.1⟩, ?_⟩
      rw [rays.2.1, rays.2.2]
      norm_num
  | zeroMeanSpectatorNotMeanApertureAcceptance =>
      have population := MolecularForce.Countermodels.the_spectator_population_is_normalized_and_has_zero_mean_projection
      have aperture := MolecularForce.Countermodels.zero_mean_spectator_moment_does_not_justify_averaging_before_aperture_selection
      refine ⟨⟨MolecularForce.Countermodels.the_apparatuses_are_physical_but_only_one_is_matched.2.1,
        population.1, population.2.1, population.2.2⟩, ?_⟩
      rw [aperture.2.1, aperture.2.2]
      norm_num
  | nuclearMarginalNotControlledNuclearReorientation =>
      have beam := MolecularForce.Countermodels.the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection
      have signals := MolecularForce.Countermodels.the_spectator_only_flip_lowers_the_actual_joint_beam_signal
      refine ⟨⟨beam.1, beam.2.2.2,
        MolecularForce.Countermodels.the_joint_beam_realizes_adiabatic_forces_in_both_magnets true,
        MolecularForce.Countermodels.the_joint_beam_satisfies_the_actual_spectral_force_calculations true,
        fun speed => (MolecularForce.Countermodels.both_joint_beams_have_correct_nuclear_marginals_and_preparation true speed).2.2,
        MolecularForce.Countermodels.the_spectator_only_joint_pulse_is_actually_unitary.1,
        MolecularForce.Countermodels.the_joint_flip_kernel_is_the_actual_born_probability_of_the_unitary_pulse, ?_⟩, ?_⟩
      · rw [signals.1, signals.2]
        norm_num
      · intro claimed
        exact claimed (MeasureTheory.ae_of_all _ MolecularForce.Countermodels.neither_joint_beam_has_any_nuclear_reorientation)
  | matchedSpectatorNotPreparedTransmission =>
      have inputs := MolecularForce.Countermodels.matching_with_unchanged_spectators_does_not_supply_the_prepared_source_weights
      exact ⟨⟨MolecularForce.Countermodels.the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.1,
        inputs.1, inputs.2.1, inputs.2.2.1,
        MolecularForce.Countermodels.the_source_direction_filter_selects_one_of_two_populated_spectator_branches.2.2⟩,
        inputs.2.2.2⟩
  | forceErrorBudgetNotApertureDecisionWithoutMargin =>
      have budget := MolecularForce.Countermodels.a_computed_force_error_budget_without_aperture_margin_does_not_preserve_acceptance
      refine ⟨⟨MolecularForce.Countermodels.the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.1,
        MolecularForce.Countermodels.the_joint_beam_realizes_adiabatic_forces_in_both_magnets true,
        MolecularForce.Countermodels.the_joint_beam_satisfies_the_actual_spectral_force_calculations true,
        budget.1, budget.2.1⟩, ?_⟩
      rw [budget.2.2, budget.2.1]
      norm_num
  | electronicFirstOrderNeutralityNotNoOtherCouplings =>
      exact a_nonempty_first_order_neutral_sector_retains_couplings_to_other_states
  | smallMolecularMomentErrorNotPulseAgreement =>
      obtain ⟨carrier, physical, controlled, precise, ideal, shifted, distinct⟩ :=
        arbitrarily_small_relative_carrier_shift_does_not_control_transition_probability (1 / 1000) (by norm_num)
      exact ⟨⟨carrier, physical, controlled, precise, ideal, shifted⟩,
        fun universal => distinct (universal carrier physical controlled precise)⟩
  | selectedHighFieldPrecisionNotArbitraryValidFieldPrecision =>
      exact RegimeCountermodels.selected_high_field_precision_does_not_supply_arbitrary_precision_in_the_valid_regime
  | majoranaReconstructionNotLiteral1939Definedness =>
      refine ⟨⟨?_, the_general_kernel_recovers_the_extremal_half_probability_column.1⟩,
        the_missing_factorial_makes_the_extremal_printed_expression_undefined 3 _⟩
      norm_num [RotationNormalizedAt]
  | majoranaReconstructionNotLiteral1937Transition =>
      have values := the_1937_printed_index_change_does_not_reproduce_spin_half_transfer
      refine ⟨⟨by norm_num [RotationNormalizedAt], values.2⟩, ?_⟩
      rw [values.1, values.2]
      norm_num
  | polynomialFullReversalNotTotalizedTangent =>
      have values := the_polynomial_endpoint_has_full_reversal_despite_totalized_tangent_zero
      refine ⟨⟨values.1, values.2.1⟩, ?_⟩
      rw [values.2.1, values.2.2]
      norm_num
  | auxiliaryProbabilityNotMultipletDetectorLoss =>
      have values := the_slow_beam_loss_is_neither_auxiliary_nor_full_reversal_probability
      refine ⟨⟨(the_finite_multiplet_beam_is_physical_and_integrable 1 0 (by norm_num)).1,
        the_two_speeds_receive_the_same_auxiliary_probability_from_one_field_history.1,
        values.1, values.2.1⟩, ?_⟩
      rw [values.2.2.2.1, values.2.2.2.2]
      norm_num
  | multipletReorientationNotApertureRejection =>
      have physical := the_finite_multiplet_beam_is_physical_and_integrable 5 0 (by norm_num)
      have values := a_fast_reorienting_multiplet_need_not_lower_the_detector_signal
      exact ⟨⟨physical.1,
        the_two_speeds_receive_the_same_auxiliary_probability_from_one_field_history.2.1,
        physical.2.2.2.2, values.2.2.1⟩, values.2.2.2⟩
  | multipletLossNotPairIdentification =>
      have values := the_same_multiplet_loss_does_not_identify_a_particular_populated_pair
      refine ⟨⟨(the_finite_multiplet_beam_is_physical_and_integrable 1 0 (by norm_num)).1,
        (the_finite_multiplet_beam_is_physical_and_integrable 1 1 (by norm_num)).1,
        values.1, values.2.1, values.2.2.1, values.2.2.2.1⟩, ?_⟩
      rw [values.2.2.2.2]
      exact lt_irrefl 0
  | gyromagneticMatchNotEqualMagneticMoment =>
      have values := the_auxiliary_half_spin_has_a_different_moment_but_the_same_ratio
      exact ⟨⟨the_common_source_pulse_has_the_target_larmor_frequency 1 (by norm_num),
        values.1, values.2.1, values.2.2.1⟩, values.2.2.2⟩
  | meanSignalLossNotEveryAdmissibleObservation =>
      exact a_positive_mean_signal_loss_need_not_order_every_admissible_reading
  | multipletMeanLossNotEveryAccurateReading =>
      exact a_multiplet_mean_loss_need_not_order_accurate_readings
  | multipletObservedDropNotResolvedReorientation =>
      exact an_unresolved_multiplet_observed_drop_need_not_be_reorientation
  | unresolvedObservedLossNotNonzeroTransition =>
      exact an_unresolved_observed_drop_does_not_establish_transitions_even_with_controlled_background
  | equalGradientsNotMatchedRefocusing =>
      exact equal_gradient_magnitudes_do_not_establish_refocusing
  | changedProjectionNotApertureRejection =>
      exact a_changed_projection_need_not_miss_a_finite_detector
  | positiveProbabilityNotDetectorLoss =>
      exact a_positive_populated_probability_does_not_supply_resolved_detector_loss
  | unpopulatedResolvableTransitionNotResponsiveBeam =>
      exact an_unpopulated_resolvable_transition_does_not_reduce_an_inhabited_beam
  | baselineVelocityLawNotPerfectTransmission =>
      exact a_uniform_baseline_loss_preserves_velocity_shape_but_not_total_intensity
  | baselineVelocityLawNotDrivenVelocityLaw =>
      exact matched_baseline_velocity_statistics_do_not_survive_resonant_selection
  | signalDropNotTransitionWithoutBackgroundControl =>
      exact a_detector_signal_drop_alone_does_not_establish_quantum_transitions
  | equalSeparateWeakeningNotMatchedGeometry =>
      obtain ⟨facts, notRecovery⟩ :=
        equal_separate_weakening_does_not_universally_establish_matched_geometry
      refine ⟨facts, ?_⟩
      intro matched
      exact notRecovery (equalGradients.matched_fields_transmit_each_unchanged_positive_speed_ray
        slowRay facts.1 facts.2.1 matched)
  | coherentWeakFieldProbabilityNotExactLaboratoryEvolution =>
      exact coherent_weak_field_probability_does_not_supply_exact_laboratory_evolution
  | exactCorotatingHistoryNotFullOscillatingHistory =>
      exact weakResonantCoherentSource.exact_corotating_history_is_not_the_full_oscillating_history
        weak_resonant_source_satisfies_the_printed_transition_formula.1
  | weakDetuningNotReciprocalRatioAgreement =>
      exact weak_detuned_source_does_not_identify_reciprocal_frequency_ratios
  | namedResonanceOutputsNotPrintedLarmorFormula =>
      obtain ⟨named, notLarmor, _notTransition⟩ :=
        ResonanceFormulaReadout.Countermodels.named_resonance_outputs_do_not_supply_equations_one_and_two
      exact ⟨named, notLarmor⟩
  | namedResonanceOutputsNotPrintedTransitionFormula =>
      obtain ⟨named, _notLarmor, notTransition⟩ :=
        ResonanceFormulaReadout.Countermodels.named_resonance_outputs_do_not_supply_equations_one_and_two
      exact ⟨named, notTransition⟩
  | positiveFieldsNotAdmissibleTransitionProbability =>
      obtain ⟨positiveFields, positiveDetuning, notAdmissible⟩ :=
        positive_fields_do_not_imply_admissible_transition_probability
      exact ⟨⟨positiveFields, positiveDetuning⟩, notAdmissible⟩
  | boundedTransitionNotNormalizedOutcomeComplement =>
      exact bounded_transition_probability_does_not_supply_outcome_complement
  | negativeSignedMomentNotNegativeMeasuredMagnitude =>
      obtain ⟨domain, negative, notLarmor⟩ :=
        signed_moment_cannot_replace_its_positive_measured_magnitude
      exact ⟨⟨domain, negative⟩, notLarmor⟩
  | positiveMagnitudeNotZeroSignedMoment =>
      obtain ⟨domain, positive, notLarmor⟩ :=
        positive_magnitude_does_not_permit_a_zero_signed_physical_moment
      exact ⟨⟨domain, positive⟩, notLarmor⟩
  | pureOscillatingDataNotPositiveSignedMoment =>
      obtain ⟨_, _, _, _, agreement, negative, _⟩ :=
        opposite_signed_moments_have_identical_oscillating_observations
      exact ⟨agreement, by linarith⟩
  | pureOscillatingDataNotNegativeSignedMoment =>
      obtain ⟨_, _, _, _, agreement, _, positive⟩ :=
        opposite_signed_moments_have_identical_oscillating_observations
      exact ⟨agreement, by linarith⟩
  | singleRotatingSenseNotBothMomentSigns =>
      obtain ⟨agreement, selected, notSelected⟩ :=
        a_single_rotating_sense_does_not_retain_both_moment_signs
      exact ⟨⟨agreement, selected⟩, notSelected⟩
  | positiveSignedMomentNotNegativeSenseSelection =>
      obtain ⟨positiveLarmor, positiveTransition, _⟩ :=
        opposite_signed_moments_have_identical_oscillating_observations
      exact ⟨⟨positiveLarmor, positiveTransition⟩,
        rotating_field_direction_distinguishes_the_two_signed_moments.2.2.2⟩
  | negativeSignedMomentNotPositiveSenseSelection =>
      obtain ⟨_, _, negativeLarmor, negativeTransition, _⟩ :=
        opposite_signed_moments_have_identical_oscillating_observations
      exact ⟨⟨negativeLarmor, negativeTransition⟩,
        rotating_field_direction_distinguishes_the_two_signed_moments.2.1⟩
  | namedNuclearMomentNotPrintedFormulaPackage =>
      exact
        NuclearMomentFormulaReadout.Countermodels.named_nuclear_moment_calculation_does_not_supply_ratio_g_factor_and_moment_formula
  | controlledDriveNotTransitionCalculation =>
      exact
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.controlled_drive_does_not_supply_transition_calculation
  | calculatedResponseNotTransitionRepresentation =>
      exact
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.calculated_response_does_not_supply_transition_representation
  | establishedTransitionNotPhysicalDetectorReadout =>
      exact
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.established_transition_does_not_supply_physical_readout
  | detectorReadoutNotResonanceLocation =>
      exact
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.transition_readout_does_not_by_itself_locate_resonance
  | locatedResonanceNotSpectroscopicQuantity =>
      exact
        PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels.resonance_location_does_not_supply_quantity_extraction

theorem fidelity_certificate
    {T : RabiTypes}
    (context : SemanticContext T)
    (dynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonantTransitionDynamics)
    (readout : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .beamRefocusingReadout)
    (observation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibratedObservation)
    (moment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isotopeMomentInference)
    (precision : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .precisionAndMethodScope)
    (discussion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedDiscussion) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | resonantTransitionDynamics => exact dynamics
  | beamRefocusingReadout => exact readout
  | calibratedObservation => exact observation
  | isotopeMomentInference => exact moment
  | precisionAndMethodScope => exact precision
  | qualifiedDiscussion => exact discussion

end Fidelity

namespace SemanticContext

theorem certified_resonance_route_retains_actual_coherent_pulse
    {T : RabiTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonantTransitionDynamics) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      context.framework.selectedResonanceFormulaReadout.printedPulseMatrix
      CoherentTwoState.lowerState
      (context.framework.selectedResonanceFormulaReadout.printedPulseMatrix.mulVec
        CoherentTwoState.lowerState)
      context.framework.selectedResonanceFormulaReadout.transitionProbability := by
  have dynamics : context.interpretAtom .establishedResonanceDynamics :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .resonantTransitionDynamics .dynamicsResult (.atom .establishedResonanceDynamics)
      certificate (by change ClaimId.dynamicsResult ∈ dynamicsRoute.outputs; decide)
      (by rfl)
  exact context.dynamics_atom_retains_actual_coherent_pulse dynamics

theorem certified_molecular_readout_route_retains_the_actual_joint_detector_reduction
    {T : RabiTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .beamRefocusingReadout) :
    context.framework.EstablishedMolecularBeamReduction := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .beamRefocusingReadout .forceReduction (.atom .establishedMolecularBeamReduction)
    certificate (by change ClaimId.forceReduction ∈ readoutRoute.outputs; decide) (by rfl)

end SemanticContext

end PhysicsLogic.Papers.Rabi1939
