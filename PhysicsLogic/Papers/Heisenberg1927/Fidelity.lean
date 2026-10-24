import PhysicsLogic.Papers.Heisenberg1927.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Heisenberg's Original 1927 Argument

The corrected gamma microscope concerns operational position accuracy and
measurement-induced recoil. Its qualitative order relation is not Robertson's
rms theorem, and its separate selected Gaussian, energy-time, stationary-state,
trajectory, causal, resonance, and rotor arguments retain their own premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Heisenberg1927

open PhysicsLogic.Logic

namespace Fidelity

def measurementDisturbanceDependencySteps : List StepId :=
  [.realizeMeasurementDisturbance, .stateMicroscopeSetup]

def operationalMicroscopeDependencySteps : List StepId :=
  [.deriveOperationalUncertainty, .stateMicroscopeSetup,
    .stateMicroscopeCorrection, .supplyMicroscopeCalculation,
    .realizeMeasurementDisturbance]

def operationalKinematicsDependencySteps : List StepId :=
  [.deriveOperationalKinematics, .stateOperationalKinematicsSetup,
    .calculateOperationalKinematics]

def energyTimeDependencySteps : List StepId :=
  [.deriveEnergyTime, .stateEnergyTimeSetup, .calculateEnergyTime]

def selectedGaussianDependencySteps : List StepId :=
  [.deriveGaussianRelation, .stateGaussianSetup, .supplyGaussianCalculation]

def selectedGaussianFormulaDependencySteps : List StepId :=
  [.retainGaussianFormula] ++ selectedGaussianDependencySteps

def experimentalValueContextDependencySteps : List StepId :=
  [.deriveExperimentalValueContext, .stateExperimentalValueContextSetup,
    .calculateExperimentalValueContext]

def sequentialTransitionDependencySteps : List StepId :=
  [.deriveSequentialTransition] ++ experimentalValueContextDependencySteps ++
    [.stateSequentialTransitionSetup, .calculateSequentialTransition]

def operationalGaussianRoleDependencySteps : List StepId :=
  [.deriveRoleDistinction] ++ operationalMicroscopeDependencySteps ++
    selectedGaussianDependencySteps ++ [.supplyRoleAssessment]

def highExcitationDependencySteps : List StepId :=
  [.deriveHighExcitationResult, .stateHighExcitationSetup,
    .assessHighExcitation]

def repeatedObservationTrajectoryDependencySteps : List StepId :=
  [.deriveTrajectoryLimit] ++ operationalMicroscopeDependencySteps ++
    highExcitationDependencySteps ++
    [.stateRepeatedObservationSetup, .supplyRepeatedObservationCalculation]

def freePacketDependencySteps : List StepId :=
  [.deriveFreePacketResult] ++ selectedGaussianDependencySteps ++
    repeatedObservationTrajectoryDependencySteps ++
    [.stateFreePacketSetup, .calculateFreePacket]

def gratingComparisonDependencySteps : List StepId :=
  [.deriveGratingResult] ++ operationalMicroscopeDependencySteps ++
    [.deriveTrajectoryLimit] ++ highExcitationDependencySteps ++
    [.stateRepeatedObservationSetup, .supplyRepeatedObservationCalculation,
      .stateGratingSetup, .calculateGratingClassicality]

def jumpTimeResolutionDependencySteps : List StepId :=
  [.deriveJumpTimeResult] ++ energyTimeDependencySteps ++
    [.stateJumpTimeSetup, .calculateJumpTimeResolution]

def causalityInterpretationDependencySteps : List StepId :=
  [.deriveCausalInterpretation] ++ operationalMicroscopeDependencySteps ++
    sequentialTransitionDependencySteps ++ [.deriveTrajectoryLimit] ++
    highExcitationDependencySteps ++
    [.stateRepeatedObservationSetup, .supplyRepeatedObservationCalculation,
      .stateCausalSetup, .supplyCausalAssessment]

def qualifiedScopeDependencySteps : List StepId :=
  [.deriveQualifiedScope] ++ operationalMicroscopeDependencySteps ++
    [.stateScopeSetup, .supplyScopeAssessment]

def resonanceFluorescenceDependencySteps : List StepId :=
  [.deriveQualifiedResonance] ++ qualifiedScopeDependencySteps ++
    [.stateResonanceSetup, .calculateResonanceFluorescence]

def weakQuantizationDependencySteps : List StepId :=
  [.deriveWeakQuantizationResult] ++ energyTimeDependencySteps ++
    [.stateWeakQuantizationSetup, .calculateWeakQuantization]

def coupledRotorDependencySteps : List StepId :=
  [.deriveCoupledRotorResult] ++ weakQuantizationDependencySteps ++
    [.stateCoupledRotorSetup, .calculateCoupledRotor]

def completeOriginalPaperDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveOperationalUncertainty,
    .stateMicroscopeSetup, .stateMicroscopeCorrection,
    .supplyMicroscopeCalculation, .realizeMeasurementDisturbance,
    .deriveOperationalKinematics, .stateOperationalKinematicsSetup,
    .calculateOperationalKinematics, .deriveEnergyTime,
    .stateEnergyTimeSetup, .calculateEnergyTime, .deriveGaussianRelation,
    .stateGaussianSetup, .supplyGaussianCalculation,
    .deriveExperimentalValueContext, .stateExperimentalValueContextSetup,
    .calculateExperimentalValueContext, .deriveSequentialTransition,
    .stateSequentialTransitionSetup, .calculateSequentialTransition,
    .deriveRoleDistinction, .supplyRoleAssessment,
    .deriveHighExcitationResult, .stateHighExcitationSetup,
    .assessHighExcitation, .deriveTrajectoryLimit,
    .stateRepeatedObservationSetup, .supplyRepeatedObservationCalculation,
    .deriveFreePacketResult, .stateFreePacketSetup, .calculateFreePacket,
    .deriveGratingResult, .stateGratingSetup, .calculateGratingClassicality,
    .deriveJumpTimeResult, .stateJumpTimeSetup, .calculateJumpTimeResolution,
    .deriveCausalInterpretation, .stateCausalSetup, .supplyCausalAssessment,
    .deriveQualifiedScope, .stateScopeSetup, .supplyScopeAssessment,
    .deriveQualifiedResonance, .stateResonanceSetup,
    .calculateResonanceFluorescence, .deriveWeakQuantizationResult,
    .stateWeakQuantizationSetup, .calculateWeakQuantization,
    .deriveCoupledRotorResult, .stateCoupledRotorSetup, .calculateCoupledRotor]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .microscopeSetup, expectedSteps := [.stateMicroscopeSetup] },
   { claim := .microscopeCorrection,
     expectedSteps := [.stateMicroscopeCorrection] },
   { claim := .microscopeCalculation,
     expectedSteps := [.supplyMicroscopeCalculation] },
   { claim := .disturbance,
     expectedSteps := measurementDisturbanceDependencySteps },
   { claim := .operationalResult,
     expectedSteps := operationalMicroscopeDependencySteps },
   { claim := .operationalKinematicsSetup,
     expectedSteps := [.stateOperationalKinematicsSetup] },
   { claim := .operationalKinematicsCalculation,
     expectedSteps := [.calculateOperationalKinematics] },
   { claim := .operationalKinematicsResult,
     expectedSteps := operationalKinematicsDependencySteps },
   { claim := .energyTimeSetup, expectedSteps := [.stateEnergyTimeSetup] },
   { claim := .energyTimeCalculation,
     expectedSteps := [.calculateEnergyTime] },
   { claim := .energyTimeResult, expectedSteps := energyTimeDependencySteps },
   { claim := .gaussianSetup, expectedSteps := [.stateGaussianSetup] },
   { claim := .gaussianCalculation,
     expectedSteps := [.supplyGaussianCalculation] },
   { claim := .gaussianResult,
     expectedSteps := selectedGaussianDependencySteps },
   { claim := .gaussianFormula,
     expectedSteps := selectedGaussianFormulaDependencySteps },
   { claim := .experimentalValueContextSetup,
     expectedSteps := [.stateExperimentalValueContextSetup] },
   { claim := .experimentalValueContextCalculation,
     expectedSteps := [.calculateExperimentalValueContext] },
   { claim := .experimentalValueContextResult,
     expectedSteps := experimentalValueContextDependencySteps },
   { claim := .sequentialTransitionSetup,
     expectedSteps := [.stateSequentialTransitionSetup] },
   { claim := .sequentialTransitionCalculation,
     expectedSteps := [.calculateSequentialTransition] },
   { claim := .sequentialTransitionResult,
     expectedSteps := sequentialTransitionDependencySteps },
   { claim := .roleAssessment, expectedSteps := [.supplyRoleAssessment] },
   { claim := .roleDistinction,
     expectedSteps := operationalGaussianRoleDependencySteps },
   { claim := .highExcitationSetup,
     expectedSteps := [.stateHighExcitationSetup] },
   { claim := .highExcitationAssessment,
     expectedSteps := [.assessHighExcitation] },
   { claim := .highExcitationResult,
     expectedSteps := highExcitationDependencySteps },
   { claim := .observationSetup,
     expectedSteps := [.stateRepeatedObservationSetup] },
   { claim := .observationCalculation,
     expectedSteps := [.supplyRepeatedObservationCalculation] },
   { claim := .trajectoryResult,
     expectedSteps := repeatedObservationTrajectoryDependencySteps },
   { claim := .freePacketSetup, expectedSteps := [.stateFreePacketSetup] },
   { claim := .freePacketCalculation,
     expectedSteps := [.calculateFreePacket] },
   { claim := .freePacketResult, expectedSteps := freePacketDependencySteps },
   { claim := .gratingSetup, expectedSteps := [.stateGratingSetup] },
   { claim := .gratingCalculation,
     expectedSteps := [.calculateGratingClassicality] },
   { claim := .gratingResult,
     expectedSteps := gratingComparisonDependencySteps },
   { claim := .jumpTimeSetup, expectedSteps := [.stateJumpTimeSetup] },
   { claim := .jumpTimeCalculation,
     expectedSteps := [.calculateJumpTimeResolution] },
   { claim := .jumpTimeResult,
     expectedSteps := jumpTimeResolutionDependencySteps },
   { claim := .resonanceSetup, expectedSteps := [.stateResonanceSetup] },
   { claim := .resonanceCalculation,
     expectedSteps := [.calculateResonanceFluorescence] },
   { claim := .qualifiedResonanceResult,
     expectedSteps := resonanceFluorescenceDependencySteps },
   { claim := .weakQuantizationSetup,
     expectedSteps := [.stateWeakQuantizationSetup] },
   { claim := .weakQuantizationCalculation,
     expectedSteps := [.calculateWeakQuantization] },
   { claim := .weakQuantizationResult,
     expectedSteps := weakQuantizationDependencySteps },
   { claim := .coupledRotorSetup, expectedSteps := [.stateCoupledRotorSetup] },
   { claim := .coupledRotorCalculation,
     expectedSteps := [.calculateCoupledRotor] },
   { claim := .coupledRotorResult,
     expectedSteps := coupledRotorDependencySteps },
   { claim := .causalSetup, expectedSteps := [.stateCausalSetup] },
   { claim := .causalAssessment,
     expectedSteps := [.supplyCausalAssessment] },
   { claim := .causalResult,
     expectedSteps := causalityInterpretationDependencySteps },
   { claim := .scopeSetup, expectedSteps := [.stateScopeSetup] },
   { claim := .scopeAssessment,
     expectedSteps := [.supplyScopeAssessment] },
   { claim := .scopeResult, expectedSteps := qualifiedScopeDependencySteps },
   { claim := .completePaperResult,
     expectedSteps := completeOriginalPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .microscopeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .microscopeCorrection,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .microscopeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .disturbance,
     expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .operationalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .logicalRule] },
   { claim := .operationalKinematicsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .operationalKinematicsCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .operationalKinematicsResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .energyTimeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .energyTimeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .energyTimeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .gaussianSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .gaussianCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .gaussianResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .gaussianFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .experimentalValueContextSetup,
     expectedStatuses := [.definition] },
   { claim := .experimentalValueContextCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .experimentalValueContextResult,
     expectedStatuses := [.paperDerivation, .definition,
       .deferredCalculation] },
   { claim := .sequentialTransitionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sequentialTransitionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .sequentialTransitionResult,
     expectedStatuses := [.paperDerivation, .definition,
       .deferredCalculation, .physicalPrinciple] },
   { claim := .roleAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .roleDistinction,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .logicalRule] },
   { claim := .highExcitationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .highExcitationAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .highExcitationResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
       .paperDerivation] },
   { claim := .observationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .observationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .trajectoryResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .logicalRule, .deferredCalculation] },
   { claim := .freePacketSetup, expectedStatuses := [.definition] },
   { claim := .freePacketCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .freePacketResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .interpretiveInference, .logicalRule, .deferredCalculation,
       .definition] },
   { claim := .gratingSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .gratingCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .gratingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .logicalRule, .interpretiveInference, .deferredCalculation] },
   { claim := .jumpTimeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .jumpTimeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .jumpTimeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .resonanceSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .resonanceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .qualifiedResonanceResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .logicalRule, .deferredCalculation] },
   { claim := .weakQuantizationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .weakQuantizationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .weakQuantizationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .coupledRotorSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .coupledRotorCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .coupledRotorResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .causalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .causalAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .causalResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .logicalRule, .definition,
       .deferredCalculation] },
   { claim := .scopeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .scopeAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .scopeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .logicalRule] },
   { claim := .completePaperResult,
     expectedStatuses := [.logicalRule, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .definition,
       .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .operationalMicroscope, expectedRoutes := [] },
   { route := .operationalKinematics, expectedRoutes := [] },
   { route := .energyTimeMeasurement, expectedRoutes := [] },
   { route := .selectedGaussian, expectedRoutes := [] },
   { route := .experimentalValueContext, expectedRoutes := [] },
   { route := .sequentialTransition,
     expectedRoutes := [.experimentalValueContext] },
   { route := .operationalGaussianDistinction,
     expectedRoutes := [.operationalMicroscope, .selectedGaussian] },
   { route := .highExcitationClassicalLimit, expectedRoutes := [] },
   { route := .repeatedObservationTrajectory,
     expectedRoutes := [.operationalMicroscope,
       .highExcitationClassicalLimit] },
   { route := .freePacketSpreading,
     expectedRoutes := [.selectedGaussian,
       .repeatedObservationTrajectory] },
   { route := .gratingClassicality,
     expectedRoutes := [.operationalMicroscope,
       .repeatedObservationTrajectory] },
   { route := .jumpTimeResolution,
     expectedRoutes := [.energyTimeMeasurement] },
   { route := .causalityAndDescription,
     expectedRoutes := [.operationalMicroscope, .sequentialTransition,
       .repeatedObservationTrajectory] },
   { route := .addendumAndScope,
     expectedRoutes := [.operationalMicroscope] },
   { route := .qualifiedResonanceFluorescence,
     expectedRoutes := [.addendumAndScope] },
   { route := .weakQuantization,
     expectedRoutes := [.energyTimeMeasurement] },
   { route := .coupledRotorDistinction,
     expectedRoutes := [.weakQuantization] },
   { route := .completePaper,
     expectedRoutes := [.operationalMicroscope, .operationalKinematics,
       .energyTimeMeasurement, .selectedGaussian, .experimentalValueContext,
       .sequentialTransition, .operationalGaussianDistinction,
       .highExcitationClassicalLimit, .repeatedObservationTrajectory,
       .freePacketSpreading, .gratingClassicality, .jumpTimeResolution,
       .causalityAndDescription, .addendumAndScope,
       .qualifiedResonanceFluorescence, .weakQuantization,
       .coupledRotorDistinction] }]

open HeisenbergFramework.Countermodels

inductive BoundaryId where
  | recoilDiscontinuityNotCorrectedMicroscopeMechanism
  | disturbanceNotPlanckAccuracyProduct
  | positiveMagnitudesNotQualitativeOrderRelation
  | microscopeResultNotSelectedGaussianRelation
  | selectedGaussianRelationNotMicroscopeResult
  | namedGaussianResultNotPrintedEquationSix
  | selectedGaussianNotUniversalStateTheorem
  | exactConservationNotCompletePresentKnowledge
  | statisticalPredictionNotObjectiveChance
  | microscopicArgumentNotAutomaticMacroscopicTransfer
  | stationaryEnsembleNotUndisturbedOrbit
  | oneExactQuantityNotAllQuantitiesExact
  | coherentCompositionNotIntermediateMeasurement
  | highExcitationNotDirectClassicalOrbit
  | classicalPacketCenterNotAbsentSpreading
  | macroscopicGratingDifferenceNotSinglePathRefutation
  | energyTimeResolutionNotObservedTransition
  | fixedPhaseNotDefiniteEnergy
  | finiteSubperiodNotDiscreteEnergyMeaning
  | lightRackNotAbsentInteractionEnergy
  | resonanceCalculationNotProofStageCorrection
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .recoilDiscontinuityNotCorrectedMicroscopeMechanism =>
      PaperFidelity.Separates
        discontinuityWithoutBeamCorrection.DiscontinuousRecoilPresent
        discontinuityWithoutBeamCorrection.CorrectedBeamDirectionMechanismPresent
  | .disturbanceNotPlanckAccuracyProduct =>
      PaperFidelity.Separates disturbanceWithoutAccuracyProduct.DisturbancePresent
        disturbanceWithoutAccuracyProduct.AccuracyProductOfOrderPlanck
  | .positiveMagnitudesNotQualitativeOrderRelation =>
      PaperFidelity.Separates
        (0 < (1 : Real) ∧ 0 < (1 : Real) ∧ 0 < (10 : Real))
        (testSameOrderWithinFactorTwo ((1 : Real) * 1) 10)
  | .microscopeResultNotSelectedGaussianRelation =>
      PaperFidelity.Separates
        microscopeWithoutSelectedGaussian.OperationalResultAvailable
        microscopeWithoutSelectedGaussian.SelectedGaussianResultAvailable
  | .selectedGaussianRelationNotMicroscopeResult =>
      PaperFidelity.Separates
        selectedGaussianWithoutMicroscope.SelectedGaussianResultAvailable
        selectedGaussianWithoutMicroscope.OperationalResultAvailable
  | .namedGaussianResultNotPrintedEquationSix =>
      PaperFidelity.Separates
        (hasNamedSelectedGaussianRelation wrongNamedSelectedGaussianRelation)
        (retainsEquationSixAccuracyProduct wrongNamedSelectedGaussianRelation)
  | .selectedGaussianNotUniversalStateTheorem =>
      PaperFidelity.Separates
        (selectedGaussianNotUniversal.EquationSixAt .selectedGaussian)
        (∀ state, selectedGaussianNotUniversal.EquationSixAt state)
  | .exactConservationNotCompletePresentKnowledge =>
      PaperFidelity.Separates conservedButPositionUnknown.ExactConservation
        conservedButPositionUnknown.CompletePresentKnowledge
  | .statisticalPredictionNotObjectiveChance =>
      PaperFidelity.Separates
        statisticsWithoutUniqueOnticAccount.StatisticalPrediction
        statisticsWithoutUniqueOnticAccount.ObjectiveChanceEstablished
  | .microscopicArgumentNotAutomaticMacroscopicTransfer =>
      PaperFidelity.Separates
        microscopicArgumentWithoutScaleTransfer.MicroscopicArgumentEstablished
        microscopicArgumentWithoutScaleTransfer.AutomaticMacroscopicTransfer
  | .stationaryEnsembleNotUndisturbedOrbit =>
      PaperFidelity.Separates ensembleWithoutOrbit.EnsembleDistribution
        ensembleWithoutOrbit.UndisturbedStationaryOrbit
  | .oneExactQuantityNotAllQuantitiesExact =>
      PaperFidelity.Separates oneQuantityExact.OneExactQuantity
        oneQuantityExact.AllQuantitiesExact
  | .coherentCompositionNotIntermediateMeasurement =>
      PaperFidelity.Separates
        coherentWithoutIntermediateMeasurement.CoherentComposition
        coherentWithoutIntermediateMeasurement.IntermediateMeasurementPhaseLoss
  | .highExcitationNotDirectClassicalOrbit =>
      PaperFidelity.Separates excitationWithoutClassicalOrbit.HighExcitation
        excitationWithoutClassicalOrbit.DirectClassicalOrbit
  | .classicalPacketCenterNotAbsentSpreading =>
      PaperFidelity.Separates classicalCentreWithSpreading.ClassicalPacketCentre
        classicalCentreWithSpreading.NoPacketSpreading
  | .macroscopicGratingDifferenceNotSinglePathRefutation =>
      PaperFidelity.Separates
        ensembleDifferenceWithoutPathRefutation.MacroscopicDistributionDifference
        ensembleDifferenceWithoutPathRefutation.SingleTrajectoryRefutation
  | .energyTimeResolutionNotObservedTransition =>
      PaperFidelity.Separates resolutionWithoutObservedTime.EnergyTimeResolution
        resolutionWithoutObservedTime.ObservedTransitionTime
  | .fixedPhaseNotDefiniteEnergy =>
      PaperFidelity.Separates fixedPhaseWithoutEnergy.FixedPhase
        fixedPhaseWithoutEnergy.DefiniteEnergy
  | .finiteSubperiodNotDiscreteEnergyMeaning =>
      PaperFidelity.Separates
        finiteIntervalWithoutDiscreteMeaning.FiniteSubperiodMeasurement
        finiteIntervalWithoutDiscreteMeaning.DiscreteEnergyMeaning
  | .lightRackNotAbsentInteractionEnergy =>
      PaperFidelity.Separates lightRackWithInteraction.LightRack
        lightRackWithInteraction.AbsentInteractionEnergy
  | .resonanceCalculationNotProofStageCorrection =>
      PaperFidelity.Separates unqualifiedResonanceCalculation.ResonanceCalculation
        unqualifiedResonanceCalculation.FullyCorrectResonanceAccount

set_option maxRecDepth 500000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | recoilDiscontinuityNotCorrectedMicroscopeMechanism =>
      exact discontinuous_recoil_alone_does_not_supply_corrected_microscope_mechanism
  | disturbanceNotPlanckAccuracyProduct =>
      exact disturbance_alone_does_not_imply_accuracy_product
  | positiveMagnitudesNotQualitativeOrderRelation =>
      exact
        ⟨⟨positive_magnitudes_do_not_supply_selected_order_relation.1,
            positive_magnitudes_do_not_supply_selected_order_relation.2.1,
            positive_magnitudes_do_not_supply_selected_order_relation.2.2.1⟩,
          positive_magnitudes_do_not_supply_selected_order_relation.2.2.2⟩
  | microscopeResultNotSelectedGaussianRelation =>
      exact microscope_and_selected_gaussian_results_are_logically_independent.1
  | selectedGaussianRelationNotMicroscopeResult =>
      exact microscope_and_selected_gaussian_results_are_logically_independent.2
  | namedGaussianResultNotPrintedEquationSix =>
      exact
        ⟨named_selected_gaussian_relation_does_not_supply_equation_six_accuracy_product.1,
          named_selected_gaussian_relation_does_not_supply_equation_six_accuracy_product.2.2.2.2⟩
  | selectedGaussianNotUniversalStateTheorem =>
      exact selected_gaussian_equality_does_not_imply_universal_state_theorem
  | exactConservationNotCompletePresentKnowledge =>
      exact exact_conservation_does_not_supply_complete_present_knowledge
  | statisticalPredictionNotObjectiveChance =>
      exact statistical_prediction_does_not_establish_objective_chance
  | microscopicArgumentNotAutomaticMacroscopicTransfer =>
      exact microscopic_argument_does_not_automatically_transfer_to_macroscopic
  | stationaryEnsembleNotUndisturbedOrbit =>
      exact ensemble_distribution_does_not_supply_undisturbed_stationary_orbit
  | oneExactQuantityNotAllQuantitiesExact =>
      exact one_exact_quantity_does_not_make_every_quantity_exact
  | coherentCompositionNotIntermediateMeasurement =>
      exact coherent_composition_does_not_supply_intermediate_measurement_phase_loss
  | highExcitationNotDirectClassicalOrbit =>
      exact high_excitation_does_not_supply_direct_classical_orbit
  | classicalPacketCenterNotAbsentSpreading =>
      exact classical_packet_centre_does_not_eliminate_packet_spreading
  | macroscopicGratingDifferenceNotSinglePathRefutation =>
      exact macroscopic_distribution_difference_does_not_refute_one_classical_path
  | energyTimeResolutionNotObservedTransition =>
      exact energy_time_resolution_does_not_supply_an_observed_transition_time
  | fixedPhaseNotDefiniteEnergy =>
      exact fixed_phase_does_not_supply_definite_energy
  | finiteSubperiodNotDiscreteEnergyMeaning =>
      exact finite_measurement_interval_does_not_supply_discrete_energy_meaning
  | lightRackNotAbsentInteractionEnergy =>
      exact light_rack_does_not_erase_rotor_rack_interaction_energy
  | resonanceCalculationNotProofStageCorrection =>
      exact resonance_calculation_does_not_override_proof_stage_correction

theorem fidelity_certificate
    {T : HeisenbergTypes}
    (context : SemanticContext T)
    (microscope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (kinematics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalKinematics)
    (energyTime :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .energyTimeMeasurement)
    (gaussian :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selectedGaussian)
    (valueContext :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalValueContext)
    (transition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sequentialTransition)
    (distinction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalGaussianDistinction)
    (highExcitation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (trajectory :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedObservationTrajectory)
    (freePacket :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freePacketSpreading)
    (grating :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gratingClassicality)
    (jumpTime :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .jumpTimeResolution)
    (causality :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalityAndDescription)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .addendumAndScope)
    (resonance :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedResonanceFluorescence)
    (weakQuantization :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .weakQuantization)
    (rotor :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coupledRotorDistinction)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | operationalMicroscope => exact microscope
  | operationalKinematics => exact kinematics
  | energyTimeMeasurement => exact energyTime
  | selectedGaussian => exact gaussian
  | experimentalValueContext => exact valueContext
  | sequentialTransition => exact transition
  | operationalGaussianDistinction => exact distinction
  | highExcitationClassicalLimit => exact highExcitation
  | repeatedObservationTrajectory => exact trajectory
  | freePacketSpreading => exact freePacket
  | gratingClassicality => exact grating
  | jumpTimeResolution => exact jumpTime
  | causalityAndDescription => exact causality
  | addendumAndScope => exact scope
  | qualifiedResonanceFluorescence => exact resonance
  | weakQuantization => exact weakQuantization
  | coupledRotorDistinction => exact rotor
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.Heisenberg1927
