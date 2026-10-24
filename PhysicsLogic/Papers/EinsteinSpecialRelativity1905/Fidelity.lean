import PhysicsLogic.Papers.EinsteinSpecialRelativity1905.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Einstein's 1905 Electrodynamics Paper

The independently reviewed ledgers retain operational clock synchronization,
relative simultaneity, Lorentz kinematics and its no-preferred-frame bridge,
rod and clock effects, subluminal velocity addition, transformed Maxwell
equations, optical and energetic consequences, charge/current covariance,
and separately assumed slow-electron dynamics. Physical countermodels
distinguish local clock records, light-cone preservation, covariance,
coordinate normalization, frame-relative contraction, electron force laws,
nonvacuous two-frame setup, and interpretation in an actual physical world.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinSpecialRelativity1905

open PhysicsLogic.Logic

namespace Fidelity

def synchronizedFrameTimeDependencySteps : List StepId :=
  [.deriveSynchronizedTime, .statePostulates,
    .stateSynchronizationSetup, .stateSynchronizationDefinitionNecessity,
    .calculateSynchronization]

def relativeSimultaneityDependencySteps : List StepId :=
  [.deriveRelativeSimultaneity, .deriveSynchronizedTime,
    .statePostulates, .stateSynchronizationSetup,
    .stateSynchronizationDefinitionNecessity, .calculateSynchronization,
    .stateSimultaneityCalculation]

def lorentzKinematicsDependencySteps : List StepId :=
  [.deriveLorentzKinematics, .statePostulates,
    .stateKinematicCalculation, .stateNoPreferredFrameBridge]

def lengthAndClockEffectsDependencySteps : List StepId :=
  [.deriveLengthAndClockEffects, .deriveLorentzKinematics,
    .statePostulates, .stateKinematicCalculation,
    .stateNoPreferredFrameBridge, .stateBodyRest, .stateRestLength,
    .calculateLengthAndClockEffects]

def velocityCompositionDependencySteps : List StepId :=
  [.deriveVelocityComposition, .deriveLorentzKinematics,
    .statePostulates, .stateKinematicCalculation,
    .stateNoPreferredFrameBridge, .stateFirstVelocityBound,
    .stateSecondVelocityBound, .calculateVelocityComposition]

def electromagneticCovarianceDependencySteps : List StepId :=
  [.deriveElectromagneticCovariance, .deriveLorentzKinematics,
    .statePostulates, .stateKinematicCalculation,
    .stateNoPreferredFrameBridge, .stateStationaryMaxwellEquations,
    .calculateFieldTransformation]

def opticalTransformationDependencySteps : List StepId :=
  [.deriveOpticalTransformation, .deriveElectromagneticCovariance,
    .deriveLorentzKinematics, .statePostulates,
    .stateKinematicCalculation, .stateNoPreferredFrameBridge,
    .stateStationaryMaxwellEquations, .calculateFieldTransformation,
    .statePlaneWave, .calculateOptics]

def lightEnergyAndPressureDependencySteps : List StepId :=
  [.deriveLightEnergyAndPressure, .deriveOpticalTransformation,
    .deriveElectromagneticCovariance, .deriveLorentzKinematics,
    .statePostulates, .stateKinematicCalculation,
    .stateNoPreferredFrameBridge, .stateStationaryMaxwellEquations,
    .calculateFieldTransformation, .statePlaneWave, .calculateOptics,
    .stateStationaryLightEnergy, .calculateEnergyAndPressure]

def chargeCurrentCovarianceDependencySteps : List StepId :=
  [.deriveChargeCurrentCovariance, .deriveElectromagneticCovariance,
    .deriveLorentzKinematics, .statePostulates,
    .stateKinematicCalculation, .stateNoPreferredFrameBridge,
    .stateStationaryMaxwellEquations, .calculateFieldTransformation,
    .stateChargeDistribution, .stateStationaryCharge,
    .calculateChargeAndCurrent]

def slowElectronDynamicsDependencySteps : List StepId :=
  [.deriveElectronDynamics, .deriveElectromagneticCovariance,
    .deriveLorentzKinematics, .statePostulates,
    .stateKinematicCalculation, .stateNoPreferredFrameBridge,
    .stateStationaryMaxwellEquations, .calculateFieldTransformation,
    .stateSlowElectron, .stateElectronRestLaw,
    .calculateElectronDynamics]

def completeElectrodynamicsPaperDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveSynchronizedTime, .statePostulates,
    .stateSynchronizationSetup, .stateSynchronizationDefinitionNecessity,
    .calculateSynchronization, .deriveRelativeSimultaneity,
    .stateSimultaneityCalculation, .deriveLorentzKinematics,
    .stateKinematicCalculation, .stateNoPreferredFrameBridge,
    .deriveLengthAndClockEffects, .stateBodyRest, .stateRestLength,
    .calculateLengthAndClockEffects, .deriveVelocityComposition,
    .stateFirstVelocityBound, .stateSecondVelocityBound,
    .calculateVelocityComposition, .deriveElectromagneticCovariance,
    .stateStationaryMaxwellEquations, .calculateFieldTransformation,
    .deriveOpticalTransformation, .statePlaneWave, .calculateOptics,
    .deriveLightEnergyAndPressure, .stateStationaryLightEnergy,
    .calculateEnergyAndPressure, .deriveChargeCurrentCovariance,
    .stateChargeDistribution, .stateStationaryCharge,
    .calculateChargeAndCurrent, .deriveElectronDynamics,
    .stateSlowElectron, .stateElectronRestLaw,
    .calculateElectronDynamics]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .synchronizedFrameTime,
     expectedSteps := synchronizedFrameTimeDependencySteps },
   { claim := .relativeSimultaneity,
     expectedSteps := relativeSimultaneityDependencySteps },
   { claim := .lorentzKinematics,
     expectedSteps := lorentzKinematicsDependencySteps },
   { claim := .lengthClockEffects,
     expectedSteps := lengthAndClockEffectsDependencySteps },
   { claim := .velocityComposition,
     expectedSteps := velocityCompositionDependencySteps },
   { claim := .electromagneticCovariance,
     expectedSteps := electromagneticCovarianceDependencySteps },
   { claim := .opticalTransformation,
     expectedSteps := opticalTransformationDependencySteps },
   { claim := .lightEnergyAndPressure,
     expectedSteps := lightEnergyAndPressureDependencySteps },
   { claim := .chargeCurrentCovariance,
     expectedSteps := chargeCurrentCovarianceDependencySteps },
   { claim := .electronDynamics,
     expectedSteps := slowElectronDynamicsDependencySteps },
   { claim := .completePaperConclusions,
     expectedSteps := completeElectrodynamicsPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .synchronizedFrameTime,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation] },
   { claim := .relativeSimultaneity,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation] },
   { claim := .lorentzKinematics,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .lengthClockEffects,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .definition] },
   { claim := .velocityComposition,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .electromagneticCovariance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .opticalTransformation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .lightEnergyAndPressure,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .chargeCurrentCovariance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .electronDynamics,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .controlledApproximation] },
   { claim := .completePaperConclusions,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .physicalPrinciple,
         .definition, .deferredCalculation, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .synchronization, expectedRoutes := [] },
   { route := .relativeSimultaneity,
     expectedRoutes := [.synchronization] },
   { route := .lorentzKinematics,
     expectedRoutes := [.synchronization] },
   { route := .lengthAndClockEffects,
     expectedRoutes := [.lorentzKinematics] },
   { route := .velocityComposition,
     expectedRoutes := [.lorentzKinematics] },
   { route := .electromagneticCovariance,
     expectedRoutes := [.lorentzKinematics] },
   { route := .opticalTransformation,
     expectedRoutes := [.electromagneticCovariance] },
   { route := .lightEnergyAndPressure,
     expectedRoutes := [.opticalTransformation] },
   { route := .chargeCurrentCovariance,
     expectedRoutes := [.electromagneticCovariance] },
   { route := .electronDynamics,
     expectedRoutes := [.electromagneticCovariance] },
   { route := .completePaper,
     expectedRoutes :=
       [.synchronization, .relativeSimultaneity, .lorentzKinematics,
         .lengthAndClockEffects, .velocityComposition,
         .electromagneticCovariance, .opticalTransformation,
         .lightEnergyAndPressure, .chargeCurrentCovariance,
         .electronDynamics] }]

inductive BoundaryId where
  | localClockReadingsNotDistantSynchronization
  | identicalLocalEndpointsNotUniqueDistantReading
  | lightConePreservationNotUnitCoordinateScale
  | finiteLightSpeedNotNormalizedLorentzMap
  | measuredContractionNotAbsoluteBodyDeformation
  | velocityCompositionNotElectronForceDynamics
  | covarianceAndLightPreservationNotNoPreferredFrame
  | lightPreservationNotElectromagneticLawCovariance
  | lawCovarianceNotLightStructurePreservation
  | oneFrameOutputsNotTwoFrameSetup
  | implicationBridgesNotNonvacuousKinematics
  | establishedKinematicsNotTheoryWorldGrounding
deriving DecidableEq, Repr

open Countermodels
open PhysicsLogic.Framework.InertialFrameKinematicsCountermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .localClockReadingsNotDistantSynchronization =>
      PaperFidelity.Separates
        earlyReflectionClockReadout.HasOrderedLocalRoundTrip
        earlyReflectionClockReadout.HasSymmetricLightExchange
  | .identicalLocalEndpointsNotUniqueDistantReading =>
      PaperFidelity.Separates
        (midpointClockReadout.emissionTimeValue =
            earlyReflectionClockReadout.emissionTimeValue ∧
          midpointClockReadout.returnTimeValue =
            earlyReflectionClockReadout.returnTimeValue)
        (midpointClockReadout.reflectionTimeValue =
          earlyReflectionClockReadout.reflectionTimeValue)
  | .lightConePreservationNotUnitCoordinateScale =>
      PaperFidelity.Separates
        (satisfiesStationarySphericalLightEquation doubledLightConeReport ∧
          satisfiesMovingSphericalLightEquation doubledLightConeReport)
        (hasUnitCoordinateScale doubledLightConeReport)
  | .finiteLightSpeedNotNormalizedLorentzMap =>
      PaperFidelity.Separates
        (0 < doubledLightConeReport.lightSpeed ∧
          satisfiesStationarySphericalLightEquation doubledLightConeReport ∧
            satisfiesMovingSphericalLightEquation doubledLightConeReport)
        (hasUnitCoordinateScale doubledLightConeReport)
  | .measuredContractionNotAbsoluteBodyDeformation =>
      PaperFidelity.Separates
        contractedWithoutAbsoluteDeformation.HasFrameRelativeContraction
        contractedWithoutAbsoluteDeformation.HasAbsoluteBodyDeformation
  | .velocityCompositionNotElectronForceDynamics =>
      PaperFidelity.Separates
        kinematicsWithoutElectronDynamics.HasParallelVelocityComposition
        kinematicsWithoutElectronDynamics.HasSectionTenElectronDynamics
  | .covarianceAndLightPreservationNotNoPreferredFrame =>
      PaperFidelity.Separates
        (covarianceAndLightWithPreferredFrameContext.InertialFrameSetupAt
            covarianceAndLightWithPreferredFrameModel ∧
          covarianceAndLightWithPreferredFrameContext.LawCovarianceAt
            covarianceAndLightWithPreferredFrameModel)
        (covarianceAndLightWithPreferredFrameModel.noPreferredInertialFrameAt
          covarianceAndLightWithPreferredFrameModel.firstFrame
          covarianceAndLightWithPreferredFrameModel.secondFrame
          covarianceAndLightWithPreferredFrameModel.regime)
  | .lightPreservationNotElectromagneticLawCovariance =>
      PaperFidelity.Separates
        (lightPreservingNoncovariantContext.TransformationCalculationAt
          lightPreservingNoncovariantModel)
        (lightPreservingNoncovariantContext.LawCovarianceAt
          lightPreservingNoncovariantModel)
  | .lawCovarianceNotLightStructurePreservation =>
      PaperFidelity.Separates
        (covariantWithoutLightPreservationContext.LawCovarianceAt
          covariantWithoutLightPreservationModel)
        (covariantWithoutLightPreservationModel.preservesLightStructureAt
          covariantWithoutLightPreservationModel.transformation
          covariantWithoutLightPreservationModel.lightStructure
          covariantWithoutLightPreservationModel.regime)
  | .oneFrameOutputsNotTwoFrameSetup =>
      PaperFidelity.Separates
        (collapsedSelectedFramesContext.TransformationCalculationAt
          collapsedSelectedFramesModel)
        (collapsedSelectedFramesContext.InertialFrameSetupAt
          collapsedSelectedFramesModel)
  | .implicationBridgesNotNonvacuousKinematics =>
      PaperFidelity.Separates
        (emptySetupContext.TransformationCalculationAt emptySetupModel ∧
          emptySetupContext.LawCovarianceAt emptySetupModel ∧
            emptySetupContext.NoPreferredFrameBridgeAt emptySetupModel)
        emptySetupModel.NonvacuousInertialFrameKinematicsAt
  | .establishedKinematicsNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (completeRouteContext.EstablishedInertialFrameKinematicsAt
          completeRouteModel)
        (completeRouteContext.TheoryModelGroundingAt
          rejectingBoolInterpretation .selected .selected completeRouteModel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | localClockReadingsNotDistantSynchronization =>
      obtain ⟨_midpoint, roundTrip, _emission, _return, _different,
        _symmetric, notSynchronized⟩ :=
          local_clock_readings_do_not_define_distant_synchronization
      exact ⟨roundTrip, notSynchronized⟩
  | identicalLocalEndpointsNotUniqueDistantReading =>
      obtain ⟨_midpoint, _early, sameEmission, sameReturn, distinct,
        _symmetric, _notSymmetric⟩ :=
          local_clock_readings_do_not_define_distant_synchronization
      exact ⟨⟨sameEmission, sameReturn⟩, distinct⟩
  | lightConePreservationNotUnitCoordinateScale =>
      obtain ⟨_velocity, stationary, moving, notNormalized⟩ :=
        spherical_light_wave_preservation_does_not_fix_unit_coordinate_scale
      exact ⟨⟨stationary, moving⟩, notNormalized⟩
  | finiteLightSpeedNotNormalizedLorentzMap =>
      obtain ⟨positive, stationary, moving, notNormalized⟩ :=
        light_constancy_alone_does_not_supply_the_lorentz_transformation
      exact ⟨⟨positive, stationary, moving⟩, notNormalized⟩
  | measuredContractionNotAbsoluteBodyDeformation =>
      exact measured_length_contraction_is_not_absolute_body_deformation
  | velocityCompositionNotElectronForceDynamics =>
      obtain ⟨composition, _longitudinal, _transverse, notDynamics⟩ :=
        velocity_composition_does_not_supply_electron_dynamics
      exact ⟨composition, notDynamics⟩
  | covarianceAndLightPreservationNotNoPreferredFrame =>
      obtain ⟨setup, _transformation, covariance, preferred, _notRoute⟩ :=
        covariance_and_light_preservation_do_not_exclude_a_preferred_frame
      exact ⟨⟨setup, covariance⟩, preferred⟩
  | lightPreservationNotElectromagneticLawCovariance =>
      obtain ⟨_setup, transformation, notCovariant⟩ :=
        light_structure_preservation_does_not_supply_law_covariance
      exact ⟨transformation, notCovariant⟩
  | lawCovarianceNotLightStructurePreservation =>
      obtain ⟨_setup, covariance, _admissible, _reexpression,
        notPreserved, _notTransformation⟩ :=
          law_covariance_and_reexpression_do_not_supply_light_preservation
      exact ⟨covariance, notPreserved⟩
  | oneFrameOutputsNotTwoFrameSetup =>
      obtain ⟨_sameFrame, transformation, _covariance,
        _noPreference, notSetup, _notRoute⟩ :=
          one_selected_frame_cannot_realize_the_two_frame_route
      exact ⟨transformation, notSetup⟩
  | implicationBridgesNotNonvacuousKinematics =>
      obtain ⟨transformation, covariance, bridge, notNonvacuous⟩ :=
        implication_valued_bridge_without_setup_does_not_exhibit_nonvacuous_inertial_kinematics
      exact ⟨⟨transformation, covariance, bridge⟩, notNonvacuous⟩
  | establishedKinematicsNotTheoryWorldGrounding =>
      exact established_inertial_kinematics_does_not_supply_theory_model_grounding

theorem fidelity_certificate
    {T : EinsteinTypes}
    (context : SemanticContext T)
    (synchronization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .synchronization)
    (simultaneity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeSimultaneity)
    (kinematics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lorentzKinematics)
    (lengthClock : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lengthAndClockEffects)
    (velocity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityComposition)
    (electromagnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticCovariance)
    (optical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .opticalTransformation)
    (energy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightEnergyAndPressure)
    (charge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeCurrentCovariance)
    (electron : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electronDynamics)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | synchronization => exact synchronization
  | relativeSimultaneity => exact simultaneity
  | lorentzKinematics => exact kinematics
  | lengthAndClockEffects => exact lengthClock
  | velocityComposition => exact velocity
  | electromagneticCovariance => exact electromagnetic
  | opticalTransformation => exact optical
  | lightEnergyAndPressure => exact energy
  | chargeCurrentCovariance => exact charge
  | electronDynamics => exact electron
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.EinsteinSpecialRelativity1905
