import PhysicsLogic.Papers.EinsteinSpecialRelativity1905
import PhysicsLogic.Papers.EinsteinSpecialRelativity1905.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Einstein 1905

Every source-map atom is interpreted by paper-local special-relativity
semantics. Every declared route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinSpecialRelativity1905

open PhysicsLogic.Logic

structure SemanticContext (T : EinsteinTypes) where
  framework : SpecialRelativityContext T

namespace SemanticContext

variable {T : EinsteinTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .postulateSetup => context.framework.PostulateSetup
  | .synchronizationSetup => context.framework.SynchronizationSetup
  | .synchronizationDefinitionNecessity =>
      context.framework.SynchronizationDefinitionNecessity
  | .synchronizationCalculation =>
      context.framework.SynchronizationCalculation
  | .synchronizedFrameTime =>
      context.framework.EstablishedSynchronizedFrameTime
  | .simultaneityCalculation =>
      context.framework.RelativityOfSimultaneityCalculation
  | .relativeSimultaneity =>
      context.framework.EstablishedRelativityOfSimultaneity
  | .kinematicCalculation =>
      context.framework.KinematicTransformationCalculation
  | .noPreferredFrameBridge => context.framework.NoPreferredFrameBridge
  | .lorentzKinematics => context.framework.EstablishedLorentzKinematics
  | .bodyRestSetup =>
      context.framework.bodyAtRestIn context.framework.selectedBody
        context.framework.movingFrame
  | .restLengthSetup =>
      context.framework.restLengthAt context.framework.selectedBody
        context.framework.restLength context.framework.movingFrame
  | .lengthClockCalculation => context.framework.LengthAndClockCalculation
  | .lengthClockEffects => context.framework.EstablishedLengthAndClockEffects
  | .firstVelocityBelowLight =>
      context.framework.subluminalAt context.framework.relativeVelocity
        context.framework.invariantLightVelocity
  | .secondVelocityBelowLight =>
      context.framework.subluminalAt context.framework.secondaryVelocity
        context.framework.invariantLightVelocity
  | .velocityCalculation => context.framework.VelocityCompositionCalculation
  | .velocityComposition =>
      context.framework.EstablishedVelocityComposition
  | .stationaryMaxwellEquations =>
      context.framework.maxwellHertzEquationsAt
        context.framework.stationaryField context.framework.stationaryFrame
          context.framework.selectedRegime
  | .electromagneticCalculation =>
      context.framework.ElectromagneticTransformationCalculation
  | .electromagneticCovariance =>
      context.framework.EstablishedElectromagneticCovariance
  | .planeWaveSetup =>
      context.framework.planeWaveAt context.framework.selectedWave
        context.framework.stationaryField context.framework.stationaryFrame
  | .opticalCalculation => context.framework.OpticalCalculation
  | .opticalTransformation =>
      context.framework.EstablishedOpticalTransformation
  | .stationaryLightEnergy =>
      context.framework.lightComplexEnergyAt context.framework.selectedWave
        context.framework.stationaryLightEnergy context.framework.stationaryFrame
  | .energyPressureCalculation =>
      context.framework.LightEnergyAndPressureCalculation
  | .lightEnergyAndPressure =>
      context.framework.EstablishedLightEnergyAndPressure
  | .chargeDistributionSetup =>
      context.framework.chargeDistributionAt
        context.framework.selectedChargeDistribution
          context.framework.stationaryFrame context.framework.selectedRegime
  | .stationaryTotalCharge =>
      context.framework.totalChargeAt context.framework.selectedChargeDistribution
        context.framework.selectedCharge context.framework.stationaryFrame
  | .chargeCurrentCalculation => context.framework.ChargeCurrentCalculation
  | .chargeCurrentCovariance =>
      context.framework.EstablishedChargeCurrentCovariance
  | .slowElectronSetup =>
      context.framework.slowlyAcceleratedElectronAt
        context.framework.selectedElectron context.framework.selectedRegime
  | .electronRestLaw =>
      context.framework.electronAtRestLawAt context.framework.selectedElectron
        context.framework.electronRestMass context.framework.electronForce
          context.framework.movingFrame
  | .electronCalculation => context.framework.ElectronDynamicsCalculation
  | .electronDynamics => context.framework.EstablishedElectronDynamics
  | .completePaperConclusions =>
      SpecialRelativityContext.PaperConclusions context.framework

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem synchronization_route_is_semantically_realized
    (context : SemanticContext T)
    (postulates : context.framework.PostulateSetup)
    (setup : context.framework.SynchronizationSetup)
    (necessity : context.framework.SynchronizationDefinitionNecessity)
    (calculation : context.framework.SynchronizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .synchronization := by
  have stepsSound :
      argument.StepsSound context.interpretAtom synchronizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePostulates, .stateSynchronizationSetup,
        .stateSynchronizationDefinitionNecessity,
        .calculateSynchronization, .deriveSynchronizedTime]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePostulates
        .postulateSetup .postulateSetup (by decide) (by rfl) postulates
    · exact certifyPremiseFreeAtomStep context .stateSynchronizationSetup
        .synchronizationSetup .synchronizationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateSynchronizationDefinitionNecessity
          .synchronizationDefinitionNecessity
          .synchronizationDefinitionNecessity
          (by decide) (by rfl) necessity
    · exact certifyPremiseFreeAtomStep context .calculateSynchronization
        .synchronizationCalculation .synchronizationCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSynchronizedTime
          [.postulateSetup, .synchronizationSetup,
            .synchronizationDefinitionNecessity, .synchronizationCalculation]
          .synchronizedFrameTime (by decide) (by decide)
      intro premises
      have selectedPostulates :=
        atomOfPremiseIn context premises .postulateSetup
          .postulateSetup (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .synchronizationSetup
          .synchronizationSetup (by simp) (by rfl)
      have selectedNecessity :=
        atomOfPremiseIn context premises .synchronizationDefinitionNecessity
          .synchronizationDefinitionNecessity (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .synchronizationCalculation
          .synchronizationCalculation (by simp) (by rfl)
      exact atomClaim context .synchronizedFrameTime
        .synchronizedFrameTime (by rfl)
          (context.framework
            |>.light_round_trip_defines_synchronized_distant_time
              selectedPostulates selectedSetup selectedNecessity
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds synchronizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .synchronization synchronizationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem simultaneity_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (calculation : context.framework.RelativityOfSimultaneityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeSimultaneity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom simultaneityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimultaneityCalculation, .deriveRelativeSimultaneity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateSimultaneityCalculation .simultaneityCalculation
          .simultaneityCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRelativeSimultaneity
          [.synchronizedFrameTime, .simultaneityCalculation]
          .relativeSimultaneity (by decide) (by decide)
      intro premises
      have selectedSynchronized :=
        atomOfPremiseIn context premises .synchronizedFrameTime
          .synchronizedFrameTime (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .simultaneityCalculation
          .simultaneityCalculation (by simp) (by rfl)
      exact atomClaim context .relativeSimultaneity .relativeSimultaneity
        (by rfl)
          (context.framework
            |>.moving_rod_clock_comparison_establishes_relative_simultaneity
              selectedSynchronized selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds simultaneityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.synchronization]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ synchronizationCertificate
  exact certifyRoute context .relativeSimultaneity simultaneityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem kinematics_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (calculation : context.framework.KinematicTransformationCalculation)
    (bridge : context.framework.NoPreferredFrameBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lorentzKinematics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom kinematicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKinematicCalculation, .stateNoPreferredFrameBridge,
        .deriveLorentzKinematics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateKinematicCalculation
        .kinematicCalculation .kinematicCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .stateNoPreferredFrameBridge .noPreferredFrameBridge
          .noPreferredFrameBridge
          (by decide) (by rfl) bridge
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLorentzKinematics
          [.postulateSetup, .kinematicCalculation, .noPreferredFrameBridge]
          .lorentzKinematics (by decide) (by decide)
      intro premises
      have selectedPostulates :=
        atomOfPremiseIn context premises .postulateSetup
          .postulateSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .kinematicCalculation
          .kinematicCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremiseIn context premises .noPreferredFrameBridge
          .noPreferredFrameBridge (by simp) (by rfl)
      exact atomClaim context .lorentzKinematics .lorentzKinematics
        (by rfl)
          (context.framework
            |>.postulates_and_linear_calculation_establish_lorentz_kinematics
              selectedPostulates selectedCalculation selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kinematicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.synchronization]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ synchronizationCertificate
  exact certifyRoute context .lorentzKinematics kinematicsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem length_clock_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (bodyRest : context.framework.bodyAtRestIn context.framework.selectedBody
      context.framework.movingFrame)
    (restLength : context.framework.restLengthAt context.framework.selectedBody
      context.framework.restLength context.framework.movingFrame)
    (calculation : context.framework.LengthAndClockCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lengthAndClockEffects := by
  have stepsSound :
      argument.StepsSound context.interpretAtom lengthClockRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBodyRest, .stateRestLength, .calculateLengthAndClockEffects,
        .deriveLengthAndClockEffects]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateBodyRest
        .bodyRestSetup .bodyRestSetup (by decide) (by rfl) bodyRest
    · exact certifyPremiseFreeAtomStep context .stateRestLength
        .restLengthSetup .restLengthSetup
          (by decide) (by rfl) restLength
    · exact certifyPremiseFreeAtomStep context
        .calculateLengthAndClockEffects .lengthClockCalculation
          .lengthClockCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLengthAndClockEffects
          [.lorentzKinematics, .bodyRestSetup, .restLengthSetup,
            .lengthClockCalculation]
          .lengthClockEffects (by decide) (by decide)
      intro premises
      have selectedKinematics :=
        atomOfPremiseIn context premises .lorentzKinematics
          .lorentzKinematics (by simp) (by rfl)
      have selectedBodyRest :=
        atomOfPremiseIn context premises .bodyRestSetup
          .bodyRestSetup (by simp) (by rfl)
      have selectedRestLength :=
        atomOfPremiseIn context premises .restLengthSetup
          .restLengthSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .lengthClockCalculation
          .lengthClockCalculation (by simp) (by rfl)
      exact atomClaim context .lengthClockEffects .lengthClockEffects
        (by rfl)
          (context.framework
            |>.lorentz_kinematics_yields_length_and_clock_effects
              selectedKinematics selectedBodyRest selectedRestLength
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lengthClockRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .lengthAndClockEffects lengthClockRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem velocity_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (firstBelow : context.framework.subluminalAt
      context.framework.relativeVelocity context.framework.invariantLightVelocity)
    (secondBelow : context.framework.subluminalAt
      context.framework.secondaryVelocity context.framework.invariantLightVelocity)
    (calculation : context.framework.VelocityCompositionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityComposition := by
  have stepsSound :
      argument.StepsSound context.interpretAtom velocityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFirstVelocityBound, .stateSecondVelocityBound,
        .calculateVelocityComposition, .deriveVelocityComposition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFirstVelocityBound
        .firstVelocityBelowLight .firstVelocityBelowLight
          (by decide) (by rfl) firstBelow
    · exact certifyPremiseFreeAtomStep context .stateSecondVelocityBound
        .secondVelocityBelowLight .secondVelocityBelowLight
          (by decide) (by rfl) secondBelow
    · exact certifyPremiseFreeAtomStep context .calculateVelocityComposition
        .velocityCalculation .velocityCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVelocityComposition
          [.lorentzKinematics, .firstVelocityBelowLight,
            .secondVelocityBelowLight, .velocityCalculation]
          .velocityComposition (by decide) (by decide)
      intro premises
      have selectedKinematics :=
        atomOfPremiseIn context premises .lorentzKinematics
          .lorentzKinematics (by simp) (by rfl)
      have selectedFirst :=
        atomOfPremiseIn context premises .firstVelocityBelowLight
          .firstVelocityBelowLight (by simp) (by rfl)
      have selectedSecond :=
        atomOfPremiseIn context premises .secondVelocityBelowLight
          .secondVelocityBelowLight (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .velocityCalculation
          .velocityCalculation (by simp) (by rfl)
      exact atomClaim context .velocityComposition .velocityComposition
        (by rfl)
          (context.framework
            |>.lorentz_transform_composition_preserves_the_speed_bound
              selectedKinematics selectedFirst selectedSecond
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds velocityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .velocityComposition velocityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem electromagnetic_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (maxwell : context.framework.maxwellHertzEquationsAt
      context.framework.stationaryField context.framework.stationaryFrame
        context.framework.selectedRegime)
    (calculation :
      context.framework.ElectromagneticTransformationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticCovariance := by
  have stepsSound :
      argument.StepsSound context.interpretAtom electromagneticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationaryMaxwellEquations, .calculateFieldTransformation,
        .deriveElectromagneticCovariance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateStationaryMaxwellEquations .stationaryMaxwellEquations
          .stationaryMaxwellEquations
          (by decide) (by rfl) maxwell
    · exact certifyPremiseFreeAtomStep context
        .calculateFieldTransformation .electromagneticCalculation
          .electromagneticCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveElectromagneticCovariance
          [.lorentzKinematics, .stationaryMaxwellEquations,
            .electromagneticCalculation]
          .electromagneticCovariance (by decide) (by decide)
      intro premises
      have selectedKinematics :=
        atomOfPremiseIn context premises .lorentzKinematics
          .lorentzKinematics (by simp) (by rfl)
      have selectedMaxwell :=
        atomOfPremiseIn context premises .stationaryMaxwellEquations
          .stationaryMaxwellEquations (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .electromagneticCalculation
          .electromagneticCalculation (by simp) (by rfl)
      exact atomClaim context .electromagneticCovariance
        .electromagneticCovariance (by rfl)
          (context.framework
            |>.field_transformation_removes_magnet_conductor_asymmetry
              selectedKinematics selectedMaxwell selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds electromagneticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .electromagneticCovariance electromagneticRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem optical_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electromagneticCovariance)
    (wave : context.framework.planeWaveAt context.framework.selectedWave
      context.framework.stationaryField context.framework.stationaryFrame)
    (calculation : context.framework.OpticalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .opticalTransformation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom opticalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePlaneWave, .calculateOptics, .deriveOpticalTransformation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePlaneWave
        .planeWaveSetup .planeWaveSetup (by decide) (by rfl) wave
    · exact certifyPremiseFreeAtomStep context .calculateOptics
        .opticalCalculation .opticalCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOpticalTransformation
          [.electromagneticCovariance, .planeWaveSetup, .opticalCalculation]
          .opticalTransformation (by decide) (by decide)
      intro premises
      have selectedElectromagnetism :=
        atomOfPremiseIn context premises .electromagneticCovariance
          .electromagneticCovariance (by simp) (by rfl)
      have selectedWave :=
        atomOfPremiseIn context premises .planeWaveSetup
          .planeWaveSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .opticalCalculation
          .opticalCalculation (by simp) (by rfl)
      exact atomClaim context .opticalTransformation .opticalTransformation
        (by rfl)
          (context.framework
            |>.transformed_plane_wave_yields_doppler_aberration_and_amplitude
              selectedElectromagnetism selectedWave selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds opticalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.electromagneticCovariance, .lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact electromagneticCertificate
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .opticalTransformation opticalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem energy_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electromagneticCovariance)
    (opticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .opticalTransformation)
    (stationaryEnergy : context.framework.lightComplexEnergyAt
      context.framework.selectedWave context.framework.stationaryLightEnergy
        context.framework.stationaryFrame)
    (calculation : context.framework.LightEnergyAndPressureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightEnergyAndPressure := by
  have stepsSound :
      argument.StepsSound context.interpretAtom energyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationaryLightEnergy, .calculateEnergyAndPressure,
        .deriveLightEnergyAndPressure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateStationaryLightEnergy .stationaryLightEnergy
          .stationaryLightEnergy
          (by decide) (by rfl) stationaryEnergy
    · exact certifyPremiseFreeAtomStep context
        .calculateEnergyAndPressure .energyPressureCalculation
          .energyPressureCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLightEnergyAndPressure
          [.opticalTransformation, .stationaryLightEnergy,
            .energyPressureCalculation]
          .lightEnergyAndPressure (by decide) (by decide)
      intro premises
      have selectedOptics :=
        atomOfPremiseIn context premises .opticalTransformation
          .opticalTransformation (by simp) (by rfl)
      have selectedEnergy :=
        atomOfPremiseIn context premises .stationaryLightEnergy
          .stationaryLightEnergy (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .energyPressureCalculation
          .energyPressureCalculation (by simp) (by rfl)
      exact atomClaim context .lightEnergyAndPressure .lightEnergyAndPressure
        (by rfl)
          (context.framework
            |>.optical_transform_and_energy_balance_yield_radiation_pressure
              selectedOptics selectedEnergy selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.opticalTransformation, .electromagneticCovariance,
        .lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact opticalCertificate
    · exact electromagneticCertificate
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .lightEnergyAndPressure energyRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem charge_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electromagneticCovariance)
    (distribution : context.framework.chargeDistributionAt
      context.framework.selectedChargeDistribution
        context.framework.stationaryFrame context.framework.selectedRegime)
    (charge : context.framework.totalChargeAt
      context.framework.selectedChargeDistribution context.framework.selectedCharge
        context.framework.stationaryFrame)
    (calculation : context.framework.ChargeCurrentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeCurrentCovariance := by
  have stepsSound :
      argument.StepsSound context.interpretAtom chargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargeDistribution, .stateStationaryCharge,
        .calculateChargeAndCurrent, .deriveChargeCurrentCovariance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateChargeDistribution
        .chargeDistributionSetup .chargeDistributionSetup
          (by decide) (by rfl) distribution
    · exact certifyPremiseFreeAtomStep context .stateStationaryCharge
        .stationaryTotalCharge .stationaryTotalCharge
          (by decide) (by rfl) charge
    · exact certifyPremiseFreeAtomStep context .calculateChargeAndCurrent
        .chargeCurrentCalculation .chargeCurrentCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveChargeCurrentCovariance
          [.electromagneticCovariance, .chargeDistributionSetup,
            .stationaryTotalCharge, .chargeCurrentCalculation]
          .chargeCurrentCovariance (by decide) (by decide)
      intro premises
      have selectedElectromagnetism :=
        atomOfPremiseIn context premises .electromagneticCovariance
          .electromagneticCovariance (by simp) (by rfl)
      have selectedDistribution :=
        atomOfPremiseIn context premises .chargeDistributionSetup
          .chargeDistributionSetup (by simp) (by rfl)
      have selectedCharge :=
        atomOfPremiseIn context premises .stationaryTotalCharge
          .stationaryTotalCharge (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .chargeCurrentCalculation
          .chargeCurrentCalculation (by simp) (by rfl)
      exact atomClaim context .chargeCurrentCovariance
        .chargeCurrentCovariance (by rfl)
          (context.framework
            |>.transformed_convection_current_preserves_total_charge
              selectedElectromagnetism selectedDistribution selectedCharge
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chargeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.electromagneticCovariance, .lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact electromagneticCertificate
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .chargeCurrentCovariance chargeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem electron_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electromagneticCovariance)
    (slow : context.framework.slowlyAcceleratedElectronAt
      context.framework.selectedElectron context.framework.selectedRegime)
    (restLaw : context.framework.electronAtRestLawAt
      context.framework.selectedElectron context.framework.electronRestMass
        context.framework.electronForce context.framework.movingFrame)
    (calculation : context.framework.ElectronDynamicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electronDynamics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom electronRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSlowElectron, .stateElectronRestLaw,
        .calculateElectronDynamics, .deriveElectronDynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSlowElectron
        .slowElectronSetup .slowElectronSetup
          (by decide) (by rfl) slow
    · exact certifyPremiseFreeAtomStep context .stateElectronRestLaw
        .electronRestLaw .electronRestLaw
          (by decide) (by rfl) restLaw
    · exact certifyPremiseFreeAtomStep context .calculateElectronDynamics
        .electronCalculation .electronCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveElectronDynamics
          [.electromagneticCovariance, .slowElectronSetup, .electronRestLaw,
            .electronCalculation]
          .electronDynamics (by decide) (by decide)
      intro premises
      have selectedElectromagnetism :=
        atomOfPremiseIn context premises .electromagneticCovariance
          .electromagneticCovariance (by simp) (by rfl)
      have selectedSlow :=
        atomOfPremiseIn context premises .slowElectronSetup
          .slowElectronSetup (by simp) (by rfl)
      have selectedRestLaw :=
        atomOfPremiseIn context premises .electronRestLaw
          .electronRestLaw (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .electronCalculation
          .electronCalculation (by simp) (by rfl)
      exact atomClaim context .electronDynamics .electronDynamics
        (by rfl)
          (context.framework
            |>.rest_frame_law_and_transform_yield_relativistic_electron_dynamics
              selectedElectromagnetism selectedSlow selectedRestLaw
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds electronRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.electromagneticCovariance, .lorentzKinematics, .synchronization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact electromagneticCertificate
    · exact kinematicsCertificate
    · exact synchronizationCertificate
  exact certifyRoute context .electronDynamics electronRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (synchronizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .synchronization)
    (simultaneityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeSimultaneity)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lorentzKinematics)
    (lengthCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lengthAndClockEffects)
    (velocityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .velocityComposition)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electromagneticCovariance)
    (opticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .opticalTransformation)
    (energyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lightEnergyAndPressure)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chargeCurrentCovariance)
    (electronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .electronDynamics) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompletePaper
        [.synchronizedFrameTime, .relativeSimultaneity, .lorentzKinematics,
          .lengthClockEffects, .velocityComposition,
          .electromagneticCovariance, .opticalTransformation,
          .lightEnergyAndPressure, .chargeCurrentCovariance,
          .electronDynamics]
        .completePaperConclusions (by decide) (by decide)
    intro premises
    have selectedSynchronized :=
      atomOfPremiseIn context premises .synchronizedFrameTime
        .synchronizedFrameTime (by simp) (by rfl)
    have selectedSimultaneity :=
      atomOfPremiseIn context premises .relativeSimultaneity
        .relativeSimultaneity (by simp) (by rfl)
    have selectedKinematics :=
      atomOfPremiseIn context premises .lorentzKinematics
        .lorentzKinematics (by simp) (by rfl)
    have selectedLengths :=
      atomOfPremiseIn context premises .lengthClockEffects
        .lengthClockEffects (by simp) (by rfl)
    have selectedVelocities :=
      atomOfPremiseIn context premises .velocityComposition
        .velocityComposition (by simp) (by rfl)
    have selectedFields :=
      atomOfPremiseIn context premises .electromagneticCovariance
        .electromagneticCovariance (by simp) (by rfl)
    have selectedOptics :=
      atomOfPremiseIn context premises .opticalTransformation
        .opticalTransformation (by simp) (by rfl)
    have selectedEnergy :=
      atomOfPremiseIn context premises .lightEnergyAndPressure
        .lightEnergyAndPressure (by simp) (by rfl)
    have selectedCharges :=
      atomOfPremiseIn context premises .chargeCurrentCovariance
        .chargeCurrentCovariance (by simp) (by rfl)
    have selectedElectron :=
      atomOfPremiseIn context premises .electronDynamics
        .electronDynamics (by simp) (by rfl)
    have selectedResult :
        SpecialRelativityContext.PaperConclusions context.framework :=
      { synchronizedFrameTime := selectedSynchronized
        relativeSimultaneity := selectedSimultaneity
        lorentzKinematics := selectedKinematics
        lengthAndClockEffects := selectedLengths
        velocityComposition := selectedVelocities
        electromagneticCovariance := selectedFields
        opticalTransformation := selectedOptics
        lightEnergyAndPressure := selectedEnergy
        chargeCurrentCovariance := selectedCharges
        electronDynamics := selectedElectron }
    exact atomClaim context .completePaperConclusions
      .completePaperConclusions (by rfl) selectedResult
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.synchronization, .relativeSimultaneity, .lorentzKinematics,
        .lengthAndClockEffects, .velocityComposition,
        .electromagneticCovariance, .opticalTransformation,
        .lightEnergyAndPressure, .chargeCurrentCovariance, .electronDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact synchronizationCertificate
    · exact simultaneityCertificate
    · exact kinematicsCertificate
    · exact lengthCertificate
    · exact velocityCertificate
    · exact electromagneticCertificate
    · exact opticalCertificate
    · exact energyCertificate
    · exact chargeCertificate
    · exact electronCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Einstein 1905 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (postulates : context.framework.PostulateSetup)
    (synchronizationSetup : context.framework.SynchronizationSetup)
    (synchronizationNecessity :
      context.framework.SynchronizationDefinitionNecessity)
    (synchronizationCalculation :
      context.framework.SynchronizationCalculation)
    (simultaneityCalculation :
      context.framework.RelativityOfSimultaneityCalculation)
    (kinematicsCalculation :
      context.framework.KinematicTransformationCalculation)
    (noPreferredFrameBridge : context.framework.NoPreferredFrameBridge)
    (bodyRest : context.framework.bodyAtRestIn context.framework.selectedBody
      context.framework.movingFrame)
    (restLength : context.framework.restLengthAt context.framework.selectedBody
      context.framework.restLength context.framework.movingFrame)
    (lengthCalculation : context.framework.LengthAndClockCalculation)
    (firstBelow : context.framework.subluminalAt
      context.framework.relativeVelocity context.framework.invariantLightVelocity)
    (secondBelow : context.framework.subluminalAt
      context.framework.secondaryVelocity context.framework.invariantLightVelocity)
    (velocityCalculation : context.framework.VelocityCompositionCalculation)
    (maxwell : context.framework.maxwellHertzEquationsAt
      context.framework.stationaryField context.framework.stationaryFrame
        context.framework.selectedRegime)
    (electromagneticCalculation :
      context.framework.ElectromagneticTransformationCalculation)
    (wave : context.framework.planeWaveAt context.framework.selectedWave
      context.framework.stationaryField context.framework.stationaryFrame)
    (opticalCalculation : context.framework.OpticalCalculation)
    (stationaryEnergy : context.framework.lightComplexEnergyAt
      context.framework.selectedWave context.framework.stationaryLightEnergy
        context.framework.stationaryFrame)
    (energyCalculation : context.framework.LightEnergyAndPressureCalculation)
    (distribution : context.framework.chargeDistributionAt
      context.framework.selectedChargeDistribution
        context.framework.stationaryFrame context.framework.selectedRegime)
    (charge : context.framework.totalChargeAt
      context.framework.selectedChargeDistribution context.framework.selectedCharge
        context.framework.stationaryFrame)
    (chargeCalculation : context.framework.ChargeCurrentCalculation)
    (slow : context.framework.slowlyAcceleratedElectronAt
      context.framework.selectedElectron context.framework.selectedRegime)
    (restLaw : context.framework.electronAtRestLawAt
      context.framework.selectedElectron context.framework.electronRestMass
        context.framework.electronForce context.framework.movingFrame)
    (electronCalculation : context.framework.ElectronDynamicsCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have synchronizationCertificate :=
    synchronization_route_is_semantically_realized context postulates
      synchronizationSetup synchronizationNecessity synchronizationCalculation
  have simultaneityCertificate :=
    simultaneity_route_is_semantically_realized context
      synchronizationCertificate simultaneityCalculation
  have kinematicsCertificate :=
    kinematics_route_is_semantically_realized context
      synchronizationCertificate kinematicsCalculation noPreferredFrameBridge
  have lengthCertificate :=
    length_clock_route_is_semantically_realized context
      synchronizationCertificate kinematicsCertificate bodyRest restLength
        lengthCalculation
  have velocityCertificate :=
    velocity_route_is_semantically_realized context synchronizationCertificate
      kinematicsCertificate firstBelow secondBelow velocityCalculation
  have electromagneticCertificate :=
    electromagnetic_route_is_semantically_realized context
      synchronizationCertificate kinematicsCertificate maxwell
        electromagneticCalculation
  have opticalCertificate :=
    optical_route_is_semantically_realized context synchronizationCertificate
      kinematicsCertificate electromagneticCertificate wave opticalCalculation
  have energyCertificate :=
    energy_route_is_semantically_realized context synchronizationCertificate
      kinematicsCertificate electromagneticCertificate opticalCertificate
        stationaryEnergy energyCalculation
  have chargeCertificate :=
    charge_route_is_semantically_realized context synchronizationCertificate
      kinematicsCertificate electromagneticCertificate distribution charge
        chargeCalculation
  have electronCertificate :=
    electron_route_is_semantically_realized context synchronizationCertificate
      kinematicsCertificate electromagneticCertificate slow restLaw
        electronCalculation
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context
      synchronizationCertificate simultaneityCertificate kinematicsCertificate
        lengthCertificate velocityCertificate electromagneticCertificate
          opticalCertificate energyCertificate chargeCertificate
            electronCertificate
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (postulates : context.framework.PostulateSetup)
    (synchronizationSetup : context.framework.SynchronizationSetup)
    (synchronizationNecessity :
      context.framework.SynchronizationDefinitionNecessity)
    (synchronizationCalculation :
      context.framework.SynchronizationCalculation)
    (simultaneityCalculation :
      context.framework.RelativityOfSimultaneityCalculation)
    (kinematicsCalculation :
      context.framework.KinematicTransformationCalculation)
    (noPreferredFrameBridge : context.framework.NoPreferredFrameBridge)
    (bodyRest : context.framework.bodyAtRestIn context.framework.selectedBody
      context.framework.movingFrame)
    (restLength : context.framework.restLengthAt context.framework.selectedBody
      context.framework.restLength context.framework.movingFrame)
    (lengthCalculation : context.framework.LengthAndClockCalculation)
    (firstBelow : context.framework.subluminalAt
      context.framework.relativeVelocity context.framework.invariantLightVelocity)
    (secondBelow : context.framework.subluminalAt
      context.framework.secondaryVelocity context.framework.invariantLightVelocity)
    (velocityCalculation : context.framework.VelocityCompositionCalculation)
    (maxwell : context.framework.maxwellHertzEquationsAt
      context.framework.stationaryField context.framework.stationaryFrame
        context.framework.selectedRegime)
    (electromagneticCalculation :
      context.framework.ElectromagneticTransformationCalculation)
    (wave : context.framework.planeWaveAt context.framework.selectedWave
      context.framework.stationaryField context.framework.stationaryFrame)
    (opticalCalculation : context.framework.OpticalCalculation)
    (stationaryEnergy : context.framework.lightComplexEnergyAt
      context.framework.selectedWave context.framework.stationaryLightEnergy
        context.framework.stationaryFrame)
    (energyCalculation : context.framework.LightEnergyAndPressureCalculation)
    (distribution : context.framework.chargeDistributionAt
      context.framework.selectedChargeDistribution
        context.framework.stationaryFrame context.framework.selectedRegime)
    (charge : context.framework.totalChargeAt
      context.framework.selectedChargeDistribution context.framework.selectedCharge
        context.framework.stationaryFrame)
    (chargeCalculation : context.framework.ChargeCurrentCalculation)
    (slow : context.framework.slowlyAcceleratedElectronAt
      context.framework.selectedElectron context.framework.selectedRegime)
    (restLaw : context.framework.electronAtRestLawAt
      context.framework.selectedElectron context.framework.electronRestMass
        context.framework.electronForce context.framework.movingFrame)
    (electronCalculation : context.framework.ElectronDynamicsCalculation) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context postulates
      synchronizationSetup synchronizationNecessity synchronizationCalculation
        simultaneityCalculation kinematicsCalculation noPreferredFrameBridge
          bodyRest restLength lengthCalculation firstBelow secondBelow
            velocityCalculation maxwell electromagneticCalculation wave
              opticalCalculation stationaryEnergy energyCalculation
                distribution charge chargeCalculation slow restLaw
                  electronCalculation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.EinsteinSpecialRelativity1905
