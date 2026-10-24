import PhysicsLogic.Logic.Route

/-!
# Einstein 1905 Special Relativity Source Map

This auxiliary module records the provenance and order of the original
paper's argument. Physical semantics are defined in
`PhysicsLogic.Papers.EinsteinSpecialRelativity1905`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinSpecialRelativity1905

open PhysicsLogic.Logic

inductive Atom where
  | postulateSetup
  | synchronizationSetup
  | synchronizationDefinitionNecessity
  | synchronizationCalculation
  | synchronizedFrameTime
  | simultaneityCalculation
  | relativeSimultaneity
  | kinematicCalculation
  | noPreferredFrameBridge
  | lorentzKinematics
  | bodyRestSetup
  | restLengthSetup
  | lengthClockCalculation
  | lengthClockEffects
  | firstVelocityBelowLight
  | secondVelocityBelowLight
  | velocityCalculation
  | velocityComposition
  | stationaryMaxwellEquations
  | electromagneticCalculation
  | electromagneticCovariance
  | planeWaveSetup
  | opticalCalculation
  | opticalTransformation
  | stationaryLightEnergy
  | energyPressureCalculation
  | lightEnergyAndPressure
  | chargeDistributionSetup
  | stationaryTotalCharge
  | chargeCurrentCalculation
  | chargeCurrentCovariance
  | slowElectronSetup
  | electronRestLaw
  | electronCalculation
  | electronDynamics
  | completePaperConclusions
deriving DecidableEq, Repr

inductive ClaimId where
  | postulateSetup
  | synchronizationSetup
  | synchronizationDefinitionNecessity
  | synchronizationCalculation
  | synchronizedFrameTime
  | simultaneityCalculation
  | relativeSimultaneity
  | kinematicCalculation
  | noPreferredFrameBridge
  | lorentzKinematics
  | bodyRestSetup
  | restLengthSetup
  | lengthClockCalculation
  | lengthClockEffects
  | firstVelocityBelowLight
  | secondVelocityBelowLight
  | velocityCalculation
  | velocityComposition
  | stationaryMaxwellEquations
  | electromagneticCalculation
  | electromagneticCovariance
  | planeWaveSetup
  | opticalCalculation
  | opticalTransformation
  | stationaryLightEnergy
  | energyPressureCalculation
  | lightEnergyAndPressure
  | chargeDistributionSetup
  | stationaryTotalCharge
  | chargeCurrentCalculation
  | chargeCurrentCovariance
  | slowElectronSetup
  | electronRestLaw
  | electronCalculation
  | electronDynamics
  | completePaperConclusions
deriving DecidableEq, Repr

inductive StepId where
  | statePostulates
  | stateSynchronizationSetup
  | stateSynchronizationDefinitionNecessity
  | calculateSynchronization
  | deriveSynchronizedTime
  | stateSimultaneityCalculation
  | deriveRelativeSimultaneity
  | stateKinematicCalculation
  | stateNoPreferredFrameBridge
  | deriveLorentzKinematics
  | stateBodyRest
  | stateRestLength
  | calculateLengthAndClockEffects
  | deriveLengthAndClockEffects
  | stateFirstVelocityBound
  | stateSecondVelocityBound
  | calculateVelocityComposition
  | deriveVelocityComposition
  | stateStationaryMaxwellEquations
  | calculateFieldTransformation
  | deriveElectromagneticCovariance
  | statePlaneWave
  | calculateOptics
  | deriveOpticalTransformation
  | stateStationaryLightEnergy
  | calculateEnergyAndPressure
  | deriveLightEnergyAndPressure
  | stateChargeDistribution
  | stateStationaryCharge
  | calculateChargeAndCurrent
  | deriveChargeCurrentCovariance
  | stateSlowElectron
  | stateElectronRestLaw
  | calculateElectronDynamics
  | deriveElectronDynamics
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | synchronization
  | relativeSimultaneity
  | lorentzKinematics
  | lengthAndClockEffects
  | velocityComposition
  | electromagneticCovariance
  | opticalTransformation
  | lightEnergyAndPressure
  | chargeCurrentCovariance
  | electronDynamics
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | operationalSynchronization
  | movingRodClockComparison
  | postulateAndLinearityDerivation
  | transformedRodAndClockCalculation
  | velocityAdditionCalculation
  | electromagneticFieldTransformation
  | planeWaveTransformation
  | lightEnergyBalance
  | convectionCurrentTransformation
  | transformedElectronDynamics
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Einstein, Zur Elektrodynamik bewegter Koerper, Annalen der Physik 17, 891-921 (1905)"
    locator := locator
    relation := relation }

def journalPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal pp. " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification,
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .postulateSetup .postulateSetup .setupPremise
      (journalPages "891-899, introduction and sections 1-3"
        "two distinct relatively moving coordinate systems, relativity postulate, and finite invariant light speed"),
    paperClaim .synchronizationSetup .synchronizationSetup .setupPremise
      (journalPages "892-895, section 1"
        "local clocks, light exchange, and distant-clock convention"),
    paperClaim .synchronizationDefinitionNecessity
      .synchronizationDefinitionNecessity .setupPremise
      (journalPages "892-895, section 1"
        "common distant time is undefined without the synchronization convention"),
    paperClaim .synchronizationCalculation .synchronizationCalculation
      .intermediate
      (journalPages "892-895, section 1"
        "round-trip equality, symmetry, and transitivity calculation"
        .reconstructedStep),
    paperClaim .synchronizedFrameTime .synchronizedFrameTime .mainConclusion
      (journalPages "892-895, section 1"
        "operationally synchronized distant time in one inertial frame"),
    paperClaim .simultaneityCalculation .simultaneityCalculation .intermediate
      (journalPages "895-897, section 2"
        "moving-rod endpoint clock comparison" .reconstructedStep),
    paperClaim .relativeSimultaneity .relativeSimultaneity .mainConclusion
      (journalPages "895-897, section 2"
        "stationary-frame simultaneity is not moving-frame simultaneity"),
    paperClaim .kinematicCalculation .kinematicCalculation .intermediate
      (journalPages "897-902, section 3"
        "linearity, light propagation, beta and phi(v) coordinate formulas, reciprocal-scale product, transverse-length normalization, and final Lorentz calculation"
        .reconstructedStep),
    paperClaim .noPreferredFrameBridge .noPreferredFrameBridge .setupPremise
      (journalPages "897-902, section 3"
        "reciprocal inertial status excludes an absolute inertial frame"),
    paperClaim .lorentzKinematics .lorentzKinematics .mainConclusion
      (journalPages "897-902, section 3"
        "final tau, xi, eta, zeta Lorentz formulas and preservation of a spherical light wave"),
    paperClaim .bodyRestSetup .bodyRestSetup .setupPremise
      (journalPages "902-904, section 4"
        "longitudinal rod at rest in the moving system"),
    paperClaim .restLengthSetup .restLengthSetup .setupPremise
      (journalPages "902-904, section 4" "rod rest length"),
    paperClaim .lengthClockCalculation .lengthClockCalculation .intermediate
      (journalPages "902-904, section 4"
        "moving length and clock-rate calculation" .reconstructedStep),
    paperClaim .lengthClockEffects .lengthClockEffects .mainConclusion
      (journalPages "902-904, section 4"
        "longitudinal contraction, clock retardation, and closed-path lag"),
    paperClaim .firstVelocityBelowLight .firstVelocityBelowLight .setupPremise
      (journalPages "904-907, section 5" "first subluminal velocity"),
    paperClaim .secondVelocityBelowLight .secondVelocityBelowLight .setupPremise
      (journalPages "904-907, section 5" "second subluminal velocity"),
    paperClaim .velocityCalculation .velocityCalculation .intermediate
      (journalPages "904-907, section 5"
        "non-Galilean velocity composition" .reconstructedStep),
    paperClaim .velocityComposition .velocityComposition .mainConclusion
      (journalPages "904-907, section 5"
        "subluminal closure, invariant light speed, and group composition"),
    paperClaim .stationaryMaxwellEquations .stationaryMaxwellEquations
      .setupPremise
      (journalPages "907-910, section 6"
        "Maxwell-Hertz equations in the stationary frame"),
    paperClaim .electromagneticCalculation .electromagneticCalculation
      .intermediate
      (journalPages "907-910, section 6"
        "electric and magnetic field transformation" .reconstructedStep),
    paperClaim .electromagneticCovariance .electromagneticCovariance
      .mainConclusion
      (journalPages "907-910, section 6"
        "covariant field equations and removal of magnet-conductor asymmetry"),
    paperClaim .planeWaveSetup .planeWaveSetup .setupPremise
      (journalPages "910-912, section 7" "plane electromagnetic wave"),
    paperClaim .opticalCalculation .opticalCalculation .intermediate
      (journalPages "910-912, section 7"
        "Doppler, aberration, and amplitude calculation" .reconstructedStep),
    paperClaim .opticalTransformation .opticalTransformation .mainConclusion
      (journalPages "910-912, section 7"
        "transformed frequency, direction, and amplitude"),
    paperClaim .stationaryLightEnergy .stationaryLightEnergy .setupPremise
      (journalPages "913-915, section 8" "light complex energy"),
    paperClaim .energyPressureCalculation .energyPressureCalculation
      .intermediate
      (journalPages "913-915, section 8"
        "light-energy transformation, reflection, and pressure calculation"
        .reconstructedStep),
    paperClaim .lightEnergyAndPressure .lightEnergyAndPressure .mainConclusion
      (journalPages "913-915, section 8"
        "transformed light energy and radiation pressure"),
    paperClaim .chargeDistributionSetup .chargeDistributionSetup .setupPremise
      (journalPages "916-918, section 9" "moving charge distribution"),
    paperClaim .stationaryTotalCharge .stationaryTotalCharge .setupPremise
      (journalPages "916-918, section 9" "total stationary-frame charge"),
    paperClaim .chargeCurrentCalculation .chargeCurrentCalculation .intermediate
      (journalPages "916-918, section 9"
        "convection-current transformation and volume integration"
        .reconstructedStep),
    paperClaim .chargeCurrentCovariance .chargeCurrentCovariance .mainConclusion
      (journalPages "916-918, section 9"
        "transformed current and invariant total charge"),
    paperClaim .slowElectronSetup .slowElectronSetup .setupPremise
      (journalPages "919-921, section 10"
        "electron accelerated slowly enough to use an instantaneous rest frame"),
    paperClaim .electronRestLaw .electronRestLaw .setupPremise
      (journalPages "919-921, section 10" "rest-frame electron force law"),
    paperClaim .electronCalculation .electronCalculation .intermediate
      (journalPages "919-921, section 10"
        "transformed equation of motion and kinetic-energy calculation"
        .reconstructedStep),
    paperClaim .electronDynamics .electronDynamics .mainConclusion
      (journalPages "919-921, section 10"
        "velocity-dependent electron dynamics and experimental relations"),
    paperClaim .completePaperConclusions .completePaperConclusions
      .mainConclusion
      (journalPages "891-921, sections 1-10"
        "complete ordered argument" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .statePostulates [] .postulateSetup .introduce
      .physicalPrinciple (journalPages "891-892" "state the two postulates"),
    paperStep .stateSynchronizationSetup [] .synchronizationSetup .introduce
      .definition (journalPages "892-895, section 1" "define clock setup"),
    paperStep .stateSynchronizationDefinitionNecessity []
      .synchronizationDefinitionNecessity .introduce .definition
      (journalPages "892-895, section 1"
        "state the necessity of the synchronization convention"),
    paperStep .calculateSynchronization []
      .synchronizationCalculation .computation .deferredCalculation
      (journalPages "892-895, section 1" "synchronization calculation"),
    paperStep .deriveSynchronizedTime
      [.postulateSetup, .synchronizationSetup,
        .synchronizationDefinitionNecessity, .synchronizationCalculation]
      .synchronizedFrameTime .logicalComposition .paperDerivation
      (journalPages "892-895, section 1" "establish frame time"),
    paperStep .stateSimultaneityCalculation [] .simultaneityCalculation
      .introduce .deferredCalculation
      (journalPages "895-897, section 2" "moving-rod clock calculation"),
    paperStep .deriveRelativeSimultaneity
      [.synchronizedFrameTime, .simultaneityCalculation]
      .relativeSimultaneity .logicalComposition .paperDerivation
      (journalPages "895-897, section 2" "infer relative simultaneity"),
    paperStep .stateKinematicCalculation [] .kinematicCalculation .introduce
      .deferredCalculation
      (journalPages "897-902, section 3"
        "linear coordinate calculation with beta, phi(v), reciprocity, transverse normalization, and final formulas"),
    paperStep .stateNoPreferredFrameBridge [] .noPreferredFrameBridge
      .introduce .physicalPrinciple
      (journalPages "897-902, section 3" "interpret reciprocal frames"),
    paperStep .deriveLorentzKinematics
      [.postulateSetup, .kinematicCalculation, .noPreferredFrameBridge]
      .lorentzKinematics .logicalComposition .paperDerivation
      (journalPages "897-902, section 3"
        "derive normalized Lorentz kinematics and preserve the spherical light wave"),
    paperStep .stateBodyRest [] .bodyRestSetup .introduce .physicalPrinciple
      (journalPages "902-904, section 4" "select moving rod"),
    paperStep .stateRestLength [] .restLengthSetup .introduce .definition
      (journalPages "902-904, section 4" "state rest length"),
    paperStep .calculateLengthAndClockEffects [] .lengthClockCalculation
      .introduce .deferredCalculation
      (journalPages "902-904, section 4" "calculate rod and clock effects"),
    paperStep .deriveLengthAndClockEffects
      [.lorentzKinematics, .bodyRestSetup, .restLengthSetup,
        .lengthClockCalculation]
      .lengthClockEffects .logicalComposition .paperDerivation
      (journalPages "902-904, section 4" "establish rod and clock effects"),
    paperStep .stateFirstVelocityBound [] .firstVelocityBelowLight .introduce
      .physicalPrinciple
      (journalPages "904-907, section 5" "first velocity is subluminal"),
    paperStep .stateSecondVelocityBound [] .secondVelocityBelowLight .introduce
      .physicalPrinciple
      (journalPages "904-907, section 5" "second velocity is subluminal"),
    paperStep .calculateVelocityComposition [] .velocityCalculation .introduce
      .deferredCalculation
      (journalPages "904-907, section 5" "velocity-addition calculation"),
    paperStep .deriveVelocityComposition
      [.lorentzKinematics, .firstVelocityBelowLight, .secondVelocityBelowLight,
        .velocityCalculation]
      .velocityComposition .logicalComposition .paperDerivation
      (journalPages "904-907, section 5" "derive composed velocity properties"),
    paperStep .stateStationaryMaxwellEquations [] .stationaryMaxwellEquations
      .introduce .physicalPrinciple
      (journalPages "907-910, section 6" "state Maxwell-Hertz input"),
    paperStep .calculateFieldTransformation [] .electromagneticCalculation
      .introduce .deferredCalculation
      (journalPages "907-910, section 6" "transform electromagnetic fields"),
    paperStep .deriveElectromagneticCovariance
      [.lorentzKinematics, .stationaryMaxwellEquations,
        .electromagneticCalculation]
      .electromagneticCovariance .transport .paperDerivation
      (journalPages "907-910, section 6" "establish electromagnetic covariance"),
    paperStep .statePlaneWave [] .planeWaveSetup .introduce .physicalPrinciple
      (journalPages "910-912, section 7" "select plane wave"),
    paperStep .calculateOptics [] .opticalCalculation .introduce
      .deferredCalculation
      (journalPages "910-912, section 7" "calculate optical transformations"),
    paperStep .deriveOpticalTransformation
      [.electromagneticCovariance, .planeWaveSetup, .opticalCalculation]
      .opticalTransformation .computation .paperDerivation
      (journalPages "910-912, section 7" "derive optical outputs"),
    paperStep .stateStationaryLightEnergy [] .stationaryLightEnergy .introduce
      .physicalPrinciple
      (journalPages "913-915, section 8" "state light-complex energy"),
    paperStep .calculateEnergyAndPressure [] .energyPressureCalculation
      .introduce .deferredCalculation
      (journalPages "913-915, section 8" "calculate energy and pressure"),
    paperStep .deriveLightEnergyAndPressure
      [.opticalTransformation, .stationaryLightEnergy,
        .energyPressureCalculation]
      .lightEnergyAndPressure .computation .paperDerivation
      (journalPages "913-915, section 8" "derive radiation result"),
    paperStep .stateChargeDistribution [] .chargeDistributionSetup .introduce
      .physicalPrinciple
      (journalPages "916-918, section 9" "select charge distribution"),
    paperStep .stateStationaryCharge [] .stationaryTotalCharge .introduce
      .physicalPrinciple
      (journalPages "916-918, section 9" "state total charge"),
    paperStep .calculateChargeAndCurrent [] .chargeCurrentCalculation .introduce
      .deferredCalculation
      (journalPages "916-918, section 9" "transform current and integrate charge"),
    paperStep .deriveChargeCurrentCovariance
      [.electromagneticCovariance, .chargeDistributionSetup,
        .stationaryTotalCharge, .chargeCurrentCalculation]
      .chargeCurrentCovariance .transport .paperDerivation
      (journalPages "916-918, section 9" "establish charge-current result"),
    paperStep .stateSlowElectron [] .slowElectronSetup .introduce
      .controlledApproximation
      (journalPages "919-921, section 10" "state slow-acceleration regime"),
    paperStep .stateElectronRestLaw [] .electronRestLaw .introduce
      .physicalPrinciple
      (journalPages "919-921, section 10" "state rest-frame force law"),
    paperStep .calculateElectronDynamics [] .electronCalculation .introduce
      .deferredCalculation
      (journalPages "919-921, section 10" "calculate electron dynamics"),
    paperStep .deriveElectronDynamics
      [.electromagneticCovariance, .slowElectronSetup, .electronRestLaw,
        .electronCalculation]
      .electronDynamics .computation .paperDerivation
      (journalPages "919-921, section 10" "derive electron outputs"),
    paperStep .assembleCompletePaper
      [.synchronizedFrameTime, .relativeSimultaneity, .lorentzKinematics,
        .lengthClockEffects, .velocityComposition, .electromagneticCovariance,
        .opticalTransformation, .lightEnergyAndPressure,
        .chargeCurrentCovariance, .electronDynamics]
      .completePaperConclusions .logicalComposition .logicalRule
      (journalPages "891-921" "assemble all independent routes"
        .reconstructedStep)
  ]

def synchronizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .synchronization, kind := .operationalSynchronization,
    dependsOn := [],
    steps := [.statePostulates, .stateSynchronizationSetup,
      .stateSynchronizationDefinitionNecessity,
      .calculateSynchronization, .deriveSynchronizedTime],
    outputs := [.postulateSetup, .synchronizationDefinitionNecessity,
      .synchronizedFrameTime] }

def simultaneityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeSimultaneity, kind := .movingRodClockComparison,
    dependsOn := [.synchronization],
    steps := [.stateSimultaneityCalculation, .deriveRelativeSimultaneity],
    outputs := [.relativeSimultaneity] }

def kinematicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lorentzKinematics, kind := .postulateAndLinearityDerivation,
    dependsOn := [.synchronization],
    steps := [.stateKinematicCalculation, .stateNoPreferredFrameBridge,
      .deriveLorentzKinematics],
    outputs := [.lorentzKinematics] }

def lengthClockRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lengthAndClockEffects, kind := .transformedRodAndClockCalculation,
    dependsOn := [.lorentzKinematics],
    steps := [.stateBodyRest, .stateRestLength,
      .calculateLengthAndClockEffects, .deriveLengthAndClockEffects],
    outputs := [.lengthClockEffects] }

def velocityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .velocityComposition, kind := .velocityAdditionCalculation,
    dependsOn := [.lorentzKinematics],
    steps := [.stateFirstVelocityBound, .stateSecondVelocityBound,
      .calculateVelocityComposition, .deriveVelocityComposition],
    outputs := [.velocityComposition] }

def electromagneticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electromagneticCovariance,
    kind := .electromagneticFieldTransformation,
    dependsOn := [.lorentzKinematics],
    steps := [.stateStationaryMaxwellEquations,
      .calculateFieldTransformation, .deriveElectromagneticCovariance],
    outputs := [.electromagneticCovariance] }

def opticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .opticalTransformation, kind := .planeWaveTransformation,
    dependsOn := [.electromagneticCovariance],
    steps := [.statePlaneWave, .calculateOptics,
      .deriveOpticalTransformation],
    outputs := [.opticalTransformation] }

def energyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lightEnergyAndPressure, kind := .lightEnergyBalance,
    dependsOn := [.opticalTransformation],
    steps := [.stateStationaryLightEnergy, .calculateEnergyAndPressure,
      .deriveLightEnergyAndPressure],
    outputs := [.lightEnergyAndPressure] }

def chargeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chargeCurrentCovariance,
    kind := .convectionCurrentTransformation,
    dependsOn := [.electromagneticCovariance],
    steps := [.stateChargeDistribution, .stateStationaryCharge,
      .calculateChargeAndCurrent, .deriveChargeCurrentCovariance],
    outputs := [.chargeCurrentCovariance] }

def electronRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electronDynamics, kind := .transformedElectronDynamics,
    dependsOn := [.electromagneticCovariance],
    steps := [.stateSlowElectron, .stateElectronRestLaw,
      .calculateElectronDynamics, .deriveElectronDynamics],
    outputs := [.electronDynamics] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.synchronization, .relativeSimultaneity, .lorentzKinematics,
      .lengthAndClockEffects, .velocityComposition,
      .electromagneticCovariance, .opticalTransformation,
      .lightEnergyAndPressure, .chargeCurrentCovariance, .electronDynamics],
    steps := [.assembleCompletePaper],
    outputs := [.completePaperConclusions] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [synchronizationRoute, simultaneityRoute, kinematicsRoute,
    lengthClockRoute, velocityRoute, electromagneticRoute, opticalRoute,
    energyRoute, chargeRoute, electronRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Einstein 1905: Zur Elektrodynamik bewegter Koerper",
    sources := [journalPages "891-921" "original paper"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperConclusions }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    synchronizationRoute.dependsOn = [] /\
      simultaneityRoute.dependsOn = [.synchronization] /\
      kinematicsRoute.dependsOn = [.synchronization] /\
      lengthClockRoute.dependsOn = [.lorentzKinematics] /\
      velocityRoute.dependsOn = [.lorentzKinematics] /\
      electromagneticRoute.dependsOn = [.lorentzKinematics] /\
      opticalRoute.dependsOn = [.electromagneticCovariance] /\
      energyRoute.dependsOn = [.opticalTransformation] /\
      chargeRoute.dependsOn = [.electromagneticCovariance] /\
      electronRoute.dependsOn = [.electromagneticCovariance] /\
      completeRoute.dependsOn =
        [.synchronization, .relativeSimultaneity, .lorentzKinematics,
          .lengthAndClockEffects, .velocityComposition,
          .electromagneticCovariance, .opticalTransformation,
          .lightEnergyAndPressure, .chargeCurrentCovariance,
          .electronDynamics] := by
  native_decide

theorem early_local_setup_inputs_are_independent_hypotheses :
    argument.stepRule? .statePostulates = some ([], .postulateSetup) /\
      argument.stepRule? .stateSynchronizationSetup =
        some ([], .synchronizationSetup) /\
      argument.stepRule? .stateBodyRest = some ([], .bodyRestSetup) /\
      argument.stepRule? .stateRestLength = some ([], .restLengthSetup) /\
      argument.stepRule? .stateFirstVelocityBound =
        some ([], .firstVelocityBelowLight) /\
      argument.stepRule? .stateSecondVelocityBound =
        some ([], .secondVelocityBelowLight) := by
  native_decide

theorem late_local_setup_inputs_are_independent_hypotheses :
    argument.stepRule? .stateStationaryMaxwellEquations =
        some ([], .stationaryMaxwellEquations) /\
      argument.stepRule? .statePlaneWave = some ([], .planeWaveSetup) /\
      argument.stepRule? .stateStationaryLightEnergy =
        some ([], .stationaryLightEnergy) /\
      argument.stepRule? .stateChargeDistribution =
        some ([], .chargeDistributionSetup) /\
      argument.stepRule? .stateStationaryCharge =
        some ([], .stationaryTotalCharge) /\
      argument.stepRule? .stateSlowElectron =
        some ([], .slowElectronSetup) /\
      argument.stepRule? .stateElectronRestLaw =
        some ([], .electronRestLaw) := by
  native_decide

-- The calculations and implication-valued bridges are supplied source
-- contracts. Result steps below apply them to selected inputs.
theorem early_calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSynchronizationDefinitionNecessity =
        some ([], .synchronizationDefinitionNecessity) /\
      argument.stepRule? .calculateSynchronization =
        some ([], .synchronizationCalculation) /\
      argument.stepRule? .stateSimultaneityCalculation =
        some ([], .simultaneityCalculation) /\
      argument.stepRule? .stateKinematicCalculation =
        some ([], .kinematicCalculation) /\
      argument.stepRule? .stateNoPreferredFrameBridge =
        some ([], .noPreferredFrameBridge) /\
      argument.stepRule? .calculateLengthAndClockEffects =
        some ([], .lengthClockCalculation) /\
      argument.stepRule? .calculateVelocityComposition =
        some ([], .velocityCalculation) := by
  native_decide

theorem late_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateFieldTransformation =
        some ([], .electromagneticCalculation) /\
      argument.stepRule? .calculateOptics =
        some ([], .opticalCalculation) /\
      argument.stepRule? .calculateEnergyAndPressure =
        some ([], .energyPressureCalculation) /\
      argument.stepRule? .calculateChargeAndCurrent =
        some ([], .chargeCurrentCalculation) /\
      argument.stepRule? .calculateElectronDynamics =
        some ([], .electronCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSynchronizedTime =
        some ([.postulateSetup, .synchronizationSetup,
          .synchronizationDefinitionNecessity, .synchronizationCalculation],
          .synchronizedFrameTime) /\
      argument.stepRule? .deriveRelativeSimultaneity =
        some ([.synchronizedFrameTime, .simultaneityCalculation],
          .relativeSimultaneity) /\
      argument.stepRule? .deriveLorentzKinematics =
        some ([.postulateSetup, .kinematicCalculation,
          .noPreferredFrameBridge], .lorentzKinematics) /\
      argument.stepRule? .deriveLengthAndClockEffects =
        some ([.lorentzKinematics, .bodyRestSetup, .restLengthSetup,
          .lengthClockCalculation], .lengthClockEffects) /\
      argument.stepRule? .deriveVelocityComposition =
        some ([.lorentzKinematics, .firstVelocityBelowLight,
          .secondVelocityBelowLight, .velocityCalculation],
          .velocityComposition) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveElectromagneticCovariance =
        some ([.lorentzKinematics, .stationaryMaxwellEquations,
          .electromagneticCalculation], .electromagneticCovariance) /\
      argument.stepRule? .deriveOpticalTransformation =
        some ([.electromagneticCovariance, .planeWaveSetup,
          .opticalCalculation], .opticalTransformation) /\
      argument.stepRule? .deriveLightEnergyAndPressure =
        some ([.opticalTransformation, .stationaryLightEnergy,
          .energyPressureCalculation], .lightEnergyAndPressure) /\
      argument.stepRule? .deriveChargeCurrentCovariance =
        some ([.electromagneticCovariance, .chargeDistributionSetup,
          .stationaryTotalCharge, .chargeCurrentCalculation],
          .chargeCurrentCovariance) /\
      argument.stepRule? .deriveElectronDynamics =
        some ([.electromagneticCovariance, .slowElectronSetup,
          .electronRestLaw, .electronCalculation], .electronDynamics) /\
      argument.stepRule? .assembleCompletePaper =
        some ([.synchronizedFrameTime, .relativeSimultaneity,
          .lorentzKinematics, .lengthClockEffects, .velocityComposition,
          .electromagneticCovariance, .opticalTransformation,
          .lightEnergyAndPressure, .chargeCurrentCovariance,
          .electronDynamics], .completePaperConclusions) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveRelativeSimultaneity =
        some ([.synchronizedFrameTime, .simultaneityCalculation],
          .relativeSimultaneity) /\
      argument.stepRule? .deriveLorentzKinematics =
        some ([.postulateSetup, .kinematicCalculation,
          .noPreferredFrameBridge], .lorentzKinematics) /\
      argument.stepRule? .deriveLengthAndClockEffects =
        some ([.lorentzKinematics, .bodyRestSetup, .restLengthSetup,
          .lengthClockCalculation], .lengthClockEffects) /\
      argument.stepRule? .deriveVelocityComposition =
        some ([.lorentzKinematics, .firstVelocityBelowLight,
          .secondVelocityBelowLight, .velocityCalculation],
          .velocityComposition) /\
      argument.stepRule? .deriveElectromagneticCovariance =
        some ([.lorentzKinematics, .stationaryMaxwellEquations,
          .electromagneticCalculation], .electromagneticCovariance) /\
      argument.stepRule? .deriveOpticalTransformation =
        some ([.electromagneticCovariance, .planeWaveSetup,
          .opticalCalculation], .opticalTransformation) /\
      argument.stepRule? .deriveLightEnergyAndPressure =
        some ([.opticalTransformation, .stationaryLightEnergy,
          .energyPressureCalculation], .lightEnergyAndPressure) /\
      argument.stepRule? .deriveChargeCurrentCovariance =
        some ([.electromagneticCovariance, .chargeDistributionSetup,
          .stationaryTotalCharge, .chargeCurrentCalculation],
          .chargeCurrentCovariance) /\
      argument.stepRule? .deriveElectronDynamics =
        some ([.electromagneticCovariance, .slowElectronSetup,
          .electronRestLaw, .electronCalculation], .electronDynamics) := by
  native_decide

theorem electron_result_retains_approximation_and_calculation_status :
    argument.ClaimReliesOnJustification
        .electronDynamics .controlledApproximation /\
      argument.ClaimReliesOnJustification
        .electronDynamics .deferredCalculation := by
  decide

end PhysicsLogic.Papers.EinsteinSpecialRelativity1905
