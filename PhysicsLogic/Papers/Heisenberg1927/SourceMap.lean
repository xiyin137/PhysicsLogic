import PhysicsLogic.Logic.Route

/-!
# Heisenberg 1927 Source Map

This auxiliary module records provenance, route order, and epistemic status
for *Über den anschaulichen Inhalt der quantentheoretischen Kinematik und
Mechanik*. Proposition-valued physics remains in
`PhysicsLogic.Papers.Heisenberg1927`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Heisenberg1927

open PhysicsLogic.Logic

inductive Atom where
  | gammaMicroscopeSetup
  | correctedGammaMicroscopeMechanism
  | gammaMicroscopeCalculation
  | measurementDisturbance
  | operationalUncertainty
  | operationalKinematicsSetup
  | operationalKinematicsCalculation
  | operationalKinematicsResult
  | energyTimeSetup
  | energyTimeCalculation
  | energyTimeResult
  | selectedGaussianSetup
  | selectedGaussianCalculation
  | selectedGaussianRelation
  | equationsThreeThroughSixGaussianFormula
  | experimentalValueContextSetup
  | experimentalValueContextCalculation
  | experimentalValueContextResult
  | sequentialTransitionSetup
  | sequentialTransitionCalculation
  | sequentialTransitionResult
  | operationalGaussianRoleAssessment
  | operationalGaussianRoleDistinction
  | highExcitationSetup
  | highExcitationAssessment
  | highExcitationResult
  | repeatedObservationSetup
  | repeatedObservationCalculation
  | trajectoryLimit
  | freePacketSetup
  | freePacketCalculation
  | freePacketResult
  | gratingSetup
  | gratingCalculation
  | gratingResult
  | jumpTimeSetup
  | jumpTimeCalculation
  | jumpTimeResult
  | causalInterpretationSetup
  | causalInterpretationAssessment
  | causalObservationInterpretation
  | scopeAndAddendumSetup
  | scopeAndAddendumAssessment
  | qualifiedScopeAndAddendum
  | resonanceSetup
  | resonanceCalculation
  | qualifiedResonanceResult
  | weakQuantizationSetup
  | weakQuantizationCalculation
  | weakQuantizationResult
  | coupledRotorSetup
  | coupledRotorCalculation
  | coupledRotorResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | microscopeSetup
  | microscopeCorrection
  | microscopeCalculation
  | disturbance
  | operationalResult
  | operationalKinematicsSetup
  | operationalKinematicsCalculation
  | operationalKinematicsResult
  | energyTimeSetup
  | energyTimeCalculation
  | energyTimeResult
  | gaussianSetup
  | gaussianCalculation
  | gaussianResult
  | gaussianFormula
  | experimentalValueContextSetup
  | experimentalValueContextCalculation
  | experimentalValueContextResult
  | sequentialTransitionSetup
  | sequentialTransitionCalculation
  | sequentialTransitionResult
  | roleAssessment
  | roleDistinction
  | highExcitationSetup
  | highExcitationAssessment
  | highExcitationResult
  | observationSetup
  | observationCalculation
  | trajectoryResult
  | freePacketSetup
  | freePacketCalculation
  | freePacketResult
  | gratingSetup
  | gratingCalculation
  | gratingResult
  | jumpTimeSetup
  | jumpTimeCalculation
  | jumpTimeResult
  | causalSetup
  | causalAssessment
  | causalResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | resonanceSetup
  | resonanceCalculation
  | qualifiedResonanceResult
  | weakQuantizationSetup
  | weakQuantizationCalculation
  | weakQuantizationResult
  | coupledRotorSetup
  | coupledRotorCalculation
  | coupledRotorResult
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMicroscopeSetup
  | stateMicroscopeCorrection
  | supplyMicroscopeCalculation
  | realizeMeasurementDisturbance
  | deriveOperationalUncertainty
  | stateOperationalKinematicsSetup
  | calculateOperationalKinematics
  | deriveOperationalKinematics
  | stateEnergyTimeSetup
  | calculateEnergyTime
  | deriveEnergyTime
  | stateGaussianSetup
  | supplyGaussianCalculation
  | deriveGaussianRelation
  | retainGaussianFormula
  | stateExperimentalValueContextSetup
  | calculateExperimentalValueContext
  | deriveExperimentalValueContext
  | stateSequentialTransitionSetup
  | calculateSequentialTransition
  | deriveSequentialTransition
  | supplyRoleAssessment
  | deriveRoleDistinction
  | stateHighExcitationSetup
  | assessHighExcitation
  | deriveHighExcitationResult
  | stateRepeatedObservationSetup
  | supplyRepeatedObservationCalculation
  | deriveTrajectoryLimit
  | stateFreePacketSetup
  | calculateFreePacket
  | deriveFreePacketResult
  | stateGratingSetup
  | calculateGratingClassicality
  | deriveGratingResult
  | stateJumpTimeSetup
  | calculateJumpTimeResolution
  | deriveJumpTimeResult
  | stateCausalSetup
  | supplyCausalAssessment
  | deriveCausalInterpretation
  | stateScopeSetup
  | supplyScopeAssessment
  | deriveQualifiedScope
  | stateResonanceSetup
  | calculateResonanceFluorescence
  | deriveQualifiedResonance
  | stateWeakQuantizationSetup
  | calculateWeakQuantization
  | deriveWeakQuantizationResult
  | stateCoupledRotorSetup
  | calculateCoupledRotor
  | deriveCoupledRotorResult
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | operationalMicroscope
  | operationalKinematics
  | energyTimeMeasurement
  | selectedGaussian
  | experimentalValueContext
  | sequentialTransition
  | operationalGaussianDistinction
  | highExcitationClassicalLimit
  | repeatedObservationTrajectory
  | freePacketSpreading
  | gratingClassicality
  | jumpTimeResolution
  | causalityAndDescription
  | addendumAndScope
  | qualifiedResonanceFluorescence
  | weakQuantization
  | coupledRotorDistinction
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | operationalAccuracyAndDisturbance
  | operationalKinematicDefinition
  | energyTimeAccuracy
  | selectedPacketTransformation
  | experimentRelativeValueAssignment
  | coherentVersusMeasuredTransition
  | operationalVersusPreparedStateInterpretation
  | highExcitationClassicalLimitObstruction
  | observationDefinedTrajectory
  | freePacketEvolution
  | gratingLocalizationClassicality
  | transitionTimeDetermination
  | causalAndObservationalInterpretation
  | proofStageCorrectionAndScope
  | qualifiedResonancePhaseEnergy
  | finiteIntervalWeakQuantization
  | coupledSubsystemEnergyDistinction
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "W. Heisenberg, Über den anschaulichen Inhalt der quantentheoretischen Kinematik und Mechanik, Zeitschrift für Physik 43 (1927) 172-198"
    locator :=
      "Original journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .microscopeSetup .gammaMicroscopeSetup .setupPremise
      [originalPaper 174
        "the position of an electron has physical meaning through a specified measurement experiment",
       originalPaper 174
        "without specification of the measuring experiment, the position expression has no physical meaning"
        .normalizedStatement,
       originalPaper 174
        "select illumination and a microscope whose wavelength fixes the position resolution"],
    paperClaim .microscopeCorrection .correctedGammaMicroscopeMechanism
      .intermediate
      [originalPaper 198
        "uncertainty is not exclusively discontinuous recoil: wave and corpuscular requirements, beam divergence, and limited recoil direction supply the corrected mechanism"
        .laterClarification],
    paperClaim .microscopeCalculation .gammaMicroscopeCalculation
      .intermediate
      [originalPaper 175
        "take q1 as the mean position error and p1 as the Compton recoil accuracy, then form the qualitative p1 q1 ~ h relation"
        .reconstructedStep,
       originalPaper 198
        "calculate equation (1) only after including beam divergence and uncertainty in recoil direction"
        .laterClarification],
    paperClaim .disturbance .measurementDisturbance .intermediate
      [originalPaper 175
        "the position-determining scattering changes the electron momentum and hence the postmeasurement state"
        .normalizedStatement],
    paperClaim .operationalResult .operationalUncertainty .mainConclusion
      [originalPaper 175
        "equation (1) states p1 q1 ~ h for positive operational position-error and recoil-accuracy magnitudes, with h the Planck scale"],

    paperClaim .operationalKinematicsSetup .operationalKinematicsSetup
      .setupPremise
      [originalPaper 174
        "restrict the discussion to nonrelativistic quantum mechanics and determine a system through mass and interactions",
       originalPaper 175
        "use collision experiments as an alternative position procedure",
       originalPaper 177
        "define free velocity through a Doppler procedure"],
    paperClaim .operationalKinematicsCalculation
      .operationalKinematicsCalculation .intermediate
      [originalPaper 175
        "calculate collision localization and the operational size bound"
        .reconstructedStep,
       originalPaper 176
        "show that measuring a stationary atomic orbit disrupts it while an ensemble position distribution remains measurable",
       originalPaper 177
        "remove bound forces before the Doppler velocity procedure and retain only an ensemble momentum distribution"
        .reconstructedStep],
    paperClaim .operationalKinematicsResult .operationalKinematicsResult
      .mainConclusion
      [originalPaper 176
        "an undisturbed 1S orbit is not defined although the stationary-state position distribution is",
       originalPaper 178
        "an instantaneous stationary-state momentum function is not defined although its momentum distribution is"],

    paperClaim .energyTimeSetup .energyTimeSetup .setupPremise
      [originalPaper 178
        "select Franck-Hertz and Stern-Gerlach procedures for atomic energy and action-dependent moments"],
    paperClaim .energyTimeCalculation .energyTimeCalculation .intermediate
      [originalPaper 178
        "reduce atomic energy determination to free-electron energy and leave phase undetermined",
       originalPaper 179
        "combine field deflection and aperture diffraction to calculate equation (2)"
        .reconstructedStep],
    paperClaim .energyTimeResult .energyTimeResult .mainConclusion
      [originalPaper 179
        "energy accuracy times measurement duration is of order h, with precise energy requiring temporal inaccuracy"],

    paperClaim .gaussianSetup .selectedGaussianSetup .setupPremise
      [originalPaper 180
        "represent a position determination q' with accuracy q1 by the localized Gaussian probability amplitude of equation (3)"],
    paperClaim .gaussianCalculation .selectedGaussianCalculation
      .intermediate
      [originalPaper 180
        "retain equations (3)-(5): the selected position Gaussian and density, the Dirac-Jordan integral, and the exponential q-p kernel before calculating the transformed packet"
        .reconstructedStep],
    paperClaim .gaussianResult .selectedGaussianRelation .mainConclusion
      [originalPaper 180
        "equation (6) retains the transformed momentum Gaussian and gives the exact p1 q1 = h/(2 pi) relation for the selected Gaussian convention"
        .normalizedStatement],
    paperClaim .gaussianFormula
      .equationsThreeThroughSixGaussianFormula .intermediate
      [originalPaper 180
        "retain equations (3)-(6), including the selected position Gaussian, Jordan transform, q-p kernel, transformed momentum Gaussian, and exact selected p1 q1 = h/(2 pi), as a separate formula claim"
        .normalizedStatement],

    paperClaim .experimentalValueContextSetup
      .experimentalValueContextSetup .setupPremise
      [originalPaper 181
        "an experiment selects the representation in which a chosen quantum quantity has an exact value",
       originalPaper 182
        "each experiment partitions quantities into known and unknown sectors"],
    paperClaim .experimentalValueContextCalculation
      .experimentalValueContextCalculation .intermediate
      [originalPaper 182
        "compare experiments with the same and different known-unknown partitions"
        .reconstructedStep],
    paperClaim .experimentalValueContextResult
      .experimentalValueContextResult .mainConclusion
      [originalPaper 182
        "same partitions permit exact interderivation while different partitions permit only a statistical relation"],

    paperClaim .sequentialTransitionSetup .sequentialTransitionSetup
      .setupPremise
      [originalPaper 182
        "send a Stern-Gerlach atomic beam through two transition-inducing fields with an optional intermediate state determination"],
    paperClaim .sequentialTransitionCalculation
      .sequentialTransitionCalculation .intermediate
      [originalPaper 183
        "compose amplitudes coherently without an intermediate determination and calculate the alternative incoherent probability when a state is determined"
        .reconstructedStep,
       originalPaper 184
        "average the uncontrolled phase changes and recover the incoherent expression"
        .reconstructedStep],
    paperClaim .sequentialTransitionResult .sequentialTransitionResult
      .mainConclusion
      [originalPaper 183
        "the two experiments are physically distinct rather than one being interference of probabilities",
       originalPaper 184
        "state determination selects one possibility, restricts later possibilities, and motivates the paper's linearity assessment"],

    paperClaim .roleAssessment .operationalGaussianRoleAssessment
      .intermediate
      [originalPaper 175
        "the microscope relation concerns accuracy of a position-determining intervention"
        .normalizedStatement,
       originalPaper 180
        "equations (3)-(6) instead calculate the transform of one selected Gaussian amplitude"
        .normalizedStatement],
    paperClaim .roleDistinction .operationalGaussianRoleDistinction
      .mainConclusion
      [originalPaper 175
        "retain the operational accuracy-and-recoil role of equation (1)"
        .normalizedStatement,
       originalPaper 180
        "retain the separate packet-transform role of equation (6), without identifying the two physical claims"
        .normalizedStatement],

    paperClaim .highExcitationSetup .highExcitationSetup .setupPremise
      [originalPaper 184
        "consider the proposal that a high-excitation eigenfunction superposition is a localized classical packet",
       originalPaper 185
        "if such a packet remained permanently periodic, its emitted spectrum would have to be harmonic"
        .normalizedStatement],
    paperClaim .highExcitationAssessment .highExcitationAssessment
      .intermediate
      [originalPaper 185
        "compare the harmonic spectrum condition for a permanent periodic packet with the generic nonharmonic quantum spectrum, reject permanence, and retain the oscillator exception"
        .reconstructedStep],
    paperClaim .highExcitationResult .highExcitationResult .mainConclusion
      [originalPaper 185
        "outside the harmonic exception the packet eventually spreads, so high excitation alone does not yield a classical trajectory and observation is required"],

    paperClaim .observationSetup .repeatedObservationSetup .setupPremise
      [originalPaper 185
        "the classical path is reconstructed through successive position observations",
       originalPaper 186
        "assign a localized probability packet after the first observation"],
    paperClaim .observationCalculation .repeatedObservationCalculation
      .intermediate
      [originalPaper 186
        "evolve the packet, calculate the statistical possibilities for the second observation, and relocalize after its recorded result"
        .reconstructedStep],
    paperClaim .trajectoryResult .trajectoryLimit .mainConclusion
      [originalPaper 185
        "the orbit comes into being through observation",
       originalPaper 186
        "between observations the future path is calculated only statistically, while measured position and momentum follow the classical equations within their accuracies and the statistical laws remain different"
        .normalizedStatement],

    paperClaim .freePacketSetup .freePacketSetup .setupPremise
      [originalPaper 186
        "select one-dimensional free motion, its Hamilton equations, exact-position and finite-width initial data"],
    paperClaim .freePacketCalculation .freePacketCalculation .intermediate
      [originalPaper 187
        "solve equations (10)-(13) and show that exact initial position leaves every later finite position range with zero probability",
       originalPaper 188
        "calculate equations (14)-(17) for the finite packet, its classical centre, and its time-mass-width broadening"
        .reconstructedStep],
    paperClaim .freePacketResult .freePacketResult .mainConclusion
      [originalPaper 188
        "the finite packet is centered on the classical solution but broadens, while the exact-position case remains distinct"],

    paperClaim .gratingSetup .gratingSetup .setupPremise
      [originalPaper 188
        "select an electron grating with spacing comparable to the de Broglie wavelength and a macroscopically different quantum reflection distribution"],
    paperClaim .gratingCalculation .gratingCalculation .intermediate
      [originalPaper 189
        "localize one grating impact, increase momentum uncertainty, shorten the wavelength, and recalculate the reflection direction"
        .reconstructedStep],
    paperClaim .gratingResult .gratingResult .mainConclusion
      [originalPaper 189
        "the ensemble distributions differ macroscopically, but no observed individual trajectory refutes the classical law because localization changes the regime"],

    paperClaim .jumpTimeSetup .jumpTimeSetup .setupPremise
      [originalPaper 189
        "select a radiative transition and divide the Stern-Gerlach energy determination into time bins"],
    paperClaim .jumpTimeCalculation .jumpTimeCalculation .intermediate
      [originalPaper 190
        "calculate the energy-time resolution, update the state after each determination, and identify the first ground-state bin"
        .reconstructedStep],
    paperClaim .jumpTimeResult .jumpTimeResult .mainConclusion
      [originalPaper 190
        "the transition time is determinate only within a bin that cannot be made smaller while the two energies remain distinguishable"],

    paperClaim .resonanceSetup .resonanceSetup .setupPremise
      [originalPaper 191
        "select resonance fluorescence with phase fixed by the incident field and atomic energy left indefinite"],
    paperClaim .resonanceCalculation .resonanceCalculation .intermediate
      [originalPaper 192
        "use an inhomogeneous magnetic field to separate energy states, destroy phase coherence, and leave only upper-state incoherent radiation",
       originalPaper 193
        "calculate disappearance of the periodic interference term after spatial separation"
        .reconstructedStep],
    paperClaim .qualifiedResonanceResult .qualifiedResonanceResult
      .mainConclusion
      [originalPaper 193
        "retain the phase-to-energy determination calculation and measured-energy conservation",
       originalPaper 198
        "qualify the route because the resonance-fluorescence discussion is not fully correct"
        .laterClarification],

    paperClaim .weakQuantizationSetup .weakQuantizationSetup .setupPremise
      [originalPaper 193
        "select a periodically quantized system interrupted by transitions or external disturbances"],
    paperClaim .weakQuantizationCalculation .weakQuantizationCalculation
      .intermediate
      [originalPaper 194
        "bound an unambiguous energy measurement by the interval between disturbances and calculate its finite energy resolution"
        .reconstructedStep],
    paperClaim .weakQuantizationResult .weakQuantizationResult
      .mainConclusion
      [originalPaper 194
        "when the interval is shorter than the period, discrete stationary energy loses meaning and intrinsic-versus-measurement deviation is not a meaningful further question"],

    paperClaim .coupledRotorSetup .coupledRotorSetup .setupPremise
      [originalPaper 194
        "select the coupled reversing rotor and sliding rack as one system with a period distinct from the rotor period"],
    paperClaim .coupledRotorCalculation .coupledRotorCalculation
      .intermediate
      [originalPaper 195
        "retain interaction and zero-point energy, distinguish total from rotor energy, and require decoupling before measuring the rotor alone"
        .reconstructedStep],
    paperClaim .coupledRotorResult .coupledRotorResult .mainConclusion
      [originalPaper 195
        "the coupled system may have dense allowed energies while the decoupled rotor returns its own quantized values; a light rack does not identify the two energies"],

    paperClaim .causalSetup .causalInterpretationSetup .setupPremise
      [originalPaper 197
        "exact momentum and energy relations remain valid when all related quantities are precisely measurable"],
    paperClaim .causalAssessment .causalInterpretationAssessment
      .intermediate
      [originalPaper 197
        "the premise of complete present knowledge fails, observations select possibilities, and hidden causal-world speculation is rejected"
        .normalizedStatement],
    paperClaim .causalResult .causalObservationInterpretation
      .mainConclusion
      [originalPaper 197
        "the classical causal schema is declared inapplicable and physics is assigned the task of formally describing relations among observations"
        .normalizedStatement],

    paperClaim .scopeSetup .scopeAndAddendumSetup .setupPremise
      [originalPaper 196
        "equation (1) is qualitative rather than a derivation of all quantitative quantum laws",
       originalPaper 198
        "the proof-stage addendum distinguishes free- and bound-electron scope"],
    paperClaim .scopeAssessment .scopeAndAddendumAssessment .intermediate
      [originalPaper 196
        "matrix mechanics is adopted as the simplest compatible mathematical representation rather than forced literal ontology",
       originalPaper 198
        "simple Compton theory is strictly free-electron theory, micro-to-macro use requires care, and the resonance-fluorescence discussion is not fully correct"
        .laterClarification],
    paperClaim .scopeResult .qualifiedScopeAndAddendum .mainConclusion
      [originalPaper 196
        "retain the qualitative and representational limits of equation (1)",
       originalPaper 198
        "retain all explicit proof-stage corrections and application limits"
        .laterClarification],

    paperClaim .completePaperResult .completePaperResult .mainConclusion
      [originalPaper 172
        "assemble operational definitions, uncertainty, transformation, micro-macro, thought-experiment, causal, and scope routes across the complete article"
        .reconstructedStep,
       originalPaper 198
        "retain the proof-stage corrections in the final paper assessment"
        .laterClarification]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMicroscopeSetup, premises := [],
      conclusion := .microscopeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMicroscopeCorrection, premises := [],
      conclusion := .microscopeCorrection, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMicroscopeCalculation,
      premises := [],
      conclusion := .microscopeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizeMeasurementDisturbance,
      premises := [.microscopeSetup],
      conclusion := .disturbance, inference := .transport,
      justification := .logicalRule },
    { id := .deriveOperationalUncertainty,
      premises := [.microscopeSetup, .microscopeCorrection,
        .microscopeCalculation, .disturbance],
      conclusion := .operationalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOperationalKinematicsSetup, premises := [],
      conclusion := .operationalKinematicsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateOperationalKinematics,
      premises := [],
      conclusion := .operationalKinematicsCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveOperationalKinematics,
      premises := [.operationalKinematicsSetup,
        .operationalKinematicsCalculation],
      conclusion := .operationalKinematicsResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateEnergyTimeSetup, premises := [],
      conclusion := .energyTimeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateEnergyTime, premises := [],
      conclusion := .energyTimeCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEnergyTime,
      premises := [.energyTimeSetup, .energyTimeCalculation],
      conclusion := .energyTimeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGaussianSetup, premises := [],
      conclusion := .gaussianSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGaussianCalculation, premises := [],
      conclusion := .gaussianCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGaussianRelation,
      premises := [.gaussianSetup, .gaussianCalculation],
      conclusion := .gaussianResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainGaussianFormula,
      premises := [.gaussianResult],
      conclusion := .gaussianFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateExperimentalValueContextSetup, premises := [],
      conclusion := .experimentalValueContextSetup,
      inference := .introduce, justification := .definition },
    { id := .calculateExperimentalValueContext,
      premises := [],
      conclusion := .experimentalValueContextCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveExperimentalValueContext,
      premises := [.experimentalValueContextSetup,
        .experimentalValueContextCalculation],
      conclusion := .experimentalValueContextResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSequentialTransitionSetup, premises := [],
      conclusion := .sequentialTransitionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSequentialTransition,
      premises := [],
      conclusion := .sequentialTransitionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveSequentialTransition,
      premises := [.experimentalValueContextResult,
        .sequentialTransitionSetup, .sequentialTransitionCalculation],
      conclusion := .sequentialTransitionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyRoleAssessment,
      premises := [],
      conclusion := .roleAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveRoleDistinction,
      premises := [.operationalResult, .gaussianResult, .roleAssessment],
      conclusion := .roleDistinction, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateHighExcitationSetup, premises := [],
      conclusion := .highExcitationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessHighExcitation, premises := [],
      conclusion := .highExcitationAssessment, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveHighExcitationResult,
      premises := [.highExcitationSetup, .highExcitationAssessment],
      conclusion := .highExcitationResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateRepeatedObservationSetup, premises := [],
      conclusion := .observationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRepeatedObservationCalculation,
      premises := [],
      conclusion := .observationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveTrajectoryLimit,
      premises := [.operationalResult, .highExcitationResult,
        .observationSetup, .observationCalculation],
      conclusion := .trajectoryResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateFreePacketSetup, premises := [],
      conclusion := .freePacketSetup, inference := .introduce,
      justification := .definition },
    { id := .calculateFreePacket,
      premises := [],
      conclusion := .freePacketCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFreePacketResult,
      premises := [.gaussianResult, .trajectoryResult, .freePacketSetup,
        .freePacketCalculation],
      conclusion := .freePacketResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGratingSetup, premises := [],
      conclusion := .gratingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateGratingClassicality,
      premises := [],
      conclusion := .gratingCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveGratingResult,
      premises := [.operationalResult, .trajectoryResult, .gratingSetup,
        .gratingCalculation],
      conclusion := .gratingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateJumpTimeSetup, premises := [],
      conclusion := .jumpTimeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateJumpTimeResolution,
      premises := [],
      conclusion := .jumpTimeCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveJumpTimeResult,
      premises := [.energyTimeResult, .jumpTimeSetup, .jumpTimeCalculation],
      conclusion := .jumpTimeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCausalSetup, premises := [],
      conclusion := .causalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCausalAssessment, premises := [],
      conclusion := .causalAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCausalInterpretation,
      premises := [.operationalResult, .sequentialTransitionResult,
        .trajectoryResult, .causalSetup, .causalAssessment],
      conclusion := .causalResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveQualifiedScope,
      premises := [.operationalResult, .scopeSetup, .scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateResonanceSetup, premises := [],
      conclusion := .resonanceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateResonanceFluorescence,
      premises := [], conclusion := .resonanceCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveQualifiedResonance,
      premises := [.scopeResult, .resonanceSetup, .resonanceCalculation],
      conclusion := .qualifiedResonanceResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateWeakQuantizationSetup, premises := [],
      conclusion := .weakQuantizationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateWeakQuantization,
      premises := [],
      conclusion := .weakQuantizationCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveWeakQuantizationResult,
      premises := [.energyTimeResult, .weakQuantizationSetup,
        .weakQuantizationCalculation],
      conclusion := .weakQuantizationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCoupledRotorSetup, premises := [],
      conclusion := .coupledRotorSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateCoupledRotor,
      premises := [],
      conclusion := .coupledRotorCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCoupledRotorResult,
      premises := [.weakQuantizationResult, .coupledRotorSetup,
        .coupledRotorCalculation],
      conclusion := .coupledRotorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompletePaper,
      premises := [.operationalResult, .operationalKinematicsResult,
        .energyTimeResult, .gaussianResult, .experimentalValueContextResult,
        .sequentialTransitionResult, .roleDistinction, .highExcitationResult,
        .trajectoryResult, .freePacketResult, .gratingResult, .jumpTimeResult,
        .causalResult, .scopeResult, .qualifiedResonanceResult,
        .weakQuantizationResult, .coupledRotorResult],
      conclusion := .completePaperResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateMicroscopeSetup =>
      [originalPaper 174 "define position through the selected microscope experiment"]
  | .stateMicroscopeCorrection =>
      [originalPaper 198
        "supply the corrected wave-and-beam-divergence mechanism"
        .laterClarification]
  | .supplyMicroscopeCalculation =>
      [originalPaper 175 "estimate resolution and recoil",
       originalPaper 198 "include the corrected beam-divergence mechanism"
        .laterClarification]
  | .realizeMeasurementDisturbance =>
      [originalPaper 175 "identify the intervention-induced momentum change"]
  | .deriveOperationalUncertainty =>
      [originalPaper 175 "state equation (1)"]
  | .stateOperationalKinematicsSetup =>
      [originalPaper 174 "state nonrelativistic system and procedure scope"]
  | .calculateOperationalKinematics =>
      [originalPaper 175 "calculate collision localization and size",
       originalPaper 176 "assess the stationary-state orbit and ensemble",
       originalPaper 177 "calculate the Doppler velocity procedure"]
  | .deriveOperationalKinematics =>
      [originalPaper 178
        "retain ensemble distributions without undisturbed position or momentum paths"]
  | .stateEnergyTimeSetup =>
      [originalPaper 178 "select energy and action-variable procedures"]
  | .calculateEnergyTime =>
      [originalPaper 178 "reduce atomic energy measurement and retain phase loss",
       originalPaper 179 "calculate the deflection-diffraction estimate"]
  | .deriveEnergyTime =>
      [originalPaper 179 "derive equation (2)"]
  | .stateGaussianSetup =>
      [originalPaper 180
        "represent the measured position value and accuracy by the selected Gaussian amplitude"]
  | .supplyGaussianCalculation =>
      [originalPaper 180
        "perform equations (3)-(5) with the explicit Gaussian shape, transform integral, and q-p kernel"]
  | .deriveGaussianRelation =>
      [originalPaper 180
        "obtain equation (6), its transformed Gaussian, and p1 q1 = h/(2 pi)"]
  | .retainGaussianFormula =>
      [originalPaper 180
        "retain the complete equations (3)-(6) Gaussian/Jordan formula package"]
  | .stateExperimentalValueContextSetup =>
      [originalPaper 181 "select an experiment-relative value representation"]
  | .calculateExperimentalValueContext =>
      [originalPaper 182 "compare known-unknown partitions"]
  | .deriveExperimentalValueContext =>
      [originalPaper 182 "separate exact and statistical interexperiment relations"]
  | .stateSequentialTransitionSetup =>
      [originalPaper 182 "select two fields and optional intermediate determination"]
  | .calculateSequentialTransition =>
      [originalPaper 183 "calculate coherent and measured transition probabilities",
       originalPaper 184 "average uncontrolled phase changes"]
  | .deriveSequentialTransition =>
      [originalPaper 184
        "retain physically distinct sequences, selection, and linearity assessment"]
  | .supplyRoleAssessment =>
      [originalPaper 175 "classify equation (1) as an intervention accuracy relation"
        .normalizedStatement,
       originalPaper 180 "classify equation (6) as a selected packet calculation"
        .normalizedStatement]
  | .deriveRoleDistinction =>
      [originalPaper 175 "retain the microscope role" .normalizedStatement,
       originalPaper 180 "retain the distinct Gaussian-transform role"
        .normalizedStatement]
  | .stateHighExcitationSetup =>
      [originalPaper 184 "state the high-excitation packet proposal",
       originalPaper 185
        "state the conditional harmonic-spectrum consequence of permanent periodicity"
        .normalizedStatement]
  | .assessHighExcitation =>
      [originalPaper 185 "compare spectral harmonics and packet spreading"]
  | .deriveHighExcitationResult =>
      [originalPaper 185 "retain the oscillator exception and observation requirement"]
  | .stateRepeatedObservationSetup =>
      [originalPaper 185 "prepare successive position observations"]
  | .supplyRepeatedObservationCalculation =>
      [originalPaper 186 "spread, sample, and relocalize the probability packet"]
  | .deriveTrajectoryLimit =>
      [originalPaper 185 "interpret the observed path",
       originalPaper 186
        "retain statistical interpolation and classical equations within finite accuracy"]
  | .stateFreePacketSetup =>
      [originalPaper 186 "state free-particle equations and two initial-data cases"]
  | .calculateFreePacket =>
      [originalPaper 187 "calculate equations (10)-(13)",
       originalPaper 188 "calculate equations (14)-(17)"]
  | .deriveFreePacketResult =>
      [originalPaper 188 "retain classical centre and packet broadening"]
  | .stateGratingSetup =>
      [originalPaper 188 "state the electron-grating comparison"]
  | .calculateGratingClassicality =>
      [originalPaper 189 "localize impact and recalculate wavelength and direction"]
  | .deriveGratingResult =>
      [originalPaper 189 "separate ensemble difference from single-path refutation"]
  | .stateJumpTimeSetup =>
      [originalPaper 189 "state radiative transition and time-binned energy procedure"]
  | .calculateJumpTimeResolution =>
      [originalPaper 190 "calculate state updates and transition-time resolution"]
  | .deriveJumpTimeResult =>
      [originalPaper 190 "retain the smallest energy-distinguishing time bin"]
  | .stateCausalSetup =>
      [originalPaper 197 "retain exact measurable conservation relations"]
  | .supplyCausalAssessment =>
      [originalPaper 197 "assess complete knowledge and hidden causal worlds"]
  | .deriveCausalInterpretation =>
      [originalPaper 197 "state the observational task of physics"]
  | .stateScopeSetup =>
      [originalPaper 196 "mark equation (1) qualitative",
       originalPaper 198 "state the addendum's application scope"
        .laterClarification]
  | .supplyScopeAssessment =>
      [originalPaper 196 "separate mathematical representation from literal ontology",
       originalPaper 198 "supply the remaining proof-stage scope qualifications"
        .laterClarification]
  | .deriveQualifiedScope =>
      [originalPaper 198 "retain the corrected and qualified conclusion"
        .laterClarification]
  | .stateResonanceSetup =>
      [originalPaper 191 "state the phase-defined resonance-fluorescence setup"]
  | .calculateResonanceFluorescence =>
      [originalPaper 192 "separate energy beams and destroy phase coherence",
       originalPaper 193 "calculate disappearance of the periodic term"]
  | .deriveQualifiedResonance =>
      [originalPaper 193 "retain the phase-energy calculation",
       originalPaper 198 "apply the proof-stage correction" .laterClarification]
  | .stateWeakQuantizationSetup =>
      [originalPaper 193 "state interrupted periodic motion"]
  | .calculateWeakQuantization =>
      [originalPaper 194 "calculate finite-interval energy resolution"]
  | .deriveWeakQuantizationResult =>
      [originalPaper 194 "remove discrete-energy meaning below one period"]
  | .stateCoupledRotorSetup =>
      [originalPaper 194 "state the rotor-rack compound system"]
  | .calculateCoupledRotor =>
      [originalPaper 195 "retain coupling, decoupling, and subsystem energy distinctions"]
  | .deriveCoupledRotorResult =>
      [originalPaper 195 "separate coupled-system and rotor spectra"]
  | .assembleCompletePaper =>
      [originalPaper 172 "assemble the complete article" .reconstructedStep,
       originalPaper 198 "retain all proof-stage corrections" .laterClarification]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def operationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalMicroscope
    kind := .operationalAccuracyAndDisturbance
    dependsOn := []
    steps := [.stateMicroscopeSetup, .stateMicroscopeCorrection,
      .supplyMicroscopeCalculation, .realizeMeasurementDisturbance,
      .deriveOperationalUncertainty]
    outputs := [.disturbance, .operationalResult] }

def operationalKinematicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalKinematics
    kind := .operationalKinematicDefinition
    dependsOn := []
    steps := [.stateOperationalKinematicsSetup,
      .calculateOperationalKinematics, .deriveOperationalKinematics]
    outputs := [.operationalKinematicsResult] }

def energyTimeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .energyTimeMeasurement
    kind := .energyTimeAccuracy
    dependsOn := []
    steps := [.stateEnergyTimeSetup, .calculateEnergyTime, .deriveEnergyTime]
    outputs := [.energyTimeResult] }

def gaussianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selectedGaussian
    kind := .selectedPacketTransformation
    dependsOn := []
    steps := [.stateGaussianSetup, .supplyGaussianCalculation,
      .deriveGaussianRelation, .retainGaussianFormula]
    outputs := [.gaussianFormula, .gaussianResult] }

def experimentalValueContextRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentalValueContext
    kind := .experimentRelativeValueAssignment
    dependsOn := []
    steps := [.stateExperimentalValueContextSetup,
      .calculateExperimentalValueContext, .deriveExperimentalValueContext]
    outputs := [.experimentalValueContextResult] }

def sequentialTransitionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sequentialTransition
    kind := .coherentVersusMeasuredTransition
    dependsOn := [.experimentalValueContext]
    steps := [.stateSequentialTransitionSetup, .calculateSequentialTransition,
      .deriveSequentialTransition]
    outputs := [.sequentialTransitionResult] }

def roleDistinctionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalGaussianDistinction
    kind := .operationalVersusPreparedStateInterpretation
    dependsOn := [.operationalMicroscope, .selectedGaussian]
    steps := [.supplyRoleAssessment, .deriveRoleDistinction]
    outputs := [.roleDistinction] }

def highExcitationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .highExcitationClassicalLimit
    kind := .highExcitationClassicalLimitObstruction
    dependsOn := []
    steps := [.stateHighExcitationSetup, .assessHighExcitation,
      .deriveHighExcitationResult]
    outputs := [.highExcitationResult] }

def trajectoryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .repeatedObservationTrajectory
    kind := .observationDefinedTrajectory
    dependsOn := [.operationalMicroscope, .highExcitationClassicalLimit]
    steps := [.stateRepeatedObservationSetup,
      .supplyRepeatedObservationCalculation, .deriveTrajectoryLimit]
    outputs := [.trajectoryResult] }

def freePacketRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .freePacketSpreading
    kind := .freePacketEvolution
    dependsOn := [.selectedGaussian, .repeatedObservationTrajectory]
    steps := [.stateFreePacketSetup, .calculateFreePacket,
      .deriveFreePacketResult]
    outputs := [.freePacketResult] }

def gratingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gratingClassicality
    kind := .gratingLocalizationClassicality
    dependsOn := [.operationalMicroscope, .repeatedObservationTrajectory]
    steps := [.stateGratingSetup, .calculateGratingClassicality,
      .deriveGratingResult]
    outputs := [.gratingResult] }

def jumpTimeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .jumpTimeResolution
    kind := .transitionTimeDetermination
    dependsOn := [.energyTimeMeasurement]
    steps := [.stateJumpTimeSetup, .calculateJumpTimeResolution,
      .deriveJumpTimeResult]
    outputs := [.jumpTimeResult] }

def causalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .causalityAndDescription
    kind := .causalAndObservationalInterpretation
    dependsOn := [.operationalMicroscope, .sequentialTransition,
      .repeatedObservationTrajectory]
    steps := [.stateCausalSetup, .supplyCausalAssessment,
      .deriveCausalInterpretation]
    outputs := [.causalResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .addendumAndScope
    kind := .proofStageCorrectionAndScope
    dependsOn := [.operationalMicroscope]
    steps := [.stateScopeSetup, .supplyScopeAssessment,
      .deriveQualifiedScope]
    outputs := [.scopeResult] }

def resonanceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedResonanceFluorescence
    kind := .qualifiedResonancePhaseEnergy
    dependsOn := [.addendumAndScope]
    steps := [.stateResonanceSetup, .calculateResonanceFluorescence,
      .deriveQualifiedResonance]
    outputs := [.qualifiedResonanceResult] }

def weakQuantizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .weakQuantization
    kind := .finiteIntervalWeakQuantization
    dependsOn := [.energyTimeMeasurement]
    steps := [.stateWeakQuantizationSetup, .calculateWeakQuantization,
      .deriveWeakQuantizationResult]
    outputs := [.weakQuantizationResult] }

def coupledRotorRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coupledRotorDistinction
    kind := .coupledSubsystemEnergyDistinction
    dependsOn := [.weakQuantization]
    steps := [.stateCoupledRotorSetup, .calculateCoupledRotor,
      .deriveCoupledRotorResult]
    outputs := [.coupledRotorResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper
    kind := .completeAssessment
    dependsOn := [.operationalMicroscope, .operationalKinematics,
      .energyTimeMeasurement, .selectedGaussian, .experimentalValueContext,
      .sequentialTransition, .operationalGaussianDistinction,
      .highExcitationClassicalLimit, .repeatedObservationTrajectory,
      .freePacketSpreading, .gratingClassicality, .jumpTimeResolution,
      .causalityAndDescription, .addendumAndScope,
      .qualifiedResonanceFluorescence, .weakQuantization,
      .coupledRotorDistinction]
    steps := [.assembleCompletePaper]
    outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [operationalRoute, operationalKinematicsRoute, energyTimeRoute,
    gaussianRoute, experimentalValueContextRoute, sequentialTransitionRoute,
    roleDistinctionRoute, highExcitationRoute, trajectoryRoute,
    freePacketRoute, gratingRoute, jumpTimeRoute, causalRoute, scopeRoute,
    resonanceRoute, weakQuantizationRoute, coupledRotorRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Heisenberg quantum kinematics, transitions, classicality, and scope argument (1927)"
    sources :=
      [originalPaper 172 "complete original article, pp. 172-198"]
    claims := claims
    steps := steps
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem selected_gaussian_route_exposes_equations_three_through_six_formula :
    gaussianRoute.steps =
        [.stateGaussianSetup, .supplyGaussianCalculation,
          .deriveGaussianRelation, .retainGaussianFormula] /\
      gaussianRoute.outputs = [.gaussianFormula, .gaussianResult] /\
      argument.stepRule? .retainGaussianFormula =
        some ([.gaussianResult], .gaussianFormula) := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    operationalRoute.dependsOn = [] ∧
      operationalKinematicsRoute.dependsOn = [] ∧
      energyTimeRoute.dependsOn = [] ∧
      gaussianRoute.dependsOn = [] ∧
      experimentalValueContextRoute.dependsOn = [] ∧
      sequentialTransitionRoute.dependsOn = [.experimentalValueContext] ∧
      roleDistinctionRoute.dependsOn =
        [.operationalMicroscope, .selectedGaussian] ∧
      highExcitationRoute.dependsOn = [] ∧
      trajectoryRoute.dependsOn =
        [.operationalMicroscope, .highExcitationClassicalLimit] ∧
      freePacketRoute.dependsOn =
        [.selectedGaussian, .repeatedObservationTrajectory] ∧
      gratingRoute.dependsOn =
        [.operationalMicroscope, .repeatedObservationTrajectory] ∧
      jumpTimeRoute.dependsOn = [.energyTimeMeasurement] ∧
      causalRoute.dependsOn =
        [.operationalMicroscope, .sequentialTransition,
          .repeatedObservationTrajectory] ∧
      scopeRoute.dependsOn = [.operationalMicroscope] ∧
      resonanceRoute.dependsOn = [.addendumAndScope] ∧
      weakQuantizationRoute.dependsOn = [.energyTimeMeasurement] ∧
      coupledRotorRoute.dependsOn = [.weakQuantization] ∧
      completeRoute.dependsOn =
        [.operationalMicroscope, .operationalKinematics,
          .energyTimeMeasurement, .selectedGaussian,
          .experimentalValueContext, .sequentialTransition,
          .operationalGaussianDistinction,
          .highExcitationClassicalLimit, .repeatedObservationTrajectory,
          .freePacketSpreading, .gratingClassicality, .jumpTimeResolution,
          .causalityAndDescription, .addendumAndScope,
          .qualifiedResonanceFluorescence, .weakQuantization,
          .coupledRotorDistinction] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds operationalRoute = [] ∧
      routedArgument.routeDependencyIds operationalKinematicsRoute = [] ∧
      routedArgument.routeDependencyIds energyTimeRoute = [] ∧
      routedArgument.routeDependencyIds gaussianRoute = [] ∧
      routedArgument.routeDependencyIds experimentalValueContextRoute = [] ∧
      routedArgument.routeDependencyIds sequentialTransitionRoute =
        [.experimentalValueContext] ∧
      routedArgument.routeDependencyIds roleDistinctionRoute =
        [.operationalMicroscope, .selectedGaussian] ∧
      routedArgument.routeDependencyIds highExcitationRoute = [] ∧
      routedArgument.routeDependencyIds trajectoryRoute =
        [.operationalMicroscope, .highExcitationClassicalLimit] ∧
      routedArgument.routeDependencyIds freePacketRoute =
        [.selectedGaussian, .repeatedObservationTrajectory,
          .operationalMicroscope, .highExcitationClassicalLimit] ∧
      routedArgument.routeDependencyIds gratingRoute =
        [.operationalMicroscope, .repeatedObservationTrajectory,
          .highExcitationClassicalLimit] ∧
      routedArgument.routeDependencyIds jumpTimeRoute =
        [.energyTimeMeasurement] ∧
      routedArgument.routeDependencyIds causalRoute =
        [.operationalMicroscope, .sequentialTransition,
          .repeatedObservationTrajectory, .experimentalValueContext,
          .highExcitationClassicalLimit] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.operationalMicroscope] ∧
      routedArgument.routeDependencyIds resonanceRoute =
        [.addendumAndScope, .operationalMicroscope] ∧
      routedArgument.routeDependencyIds weakQuantizationRoute =
        [.energyTimeMeasurement] ∧
      routedArgument.routeDependencyIds coupledRotorRoute =
        [.weakQuantization, .energyTimeMeasurement] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.operationalMicroscope, .operationalKinematics,
          .energyTimeMeasurement, .selectedGaussian,
          .experimentalValueContext, .sequentialTransition,
          .operationalGaussianDistinction,
          .highExcitationClassicalLimit, .repeatedObservationTrajectory,
          .freePacketSpreading, .gratingClassicality, .jumpTimeResolution,
          .causalityAndDescription, .addendumAndScope,
          .qualifiedResonanceFluorescence, .weakQuantization,
          .coupledRotorDistinction] := by
  native_decide

theorem routes_expose_declared_dependency_outputs :
    operationalRoute.outputs = [.disturbance, .operationalResult] ∧
      operationalKinematicsRoute.outputs = [.operationalKinematicsResult] ∧
      energyTimeRoute.outputs = [.energyTimeResult] ∧
      gaussianRoute.outputs = [.gaussianFormula, .gaussianResult] ∧
      experimentalValueContextRoute.outputs =
        [.experimentalValueContextResult] ∧
      sequentialTransitionRoute.outputs = [.sequentialTransitionResult] ∧
      roleDistinctionRoute.outputs = [.roleDistinction] ∧
      highExcitationRoute.outputs = [.highExcitationResult] ∧
      trajectoryRoute.outputs = [.trajectoryResult] ∧
      freePacketRoute.outputs = [.freePacketResult] ∧
      gratingRoute.outputs = [.gratingResult] ∧
      jumpTimeRoute.outputs = [.jumpTimeResult] ∧
      causalRoute.outputs = [.causalResult] ∧
      scopeRoute.outputs = [.scopeResult] ∧
      resonanceRoute.outputs = [.qualifiedResonanceResult] ∧
      weakQuantizationRoute.outputs = [.weakQuantizationResult] ∧
      coupledRotorRoute.outputs = [.coupledRotorResult] ∧
      completeRoute.outputs = [.completePaperResult] := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateSequentialTransitionSetup =
        some ([], .sequentialTransitionSetup) ∧
      argument.stepRule? .stateRepeatedObservationSetup =
        some ([], .observationSetup) ∧
      argument.stepRule? .stateFreePacketSetup =
        some ([], .freePacketSetup) ∧
      argument.stepRule? .stateGratingSetup =
        some ([], .gratingSetup) ∧
      argument.stepRule? .stateJumpTimeSetup =
        some ([], .jumpTimeSetup) ∧
      argument.stepRule? .stateCausalSetup =
        some ([], .causalSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) ∧
      argument.stepRule? .stateResonanceSetup =
        some ([], .resonanceSetup) ∧
      argument.stepRule? .stateWeakQuantizationSetup =
        some ([], .weakQuantizationSetup) ∧
      argument.stepRule? .stateCoupledRotorSetup =
        some ([], .coupledRotorSetup) := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyMicroscopeCalculation =
        some ([], .microscopeCalculation) ∧
      argument.stepRule? .calculateOperationalKinematics =
        some ([], .operationalKinematicsCalculation) ∧
      argument.stepRule? .calculateEnergyTime =
        some ([], .energyTimeCalculation) ∧
      argument.stepRule? .supplyGaussianCalculation =
        some ([], .gaussianCalculation) ∧
      argument.stepRule? .calculateExperimentalValueContext =
        some ([], .experimentalValueContextCalculation) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateSequentialTransition =
        some ([], .sequentialTransitionCalculation) ∧
      argument.stepRule? .supplyRoleAssessment =
        some ([], .roleAssessment) ∧
      argument.stepRule? .assessHighExcitation =
        some ([], .highExcitationAssessment) ∧
      argument.stepRule? .supplyRepeatedObservationCalculation =
        some ([], .observationCalculation) ∧
      argument.stepRule? .calculateFreePacket =
        some ([], .freePacketCalculation) ∧
      argument.stepRule? .calculateGratingClassicality =
        some ([], .gratingCalculation) ∧
      argument.stepRule? .calculateJumpTimeResolution =
        some ([], .jumpTimeCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyCausalAssessment =
        some ([], .causalAssessment) ∧
      argument.stepRule? .supplyScopeAssessment =
        some ([], .scopeAssessment) ∧
      argument.stepRule? .calculateResonanceFluorescence =
        some ([], .resonanceCalculation) ∧
      argument.stepRule? .calculateWeakQuantization =
        some ([], .weakQuantizationCalculation) ∧
      argument.stepRule? .calculateCoupledRotor =
        some ([], .coupledRotorCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .realizeMeasurementDisturbance =
        some ([.microscopeSetup], .disturbance) ∧
      argument.stepRule? .deriveOperationalUncertainty =
        some
          ([.microscopeSetup, .microscopeCorrection,
            .microscopeCalculation, .disturbance],
            .operationalResult) ∧
      argument.stepRule? .deriveOperationalKinematics =
        some
          ([.operationalKinematicsSetup,
            .operationalKinematicsCalculation],
            .operationalKinematicsResult) ∧
      argument.stepRule? .deriveEnergyTime =
        some
          ([.energyTimeSetup, .energyTimeCalculation],
            .energyTimeResult) ∧
      argument.stepRule? .deriveGaussianRelation =
        some
          ([.gaussianSetup, .gaussianCalculation],
            .gaussianResult) ∧
      argument.stepRule? .retainGaussianFormula =
        some ([.gaussianResult], .gaussianFormula) ∧
      argument.stepRule? .deriveExperimentalValueContext =
        some
          ([.experimentalValueContextSetup,
            .experimentalValueContextCalculation],
            .experimentalValueContextResult) := by
  native_decide

theorem middle_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSequentialTransition =
        some
          ([.experimentalValueContextResult,
            .sequentialTransitionSetup,
            .sequentialTransitionCalculation],
            .sequentialTransitionResult) ∧
      argument.stepRule? .deriveRoleDistinction =
        some
          ([.operationalResult, .gaussianResult, .roleAssessment],
            .roleDistinction) ∧
      argument.stepRule? .deriveHighExcitationResult =
        some
          ([.highExcitationSetup, .highExcitationAssessment],
            .highExcitationResult) ∧
      argument.stepRule? .deriveTrajectoryLimit =
        some
          ([.operationalResult, .highExcitationResult,
            .observationSetup, .observationCalculation],
            .trajectoryResult) ∧
      argument.stepRule? .deriveFreePacketResult =
        some
          ([.gaussianResult, .trajectoryResult,
            .freePacketSetup, .freePacketCalculation],
            .freePacketResult) ∧
      argument.stepRule? .deriveGratingResult =
        some
          ([.operationalResult, .trajectoryResult,
            .gratingSetup, .gratingCalculation],
            .gratingResult) ∧
      argument.stepRule? .deriveJumpTimeResult =
        some
          ([.energyTimeResult, .jumpTimeSetup,
            .jumpTimeCalculation],
            .jumpTimeResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCausalInterpretation =
        some
          ([.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment],
            .causalResult) ∧
      argument.stepRule? .deriveQualifiedScope =
        some
          ([.operationalResult, .scopeSetup, .scopeAssessment],
            .scopeResult) ∧
      argument.stepRule? .deriveQualifiedResonance =
        some
          ([.scopeResult, .resonanceSetup, .resonanceCalculation],
            .qualifiedResonanceResult) ∧
      argument.stepRule? .deriveWeakQuantizationResult =
        some
          ([.energyTimeResult, .weakQuantizationSetup,
            .weakQuantizationCalculation],
            .weakQuantizationResult) ∧
      argument.stepRule? .deriveCoupledRotorResult =
        some
          ([.weakQuantizationResult, .coupledRotorSetup,
            .coupledRotorCalculation],
            .coupledRotorResult) ∧
      argument.stepRule? .assembleCompletePaper =
        some
          ([.operationalResult, .operationalKinematicsResult,
            .energyTimeResult, .gaussianResult,
            .experimentalValueContextResult,
            .sequentialTransitionResult, .roleDistinction,
            .highExcitationResult, .trajectoryResult,
            .freePacketResult, .gratingResult, .jumpTimeResult,
            .causalResult, .scopeResult, .qualifiedResonanceResult,
            .weakQuantizationResult, .coupledRotorResult],
            .completePaperResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .sequentialTransitionResult .deriveExperimentalValueContext ∧
      argument.ClaimReliesOnStep
        .roleDistinction .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .roleDistinction .deriveGaussianRelation ∧
      argument.ClaimReliesOnStep
        .trajectoryResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .trajectoryResult .deriveHighExcitationResult ∧
      argument.ClaimReliesOnStep
        .freePacketResult .deriveGaussianRelation ∧
      argument.ClaimReliesOnStep
        .freePacketResult .deriveTrajectoryLimit ∧
      argument.ClaimReliesOnStep
        .gratingResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .gratingResult .deriveTrajectoryLimit ∧
      argument.ClaimReliesOnStep
        .jumpTimeResult .deriveEnergyTime ∧
      argument.ClaimReliesOnStep
        .causalResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .causalResult .deriveSequentialTransition ∧
      argument.ClaimReliesOnStep
        .causalResult .deriveTrajectoryLimit ∧
      argument.ClaimReliesOnStep
        .scopeResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .qualifiedResonanceResult .deriveQualifiedScope ∧
      argument.ClaimReliesOnStep
        .weakQuantizationResult .deriveEnergyTime ∧
      argument.ClaimReliesOnStep
        .coupledRotorResult .deriveWeakQuantizationResult := by
  native_decide

theorem new_calculation_routes_retain_deferred_status :
    argument.ClaimReliesOnJustification
        .operationalKinematicsResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .energyTimeResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .experimentalValueContextResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .sequentialTransitionResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .freePacketResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .gratingResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .jumpTimeResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .qualifiedResonanceResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .weakQuantizationResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .coupledRotorResult .deferredCalculation := by
  native_decide

theorem complete_result_consumes_every_substantive_route :
    argument.ClaimReliesOnStep
        .completePaperResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveOperationalKinematics ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveEnergyTime ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveGaussianRelation ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveExperimentalValueContext ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveSequentialTransition ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveRoleDistinction ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveHighExcitationResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveTrajectoryLimit ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveFreePacketResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveGratingResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveJumpTimeResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveCausalInterpretation ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveQualifiedScope ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveQualifiedResonance ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveWeakQuantizationResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveCoupledRotorResult := by
  native_decide

theorem
    operational_uncertainty_drives_trajectory_while_gaussian_reenters_free_packet :
    argument.ClaimIndependentOfStep
        .gaussianResult .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .roleDistinction .deriveOperationalUncertainty ∧
      argument.ClaimReliesOnStep
        .roleDistinction .deriveGaussianRelation ∧
      argument.ClaimReliesOnStep
        .trajectoryResult .deriveOperationalUncertainty ∧
      argument.ClaimIndependentOfStep
        .trajectoryResult .deriveGaussianRelation ∧
      argument.ClaimReliesOnStep
        .freePacketResult .deriveGaussianRelation := by
  decide

theorem corrected_microscope_result_retains_addendum_mechanism :
    argument.ClaimReliesOnStep
        .operationalResult .stateMicroscopeCorrection ∧
      argument.ClaimReliesOnStep
        .operationalResult .supplyMicroscopeCalculation := by
  decide

theorem trajectory_limit_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .trajectoryResult .interpretiveInference := by
  decide

theorem causal_conclusion_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .causalResult .interpretiveInference := by
  decide

theorem qualified_scope_retains_physical_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .scopeResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .scopeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Heisenberg1927
