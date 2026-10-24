import PhysicsLogic.Logic.Route

/-!
# Dürr-Goldstein-Zanghì 1992 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The physical semantics are in
`PhysicsLogic.Papers.DurrGoldsteinZanghi1992`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open PhysicsLogic.Logic

inductive Atom where
  | guidedDynamicsSetup
  | guidanceLawCalculation
  | guidedDynamicsResult
  | initialQuantumEquilibriumDensity
  | ensembleGuidanceContinuityCalculation
  | waveCurrentContinuityCalculation
  | currentVelocitySubstitutionCalculation
  | commonGuidedContinuityCalculation
  | equivarianceSetup
  | equivarianceCalculation
  | establishedEquivariance
  | subsystemWaveSetup
  | subsystemWaveCalculation
  | subsystemWaveResult
  | universalEquilibriumMeasure
  | conditionalProbabilityCalculation
  | fundamentalConditionalProbability
  | equalTimeStatisticsSetup
  | simultaneousProductWave
  | empiricalTestSetup
  | equalTimeIndependenceCalculation
  | weakLawCalculation
  | empiricalFrequencyCalculation
  | equalTimeEmpiricalStatistics
  | typicalitySetup
  | typicalityCalculation
  | typicalityBridge
  | typicalSingleWorldStatistics
  | timeCollectionSetup
  | perTimeTypicalityInputs
  | timeCollectionResult
  | randomSystemSelection
  | randomSystemSetup
  | randomSystemConditionalCalculation
  | selectedWaveNonrandom
  | priorRecordsRetained
  | multitimeStatisticsCalculation
  | randomSystemMultitimeStatistics
  | informationEnvironmentGrounded
  | absoluteUncertaintyBridge
  | actualConfiguration
  | absoluteUncertainty
  | scopeAssessment
  | qualifiedPaperConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | guidedSetup
  | guidanceCalculation
  | guidedResult
  | initialDensityAgreement
  | ensembleContinuityCalculation
  | waveCurrentCalculation
  | currentVelocitySubstitution
  | commonContinuityCalculation
  | equivarianceSetup
  | equivarianceCalculation
  | equivarianceResult
  | subsystemSetup
  | subsystemCalculation
  | subsystemResult
  | universalMeasure
  | conditionalCalculation
  | conditionalResult
  | equalTimeSetup
  | productWave
  | empiricalTests
  | independenceCalculation
  | weakLaw
  | frequencyCalculation
  | equalTimeResult
  | typicalitySetup
  | typicalityCalculation
  | typicalityBridge
  | typicalityResult
  | timeCollectionSetup
  | perTimeInputs
  | timeCollectionResult
  | randomSelection
  | randomSetup
  | randomCalculation
  | selectedWave
  | priorRecords
  | multitimeCalculation
  | multitimeResult
  | informationGrounding
  | uncertaintyBridge
  | actualConfiguration
  | uncertaintyResult
  | scope
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateGuidedSetup
  | supplyGuidanceCalculation
  | deriveGuidedResult
  | stateInitialDensityAgreement
  | supplyEnsembleContinuityCalculation
  | supplyWaveCurrentContinuityCalculation
  | supplyCurrentVelocitySubstitutionCalculation
  | supplyCommonContinuityCalculation
  | deriveEquivarianceSetup
  | supplyEquivarianceCalculation
  | deriveEquivarianceResult
  | stateSubsystemSetup
  | supplySubsystemCalculation
  | deriveSubsystemResult
  | stateUniversalMeasure
  | supplyConditionalCalculation
  | deriveConditionalResult
  | stateProductWave
  | stateEmpiricalTests
  | deriveEqualTimeSetup
  | supplyIndependenceCalculation
  | supplyWeakLaw
  | supplyFrequencyCalculation
  | deriveEqualTimeResult
  | stateTypicalitySetup
  | supplyTypicalityCalculation
  | stateTypicalityBridge
  | deriveTypicalityResult
  | stateTimeCollectionSetup
  | supplyPerTimeInputs
  | deriveTimeCollectionResult
  | stateRandomSelection
  | deriveRandomSetup
  | supplyRandomCalculation
  | stateSelectedWave
  | statePriorRecords
  | supplyMultitimeCalculation
  | deriveMultitimeResult
  | stateInformationGrounding
  | stateUncertaintyBridge
  | stateActualConfiguration
  | deriveUncertaintyResult
  | stateScope
  | assembleQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | guidedDynamics
  | densityEquivariance
  | subsystemWave
  | conditionalProbability
  | equalTimeStatistics
  | typicalSingleWorldStatistics
  | commonMeasureTimeCollection
  | randomSystemMultitime
  | absoluteUncertainty
  | paperScope
deriving DecidableEq, Repr

inductive RouteKind where
  | symmetrySelectedGuidedDynamics
  | continuityEquationEquivariance
  | effectiveAndConditionalSubsystemWave
  | universalToSubsystemConditionalProbability
  | singleWorldEmpiricalFrequency
  | quantumEquilibriumTypicality
  | commonInitialMeasureTimeTypicality
  | environmentSelectedMultitimeExperiment
  | environmentGroundedKnowledgeLimitation
  | typicalityAndNonrelativisticScope
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Dürr, S. Goldstein, and N. Zanghì, Quantum Equilibrium and the Origin of Absolute Uncertainty, Journal of Statistical Physics 67 (1992), 843-907"
    locator :=
      "archived author PDF p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .guidedSetup .guidedDynamicsSetup .setupPremise
      [originalPaper 10
        "Section 3 begins with Schrödinger evolution, actual particle positions, and symmetry requirements for the velocity law"],
    paperClaim .guidanceCalculation .guidanceLawCalculation .intermediate
      [originalPaper 12
        "equation (3.8): homogeneity, time reversal, and Galilean boosts select v = (hbar/m) Im(grad psi / psi)"
        .reconstructedStep],
    paperClaim .guidedResult .guidedDynamicsResult .mainConclusion
      [originalPaper 13
        "equations (3.9)-(3.12): the complex guidance law and Schrodinger evolution are first order and determine the state history from initial wave and configuration"],

    paperClaim .initialDensityAgreement
      .initialQuantumEquilibriumDensity .setupPremise
      [originalPaper 14
        "the selected ensemble density initially agrees with the wave density"],
    paperClaim .ensembleContinuityCalculation
      .ensembleGuidanceContinuityCalculation .intermediate
      [originalPaper 15
        "equation (3.15): guidance transports the ensemble density by partial_t rho + div(rho v) = 0"
        .reconstructedStep],
    paperClaim .waveCurrentCalculation
      .waveCurrentContinuityCalculation .intermediate
      [originalPaper 15
        "equations (3.17)-(3.18): J = |psi|^2 v and J_k = hbar/(2 i m_k)(psi* grad_k psi - psi grad_k psi*) identify the Schrodinger probability current"
        .reconstructedStep],
    paperClaim .currentVelocitySubstitution
      .currentVelocitySubstitutionCalculation .intermediate
      [originalPaper 15
        "substitute the equation-(3.17) current identity J = |psi|^2 v into current continuity to obtain wave guidance continuity"
        .reconstructedStep],
    paperClaim .commonContinuityCalculation
      .commonGuidedContinuityCalculation .intermediate
      [originalPaper 15
        "combine ensemble and wave guidance-continuity equations into one common evolution"
        .reconstructedStep],
    paperClaim .equivarianceSetup .equivarianceSetup .intermediate
      [originalPaper 14
        "initial agreement and the calculated common guided evolution form the equivariance setup"
        .reconstructedStep],
    paperClaim .equivarianceCalculation .equivarianceCalculation .intermediate
      [originalPaper 15
        "equation (3.16): its precise finite-measure footnote makes wave evolution and configuration-measure transport commute; the analytic flow realization and regularity remain explicit inputs"
        .reconstructedStep],
    paperClaim .equivarianceResult .establishedEquivariance .mainConclusion
      [originalPaper 15
        "the time-dependent squared-wave measure is equivariant under Bohmian evolution, not necessarily stationary"],

    paperClaim .subsystemSetup .subsystemWaveSetup .setupPremise
      [originalPaper 22
        "equations (5.2)-(5.3): split the generic and actual universal configurations into subsystem and environment coordinates"],
    paperClaim .subsystemCalculation .subsystemWaveCalculation .intermediate
      [originalPaper 25
        "equations (5.17)-(5.18): Psi(x,y)=psi(x)Phi(y)+Psi_perp(x,y), macroscopically disjoint environment supports, and Y in supp Phi select one effective branch"
        .reconstructedStep],
    paperClaim .subsystemResult .subsystemWaveResult .mainConclusion
      [originalPaper 26
        "equation (5.19): the conditional wave psi(x)=Psi(x,Y) generates the subsystem velocity and agrees with an occupied effective branch up to a nonzero constant"],

    paperClaim .universalMeasure .universalEquilibriumMeasure .setupPremise
      [originalPaper 30
        "Section 6 fixes the universal wave and uses its squared density as the universal equilibrium measure"],
    paperClaim .conditionalCalculation
      .conditionalProbabilityCalculation .intermediate
      [originalPaper 31
        "disintegrate the universal equivariant squared density at the actual environment; footnote 24 requires the conditional wave to be normalized"
        .reconstructedStep],
    paperClaim .conditionalResult
      .fundamentalConditionalProbability .mainConclusion
      [originalPaper 31
        "equation (6.1): P(X_t in dx | Y_t)=|psi_t(x)|^2 dx with normalized conditional wave; subsystem and environment are conditionally independent given that wave"],

    paperClaim .productWave .simultaneousProductWave .setupPremise
      [originalPaper 32
        "Section 7 considers many simultaneous subsystems with the same effective wave and the corresponding product wave"],
    paperClaim .empiricalTests .empiricalTestSetup .setupPremise
      [originalPaper 33
        "equations (7.3)-(7.5): a nonempty sample, bounded probes, positive tolerance, normalized conditional and Born laws, and a selected failure budget",
       originalPaper 34
        "equations (7.6)-(7.7): a finite nonempty test family with a sum of failure budgets",
       originalPaper 36
        "the admissible conditioned environments retain their own normalized laws and reliability bounds"],
    paperClaim .equalTimeSetup .equalTimeStatisticsSetup .intermediate
      [originalPaper 32
        "combine the conditional formula, selected product wave, and explicit empirical-test domain"
        .reconstructedStep],
    paperClaim .independenceCalculation
      .equalTimeIndependenceCalculation .intermediate
      [originalPaper 33
        "the conditional formula applied to the product wave makes the selected configurations conditionally independent and identically distributed"
        .reconstructedStep],
    paperClaim .weakLaw .weakLawCalculation .intermediate
      [originalPaper 33
        "equation (7.5): the weak law bounds the failure probability of each selected bounded test, not a particular initial configuration"
        .reconstructedStep],
    paperClaim .frequencyCalculation
      .empiricalFrequencyCalculation .intermediate
      [originalPaper 34
        "equations (7.6)-(7.7): a finite union bound controls joint test failure by the sum of per-test budgets"
        .reconstructedStep],
    paperClaim .equalTimeResult
      .equalTimeEmpiricalStatistics .mainConclusion
      [originalPaper 34
        "conditional product laws and weak-law estimates give high-measure agreement sets for the selected finite family",
       originalPaper 36
        "conditional reliability for every admissible environment is stronger than small unconditioned failure"],

    paperClaim .typicalitySetup .typicalitySetup .setupPremise
      [originalPaper 30
        "quantum equilibrium is used as a measure of typicality over initial universal configurations, not as an ensemble of universes"],
    paperClaim .typicalityCalculation .typicalityCalculation .intermediate
      [originalPaper 36
        "equations (7.13)-(7.16): integrate the environment-conditioned disagreement probabilities using the initial quantum-equilibrium measure"
        .reconstructedStep],
    paperClaim .typicalityBridge .typicalityBridge .intermediate
      [originalPaper 36
        "membership in the selected agreement set gives the stated finite-probe bounds after identifying the reference law with Born's law"
        .reconstructedStep],
    paperClaim .typicalityResult
      .typicalSingleWorldStatistics .mainConclusion
      [originalPaper 30
        "a typical initial configuration of the one actual universe yields empirical distributions governed by the quantum formalism",
       originalPaper 36
        "Section 7 realizes the equal-time instance of that typicality claim"],

    paperClaim .timeCollectionSetup .timeCollectionSetup .setupPremise
      [originalPaper 37
        "equation (7.17): a nonempty finite collection uses one initial Born measure; the subsystem Born references and measurable disagreement sets are identified explicitly"
        .reconstructedStep],
    paperClaim .perTimeInputs .perTimeTypicalityInputs .intermediate
      [originalPaper 36
        "equations (7.13)-(7.16) supply conditioned reliability and disintegration separately at every selected time"
        .reconstructedStep],
    paperClaim .timeCollectionResult .timeCollectionResult .mainConclusion
      [originalPaper 37
        "equation (7.17) controls the union by the sum of timewise failure budgets; the following most-times statement uses the average budget and a specified tolerated bad-time fraction"
        .reconstructedStep],

    paperClaim .randomSelection .randomSystemSelection .setupPremise
      [originalPaper 40
        "Section 9 defines a random system by requiring its selected subsystem and time to be recorded in its environment"],
    paperClaim .randomSetup .randomSystemSetup .intermediate
      [originalPaper 40
        "combine recorded selection with the fundamental conditional formula"
        .reconstructedStep],
    paperClaim .randomCalculation
      .randomSystemConditionalCalculation .intermediate
      [originalPaper 42
        "the fundamental conditional formula is extended to environment-selected random systems"
        .reconstructedStep],
    paperClaim .selectedWave .selectedWaveNonrandom .setupPremise
      [originalPaper 43
        "the experimental selection fixes the effective wave used for each selected trial"],
    paperClaim .priorRecords .priorRecordsRetained .setupPremise
      [originalPaper 43
        "earlier outcomes remain represented in the environment before later selections"],
    paperClaim .multitimeCalculation
      .multitimeStatisticsCalculation .intermediate
      [originalPaper 44
        "conditional factorization is iterated across the ordered recorded experiments"
        .reconstructedStep],
    paperClaim .multitimeResult
      .randomSystemMultitimeStatistics .mainConclusion
      [originalPaper 45
        "selected outcomes are independent with the quantum distributions under the stated record-retention conditions"],

    paperClaim .informationGrounding
      .informationEnvironmentGrounded .setupPremise
      [originalPaper 46
        "Section 11 requires any device, record, or knower carrying information about a subsystem to be grounded in its environment"],
    paperClaim .uncertaintyBridge
      .absoluteUncertaintyBridge .setupPremise
      [originalPaper 47
        "conditional independence blocks any environment-grounded selection from improving on the wave-density distribution"
        .reconstructedStep],
    paperClaim .actualConfiguration .actualConfiguration .setupPremise
      [originalPaper 48
        "the limitation concerns knowledge of an objective actual configuration rather than denial of that configuration"],
    paperClaim .uncertaintyResult .absoluteUncertainty .mainConclusion
      [originalPaper 49
        "all present knowledge of subsystem configuration is mediated by the wave, yielding absolute uncertainty and unpredictability"],

    paperClaim .scope .scopeAssessment .setupPremise
      [originalPaper 4
        "the analysis is nonrelativistic and suppresses explicit spin and indistinguishability",
       originalPaper 18
        "equivariance is not promoted into dynamical relaxation or ergodicity",
       originalPaper 52
        "quantum equilibrium is a global typicality measure distinct from thermodynamic equilibrium"],
    paperClaim .qualifiedConclusion
      .qualifiedPaperConclusion .mainConclusion
      [originalPaper 56
        "the final synthesis retains deterministic guided history, equilibrium statistics, absolute uncertainty, and the thermodynamic-nonequilibrium distinction"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateGuidedSetup, premises := [],
      conclusion := .guidedSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGuidanceCalculation, premises := [],
      conclusion := .guidanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGuidedResult,
      premises := [.guidedSetup, .guidanceCalculation],
      conclusion := .guidedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInitialDensityAgreement, premises := [],
      conclusion := .initialDensityAgreement, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEnsembleContinuityCalculation, premises := [],
      conclusion := .ensembleContinuityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyWaveCurrentContinuityCalculation, premises := [],
      conclusion := .waveCurrentCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyCurrentVelocitySubstitutionCalculation, premises := [],
      conclusion := .currentVelocitySubstitution,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyCommonContinuityCalculation, premises := [],
      conclusion := .commonContinuityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveEquivarianceSetup,
      premises := [.guidedResult, .initialDensityAgreement,
        .ensembleContinuityCalculation, .waveCurrentCalculation,
        .currentVelocitySubstitution, .commonContinuityCalculation],
      conclusion := .equivarianceSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyEquivarianceCalculation, premises := [],
      conclusion := .equivarianceCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveEquivarianceResult,
      premises := [.equivarianceSetup, .equivarianceCalculation],
      conclusion := .equivarianceResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSubsystemSetup, premises := [],
      conclusion := .subsystemSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySubsystemCalculation, premises := [],
      conclusion := .subsystemCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSubsystemResult,
      premises := [.subsystemSetup, .subsystemCalculation],
      conclusion := .subsystemResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateUniversalMeasure, premises := [],
      conclusion := .universalMeasure, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConditionalCalculation, premises := [],
      conclusion := .conditionalCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveConditionalResult,
      premises := [.equivarianceResult, .subsystemResult,
        .universalMeasure, .conditionalCalculation],
      conclusion := .conditionalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateProductWave, premises := [],
      conclusion := .productWave, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateEmpiricalTests, premises := [],
      conclusion := .empiricalTests, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveEqualTimeSetup,
      premises := [.conditionalResult, .productWave, .empiricalTests],
      conclusion := .equalTimeSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyIndependenceCalculation, premises := [],
      conclusion := .independenceCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .supplyWeakLaw, premises := [],
      conclusion := .weakLaw, inference := .computation,
      justification := .importedResult },
    { id := .supplyFrequencyCalculation, premises := [],
      conclusion := .frequencyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEqualTimeResult,
      premises := [.equalTimeSetup, .independenceCalculation,
        .weakLaw, .frequencyCalculation],
      conclusion := .equalTimeResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTypicalitySetup, premises := [],
      conclusion := .typicalitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTypicalityCalculation, premises := [],
      conclusion := .typicalityCalculation,
      inference := .computation,
      justification := .importedResult },
    { id := .stateTypicalityBridge, premises := [],
      conclusion := .typicalityBridge,
      inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveTypicalityResult,
      premises := [.equalTimeResult, .typicalitySetup,
        .typicalityCalculation, .typicalityBridge],
      conclusion := .typicalityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTimeCollectionSetup, premises := [],
      conclusion := .timeCollectionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPerTimeInputs, premises := [],
      conclusion := .perTimeInputs, inference := .computation,
      justification := .importedResult },
    { id := .deriveTimeCollectionResult,
      premises := [.timeCollectionSetup, .perTimeInputs],
      conclusion := .timeCollectionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRandomSelection, premises := [],
      conclusion := .randomSelection, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveRandomSetup,
      premises := [.conditionalResult, .randomSelection],
      conclusion := .randomSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyRandomCalculation, premises := [],
      conclusion := .randomCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSelectedWave, premises := [],
      conclusion := .selectedWave, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .statePriorRecords, premises := [],
      conclusion := .priorRecords, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMultitimeCalculation, premises := [],
      conclusion := .multitimeCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveMultitimeResult,
      premises := [.randomSetup, .randomCalculation, .selectedWave,
        .priorRecords, .multitimeCalculation],
      conclusion := .multitimeResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInformationGrounding, premises := [],
      conclusion := .informationGrounding, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateUncertaintyBridge, premises := [],
      conclusion := .uncertaintyBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateActualConfiguration, premises := [],
      conclusion := .actualConfiguration, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveUncertaintyResult,
      premises := [.conditionalResult, .informationGrounding,
        .uncertaintyBridge, .actualConfiguration],
      conclusion := .uncertaintyResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleQualifiedConclusion,
      premises := [.guidedResult, .equivarianceResult,
        .conditionalResult, .equalTimeResult, .typicalityResult,
        .multitimeResult, .uncertaintyResult, .scope],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateGuidedSetup =>
      [originalPaper 10 "state the nonrelativistic particle-wave setup"
        .reconstructedStep]
  | .supplyGuidanceCalculation =>
      [originalPaper 12 "derive equation (3.8): v=(hbar/m) Im(grad psi / psi)"
        .reconstructedStep]
  | .deriveGuidedResult =>
      [originalPaper 13 "combine the two first-order evolution laws"
        .reconstructedStep]
  | .stateInitialDensityAgreement =>
      [originalPaper 14 "state initial ensemble-wave density agreement"
        .reconstructedStep]
  | .supplyEnsembleContinuityCalculation =>
      [originalPaper 15 "supply equation (3.15): ensemble guidance continuity"
        .reconstructedStep]
  | .supplyWaveCurrentContinuityCalculation =>
      [originalPaper 15 "supply equations (3.17)-(3.18): wave current identity and its antisymmetric complex formula"
        .reconstructedStep]
  | .supplyCurrentVelocitySubstitutionCalculation =>
      [originalPaper 15 "substitute equation (3.17): J=|psi|^2 v"
        .reconstructedStep]
  | .supplyCommonContinuityCalculation =>
      [originalPaper 15 "combine both guidance-continuity equations"
        .reconstructedStep]
  | .deriveEquivarianceSetup =>
      [originalPaper 14 "derive initial agreement and common continuity evolution"
        .reconstructedStep]
  | .supplyEquivarianceCalculation =>
      [originalPaper 15 "apply continuity-equation uniqueness"
        .reconstructedStep]
  | .deriveEquivarianceResult =>
      [originalPaper 15 "establish equivariance"
        .reconstructedStep]
  | .stateSubsystemSetup =>
      [originalPaper 22 "apply equations (5.2)-(5.3): split subsystem from environment"
        .reconstructedStep]
  | .supplySubsystemCalculation =>
      [originalPaper 25 "apply equations (5.17)-(5.18): select the occupied macroscopically disjoint branch"
        .reconstructedStep]
  | .deriveSubsystemResult =>
      [originalPaper 26 "apply equation (5.19): identify the actual-environment conditional wave"
        .reconstructedStep]
  | .stateUniversalMeasure =>
      [originalPaper 30 "introduce the universal equilibrium measure"
        .reconstructedStep]
  | .supplyConditionalCalculation =>
      [originalPaper 31 "condition the squared universal density on the actual environment and normalize the conditional wave"
        .reconstructedStep]
  | .deriveConditionalResult =>
      [originalPaper 31 "derive the fundamental conditional formula"
        .reconstructedStep]
  | .stateProductWave =>
      [originalPaper 32 "select simultaneous systems with one product wave"
        .reconstructedStep]
  | .stateEmpiricalTests =>
      [originalPaper 33 "select the finite sample, bounded tests, positive tolerance, normalized laws, and reliability budgets"
        .reconstructedStep,
       originalPaper 36 "retain the admissible environment family and its conditional support"
        .reconstructedStep]
  | .deriveEqualTimeSetup =>
      [originalPaper 33 "combine product wave and conditional formula with the actual test domain"
        .reconstructedStep]
  | .supplyIndependenceCalculation =>
      [originalPaper 33 "derive conditional iid configurations"
        .reconstructedStep]
  | .supplyWeakLaw =>
      [originalPaper 33 "apply the weak law to bound each selected test's conditional failure probability"
        .reconstructedStep]
  | .supplyFrequencyCalculation =>
      [originalPaper 34 "combine the finite test family with the sum of failure budgets"
        .reconstructedStep]
  | .deriveEqualTimeResult =>
      [originalPaper 34 "retain high-measure agreement sets, without selecting the actual configuration"
        .reconstructedStep]
  | .stateTypicalitySetup =>
      [originalPaper 30 "state quantum equilibrium as the typicality measure for the actual universe"
        .reconstructedStep]
  | .supplyTypicalityCalculation =>
      [originalPaper 36 "use the exact disintegration identity to average conditional disagreement probabilities"
        .reconstructedStep]
  | .stateTypicalityBridge =>
      [originalPaper 36 "identify the agreement-set probe bounds with the source Born expectations"
        .reconstructedStep]
  | .deriveTypicalityResult =>
      [originalPaper 36 "derive one-universe empirical statistics only for a separately selected typical initial configuration"
        .reconstructedStep]
  | .stateRandomSelection =>
      [originalPaper 40 "state environment-recorded random-system selection"
        .reconstructedStep]
  | .stateTimeCollectionSetup =>
      [originalPaper 37 "identify one initial measure for all selected times, preserving its Born interpretation"
        .reconstructedStep]
  | .supplyPerTimeInputs =>
      [originalPaper 36 "supply every selected time's conditioned agreement and exact disintegration, not just the single earlier time"
        .reconstructedStep]
  | .deriveTimeCollectionResult =>
      [originalPaper 37 "apply the finite union bound and bound the expected bad-time fraction under the same measure; no independence is required"
        .reconstructedStep]
  | .deriveRandomSetup =>
      [originalPaper 40 "combine recorded selection with the conditional formula"
        .reconstructedStep]
  | .supplyRandomCalculation =>
      [originalPaper 42 "extend the conditional formula to random systems"
        .reconstructedStep]
  | .stateSelectedWave =>
      [originalPaper 43 "fix the selected effective wave"
        .reconstructedStep]
  | .statePriorRecords =>
      [originalPaper 43 "retain earlier records in later environments"
        .reconstructedStep]
  | .supplyMultitimeCalculation =>
      [originalPaper 44 "iterate the conditional factorization"
        .reconstructedStep]
  | .deriveMultitimeResult =>
      [originalPaper 45 "derive multitime quantum outcome statistics"
        .reconstructedStep]
  | .stateInformationGrounding =>
      [originalPaper 46 "ground possible information in the environment"
        .reconstructedStep]
  | .stateUncertaintyBridge =>
      [originalPaper 47 "interpret conditional independence as blocking improved knowledge"
        .reconstructedStep]
  | .stateActualConfiguration =>
      [originalPaper 48 "retain the objective actual configuration"
        .reconstructedStep]
  | .deriveUncertaintyResult =>
      [originalPaper 49 "derive absolute uncertainty"
        .reconstructedStep]
  | .stateScope =>
      [originalPaper 52 "separate typicality from relaxation and thermodynamic equilibrium"
        .reconstructedStep]
  | .assembleQualifiedConclusion =>
      [originalPaper 56 "assemble the qualified final conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def guidedDynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .guidedDynamics,
    kind := .symmetrySelectedGuidedDynamics,
    dependsOn := [],
    steps := [.stateGuidedSetup, .supplyGuidanceCalculation,
      .deriveGuidedResult],
    outputs := [.guidedResult] }

def equivarianceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityEquivariance,
    kind := .continuityEquationEquivariance,
    dependsOn := [.guidedDynamics],
    steps := [.stateInitialDensityAgreement,
      .supplyEnsembleContinuityCalculation,
      .supplyWaveCurrentContinuityCalculation,
      .supplyCurrentVelocitySubstitutionCalculation,
      .supplyCommonContinuityCalculation, .deriveEquivarianceSetup,
      .supplyEquivarianceCalculation, .deriveEquivarianceResult],
    outputs := [.equivarianceResult] }

def subsystemWaveRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .subsystemWave,
    kind := .effectiveAndConditionalSubsystemWave,
    dependsOn := [],
    steps := [.stateSubsystemSetup, .supplySubsystemCalculation,
      .deriveSubsystemResult],
    outputs := [.subsystemResult] }

def conditionalProbabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conditionalProbability,
    kind := .universalToSubsystemConditionalProbability,
    dependsOn := [.densityEquivariance, .subsystemWave],
    steps := [.stateUniversalMeasure, .supplyConditionalCalculation,
      .deriveConditionalResult],
    outputs := [.conditionalResult] }

def equalTimeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equalTimeStatistics,
    kind := .singleWorldEmpiricalFrequency,
    dependsOn := [.conditionalProbability],
    steps := [.stateProductWave, .stateEmpiricalTests, .deriveEqualTimeSetup,
      .supplyIndependenceCalculation, .supplyWeakLaw,
      .supplyFrequencyCalculation, .deriveEqualTimeResult],
    outputs := [.equalTimeResult] }

def typicalityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .typicalSingleWorldStatistics,
    kind := .quantumEquilibriumTypicality,
    dependsOn := [.equalTimeStatistics],
    steps := [.stateTypicalitySetup,
      .supplyTypicalityCalculation, .stateTypicalityBridge,
      .deriveTypicalityResult],
    outputs := [.typicalityResult] }

def timeCollectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .commonMeasureTimeCollection,
    kind := .commonInitialMeasureTimeTypicality,
    dependsOn := [],
    steps := [.stateTimeCollectionSetup, .supplyPerTimeInputs,
      .deriveTimeCollectionResult],
    outputs := [.timeCollectionResult] }

def randomSystemRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .randomSystemMultitime,
    kind := .environmentSelectedMultitimeExperiment,
    dependsOn := [.conditionalProbability],
    steps := [.stateRandomSelection, .deriveRandomSetup,
      .supplyRandomCalculation,
      .stateSelectedWave, .statePriorRecords,
      .supplyMultitimeCalculation, .deriveMultitimeResult],
    outputs := [.multitimeResult] }

def absoluteUncertaintyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .absoluteUncertainty,
    kind := .environmentGroundedKnowledgeLimitation,
    dependsOn := [.conditionalProbability],
    steps := [.stateInformationGrounding, .stateUncertaintyBridge,
      .stateActualConfiguration, .deriveUncertaintyResult],
    outputs := [.uncertaintyResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .paperScope,
    kind := .typicalityAndNonrelativisticScope,
    dependsOn := [.guidedDynamics, .densityEquivariance,
      .conditionalProbability, .equalTimeStatistics,
      .typicalSingleWorldStatistics, .randomSystemMultitime,
      .absoluteUncertainty],
    steps := [.stateScope, .assembleQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [guidedDynamicsRoute, equivarianceRoute, subsystemWaveRoute,
    conditionalProbabilityRoute, equalTimeRoute, typicalityRoute,
    timeCollectionRoute, randomSystemRoute, absoluteUncertaintyRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Dürr-Goldstein-Zanghì quantum equilibrium and absolute uncertainty",
    sources :=
      [originalPaper 1
        "complete author-deposited version of the June 1992 journal paper"],
    claims := claims,
    steps := steps,
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    guidedDynamicsRoute.dependsOn = [] ∧
      equivarianceRoute.dependsOn = [.guidedDynamics] ∧
      subsystemWaveRoute.dependsOn = [] ∧
      conditionalProbabilityRoute.dependsOn =
        [.densityEquivariance, .subsystemWave] ∧
      equalTimeRoute.dependsOn = [.conditionalProbability] ∧
      typicalityRoute.dependsOn = [.equalTimeStatistics] ∧
      timeCollectionRoute.dependsOn = [] ∧
      randomSystemRoute.dependsOn = [.conditionalProbability] ∧
      absoluteUncertaintyRoute.dependsOn = [.conditionalProbability] ∧
      scopeRoute.dependsOn =
        [.guidedDynamics, .densityEquivariance,
          .conditionalProbability, .equalTimeStatistics,
          .typicalSingleWorldStatistics, .randomSystemMultitime,
          .absoluteUncertainty] := by
  native_decide

theorem guided_and_equivariance_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateGuidedSetup =
        some ([], .guidedSetup) ∧
      argument.stepRule? .supplyGuidanceCalculation =
        some ([], .guidanceCalculation) ∧
      argument.stepRule? .stateInitialDensityAgreement =
        some ([], .initialDensityAgreement) ∧
      argument.stepRule? .supplyEnsembleContinuityCalculation =
        some ([], .ensembleContinuityCalculation) ∧
      argument.stepRule? .supplyWaveCurrentContinuityCalculation =
        some ([], .waveCurrentCalculation) ∧
      argument.stepRule? .supplyCurrentVelocitySubstitutionCalculation =
        some ([], .currentVelocitySubstitution) ∧
      argument.stepRule? .supplyCommonContinuityCalculation =
        some ([], .commonContinuityCalculation) ∧
      argument.stepRule? .supplyEquivarianceCalculation =
        some ([], .equivarianceCalculation) := by
  native_decide

theorem subsystem_conditional_and_equal_time_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateSubsystemSetup =
        some ([], .subsystemSetup) ∧
      argument.stepRule? .supplySubsystemCalculation =
        some ([], .subsystemCalculation) ∧
      argument.stepRule? .stateUniversalMeasure =
        some ([], .universalMeasure) ∧
      argument.stepRule? .supplyConditionalCalculation =
        some ([], .conditionalCalculation) ∧
      argument.stepRule? .stateProductWave =
        some ([], .productWave) ∧
      argument.stepRule? .stateEmpiricalTests =
        some ([], .empiricalTests) ∧
      argument.stepRule? .supplyIndependenceCalculation =
        some ([], .independenceCalculation) ∧
      argument.stepRule? .supplyWeakLaw =
        some ([], .weakLaw) ∧
      argument.stepRule? .supplyFrequencyCalculation =
        some ([], .frequencyCalculation) := by
  native_decide

theorem typicality_random_uncertainty_and_scope_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateTypicalitySetup =
        some ([], .typicalitySetup) ∧
      argument.stepRule? .supplyTypicalityCalculation =
        some ([], .typicalityCalculation) ∧
      argument.stepRule? .stateTypicalityBridge =
        some ([], .typicalityBridge) ∧
      argument.stepRule? .stateRandomSelection =
        some ([], .randomSelection) ∧
      argument.stepRule? .supplyRandomCalculation =
        some ([], .randomCalculation) ∧
      argument.stepRule? .stateSelectedWave =
        some ([], .selectedWave) ∧
      argument.stepRule? .statePriorRecords =
        some ([], .priorRecords) ∧
      argument.stepRule? .supplyMultitimeCalculation =
        some ([], .multitimeCalculation) ∧
      argument.stepRule? .stateInformationGrounding =
        some ([], .informationGrounding) ∧
      argument.stepRule? .stateUncertaintyBridge =
        some ([], .uncertaintyBridge) ∧
      argument.stepRule? .stateActualConfiguration =
        some ([], .actualConfiguration) ∧
      argument.stepRule? .stateScope =
        some ([], .scope) := by
  native_decide

theorem guided_and_equivariance_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveGuidedResult =
        some ([.guidedSetup, .guidanceCalculation], .guidedResult) ∧
      argument.stepRule? .deriveEquivarianceSetup =
        some ([.guidedResult, .initialDensityAgreement,
          .ensembleContinuityCalculation, .waveCurrentCalculation,
          .currentVelocitySubstitution, .commonContinuityCalculation],
          .equivarianceSetup) ∧
      argument.stepRule? .deriveEquivarianceResult =
        some ([.equivarianceSetup, .equivarianceCalculation],
          .equivarianceResult) := by
  native_decide

theorem subsystem_conditional_and_equal_time_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveSubsystemResult =
        some ([.subsystemSetup, .subsystemCalculation],
          .subsystemResult) ∧
      argument.stepRule? .deriveConditionalResult =
        some ([.equivarianceResult, .subsystemResult,
          .universalMeasure, .conditionalCalculation],
          .conditionalResult) ∧
      argument.stepRule? .deriveEqualTimeSetup =
        some ([.conditionalResult, .productWave, .empiricalTests],
          .equalTimeSetup) ∧
      argument.stepRule? .deriveEqualTimeResult =
        some ([.equalTimeSetup, .independenceCalculation,
          .weakLaw, .frequencyCalculation], .equalTimeResult) := by
  native_decide

theorem typicality_random_uncertainty_and_scope_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveTypicalityResult =
        some ([.equalTimeResult, .typicalitySetup,
          .typicalityCalculation, .typicalityBridge],
          .typicalityResult) ∧
      argument.stepRule? .deriveRandomSetup =
        some ([.conditionalResult, .randomSelection], .randomSetup) ∧
      argument.stepRule? .deriveMultitimeResult =
        some ([.randomSetup, .randomCalculation, .selectedWave,
          .priorRecords, .multitimeCalculation], .multitimeResult) ∧
      argument.stepRule? .deriveUncertaintyResult =
        some ([.conditionalResult, .informationGrounding,
          .uncertaintyBridge, .actualConfiguration],
          .uncertaintyResult) ∧
      argument.stepRule? .assembleQualifiedConclusion =
        some ([.guidedResult, .equivarianceResult,
          .conditionalResult, .equalTimeResult, .typicalityResult,
          .multitimeResult, .uncertaintyResult, .scope],
          .qualifiedConclusion) := by
  native_decide

theorem equivariance_retains_imported_mathematics :
    argument.ClaimReliesOnJustification
      .equivarianceResult .importedResult := by
  decide

theorem empirical_statistics_retain_weak_law_dependency :
    argument.ClaimReliesOnJustification
      .equalTimeResult .importedResult := by
  decide

theorem absolute_uncertainty_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .uncertaintyResult .interpretiveInference := by
  decide

theorem final_conclusion_retains_nonrelativistic_scope :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.DurrGoldsteinZanghi1992
