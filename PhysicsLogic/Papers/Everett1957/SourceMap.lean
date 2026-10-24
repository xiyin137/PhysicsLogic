import PhysicsLogic.Logic.Route

/-!
# Everett 1957 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status for the proposition-valued formalization in
`PhysicsLogic.Papers.Everett1957`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Everett1957

open PhysicsLogic.Logic

inductive Atom where
  | closedObserverSystemSetup
  | externalObservationLimitation
  | externalFormulationInsufficient
  | pureWaveTheorySetup
  | universalCompletionCalculation
  | pureProcessTwoTheory
  | relativeStateSetup
  | relativeStateCalculation
  | relativeSubsystemStates
  | goodMeasurementSetup
  | linearMeasurementCalculation
  | relativeRecordInterpretation
  | relativeRecordsWithoutSelection
  | repeatedObservationSetup
  | repeatedObservationCalculation
  | branchingRepeatability
  | measureAxioms
  | measureUniquenessCalculation
  | squareAmplitudeMeasure
  | memorySequenceProductMeasures
  | statisticalTypicalitySetup
  | statisticalLimitCalculation
  | memorySequenceTypicalityBridge
  | processOneStatisticsAlmostEverywhere
  | typicalMemorySequenceProcessOneAverages
  | multipleObserverSetup
  | multipleObserverCalculation
  | observerConsistency
  | qualifiedUniversalRealizationBridge
  | qualifiedConclusionSetup
  | qualifiedConclusionCalculation
  | qualifiedRelativeStateConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | externalSetup
  | externalCalculation
  | externalResult
  | pureSetup
  | pureCalculation
  | pureResult
  | relativeSetup
  | relativeCalculation
  | relativeResult
  | measurementSetup
  | measurementCalculation
  | measurementInterpretation
  | measurementResult
  | repeatSetup
  | repeatCalculation
  | repeatResult
  | measureSetup
  | measureCalculation
  | measureResult
  | typicalityProducts
  | typicalitySetup
  | typicalityCalculation
  | typicalityBridge
  | typicalityResult
  | typicalSequenceResult
  | observersSetup
  | observersCalculation
  | observersResult
  | conclusionBridge
  | conclusionSetup
  | conclusionCalculation
  | conclusionResult
deriving DecidableEq, Repr

inductive StepId where
  | stateExternalSetup
  | supplyExternalCalculation
  | deriveExternalResult
  | statePureSetup
  | supplyPureCalculation
  | derivePureResult
  | stateRelativeSetup
  | supplyRelativeCalculation
  | deriveRelativeResult
  | stateMeasurementSetup
  | supplyMeasurementCalculation
  | supplyMeasurementInterpretation
  | deriveMeasurementResult
  | stateRepeatSetup
  | supplyRepeatCalculation
  | deriveRepeatResult
  | stateMeasureSetup
  | supplyMeasureCalculation
  | deriveMeasureResult
  | supplyTypicalityProducts
  | deriveTypicalitySetup
  | supplyTypicalityCalculation
  | stateTypicalityBridge
  | deriveTypicalityResult
  | deriveTypicalSequenceResult
  | stateObserversSetup
  | supplyObserversCalculation
  | deriveObserversResult
  | supplyConclusionBridge
  | deriveConclusionSetup
  | supplyConclusionCalculation
  | deriveConclusionResult
deriving DecidableEq, Repr

inductive RouteId where
  | externalObservationLimit
  | pureWaveTheory
  | relativeState
  | linearMeasurement
  | repeatedBranching
  | measureUniqueness
  | statisticalTypicality
  | multipleObservers
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | closedSystemApplicability
  | internalProcessTwoCompletion
  | compositeSubsystemRelativity
  | calibratedLinearObservation
  | branchRelativeRepeatability
  | branchMeasureDerivation
  | asymptoticStatisticalRecovery
  | observerCommunicationConsistency
  | interpretiveScope
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Everett III, \"Relative State\" Formulation of Quantum Mechanics, Reviews of Modern Physics 29, 454-462 (1957)"
    locator :=
      "Reviews of Modern Physics p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .externalSetup .closedObserverSystemSetup .setupPremise
      [originalPaper 454
        "an isolated system may contain an observer or measuring apparatus",
       originalPaper 455
        "a closed universe has no external place from which to observe",
       originalPaper 455
        "observers are modeled within wave mechanics as physical systems"],
    paperClaim .externalCalculation .externalObservationLimitation
      .intermediate
      [originalPaper 454
        "Process 1 conflicts with treating the total observer-object system by Process 2"
        .reconstructedStep,
       originalPaper 455
        "approximate measurements and closed systems are not generally covered by the projection scheme"],
    paperClaim .externalResult .externalFormulationInsufficient
      .mainConclusion
      [originalPaper 455
        "the external-observation formulation has no evident application to a system not subject to external observation"],

    paperClaim .pureSetup .pureWaveTheorySetup .setupPremise
      [originalPaper 455
        "pure wave mechanics, Process 2 only, is proposed as the internal theory"],
    paperClaim .pureCalculation .universalCompletionCalculation
      .intermediate
      [originalPaper 455
        "the linear wave function is postulated to model every isolated physical system without exception"
        .normalizedStatement],
    paperClaim .pureResult .pureProcessTwoTheory .mainConclusion
      [originalPaper 455
        "every externally observed system is treated as part of a larger isolated system and observation postulates are omitted"],

    paperClaim .relativeSetup .relativeStateSetup .setupPremise
      [originalPaper 456
        "a composite Hilbert-space state is decomposed into subsystem states"],
    paperClaim .relativeCalculation .relativeStateCalculation .intermediate
      [originalPaper 456
        "expand Psi=sum_ij a_ij xi_i eta_j and normalize psi_rel(i)=N_i sum_j a_ij eta_j; distinct conditioned vectors need not define an absolute subsystem state"
        .reconstructedStep],
    paperClaim .relativeResult .relativeSubsystemStates .mainConclusion
      [originalPaper 456
        "subsystems generally lack independent absolute states and instead have correlated relative states"],

    paperClaim .measurementSetup .goodMeasurementSetup .setupPremise
      [originalPaper 457
        "equations (10)-(11), a good observation leaves each eigenstate unchanged and records a distinct memory symbol"],
    paperClaim .measurementCalculation .linearMeasurementCalculation
      .intermediate
      [originalPaper 457
        "equation (12), a_1|1>|O_1>+a_2|2>|O_2> preserves unequal input amplitudes in two distinct correlated observer-memory records"
        .reconstructedStep],
    paperClaim .measurementInterpretation .relativeRecordInterpretation
      .intermediate
      [originalPaper 458
        "read each correlated component as a definite relative record without selecting one independent global outcome"
        .normalizedStatement],
    paperClaim .measurementResult .relativeRecordsWithoutSelection
      .mainConclusion
      [originalPaper 458
        "each component contains a definite observer perception correlated with an eigenstate, while no independent global outcome is selected"],

    paperClaim .repeatSetup .repeatedObservationSetup .setupPremise
      [originalPaper 458
        "the observer interacts with the same object system a second time"],
    paperClaim .repeatCalculation .repeatedObservationCalculation
      .intermediate
      [originalPaper 458
        "equations (19)-(23), Rule 2 is applied successively to each branch"
        .reconstructedStep],
    paperClaim .repeatResult .branchingRepeatability .mainConclusion
      [originalPaper 458
        "every observer branch records a repeatable result",
       originalPaper 459
        "memory histories form a branching tree and all branches remain actual without a possible-to-actual transition"],

    paperClaim .measureSetup .measureAxioms .setupPremise
      [originalPaper 460
        "the branch weighting is positive, phase independent, additive on orthogonal components, and conserved under later branching"
        .normalizedStatement],
    paperClaim .measureCalculation .measureUniquenessCalculation
      .intermediate
      [originalPaper 460
        "equations (26)-(31) derive the allowed weighting function from orthogonal additivity, phase freedom, and the value-level m(a) = c |a|^2 formula"
        .reconstructedStep],
    paperClaim .measureResult .squareAmplitudeMeasure .mainConclusion
      [originalPaper 460
        "square amplitude is the unique measure up to normalization while retaining the equations (27)-(31) additivity and m(a) = c |a|^2 chain"],

    paperClaim .typicalityProducts .memorySequenceProductMeasures
      .setupPremise
      [originalPaper 461
        "equations (33)-(34), M_ij=M_i M_j=|a_i|^2 |a_j|^2; unequal square-amplitude product measure differs from counting memory branches, and the selected history weight (9/25)^(n+2) does not replace the full exceptional-set limit"
        .reconstructedStep],
    paperClaim .typicalitySetup .statisticalTypicalitySetup .intermediate
      [originalPaper 461
        "combine the square-amplitude result with the product-memory-sequence assignments"
        .reconstructedStep],
    paperClaim .typicalityCalculation .statisticalLimitCalculation
      .intermediate
      [originalPaper 461
        "probability theory supplies the limiting statement that exceptional memory sequences have measure tending to zero"
        .normalizedStatement],
    paperClaim .typicalityBridge .memorySequenceTypicalityBridge
      .termDefinition
      [originalPaper 461
        "the exceptional set is the set of memory sequences that fail the random-sequence criterion; each sequence outside it satisfies that criterion"
        .normalizedStatement],
    paperClaim .typicalityResult .processOneStatisticsAlmostEverywhere
      .mainConclusion
      [originalPaper 461
        "Process-1 averages and frequencies hold for almost all memory sequences only in the infinite-observation limit; finite exceptional histories retain positive measure"],
    paperClaim .typicalSequenceResult
      .typicalMemorySequenceProcessOneAverages .mainConclusion
      [originalPaper 461
        "outside the nearly-zero exceptional set, averages of functions over a memory sequence are calculated from the independent Process-1 probabilities"],

    paperClaim .observersSetup .multipleObserverSetup .setupPremise
      [originalPaper 461
        "several observers may observe the same system, communicate, or insert a noncommuting observation",
       originalPaper 462
        "correlated but noninteracting object systems are also considered"],
    paperClaim .observersCalculation .multipleObserverCalculation
      .intermediate
      [originalPaper 458
        "equations (10)-(12) calibrate eigenstate recording and preserve the same coefficients under linear evolution"
        .normalizedStatement,
       originalPaper 461
        "supply calibrated communication and physical state-coordinate identifications; retain disturbance by a noncommuting local intervention and uninterrupted repetition separately"
        .reconstructedStep,
       originalPaper 462
        "retain the separate repeat-stability input for remote noninteracting systems"
        .reconstructedStep],
    paperClaim .observersResult .observerConsistency .mainConclusion
      [originalPaper 461
        "communicating observers agree; a noncommuting intervention breaks repeat correlation",
       originalPaper 462
        "a remote observation of a correlated noninteracting system leaves the first observer's repeated result unchanged"],

    paperClaim .conclusionBridge .qualifiedUniversalRealizationBridge
      .setupPremise
      [originalPaper 462
        "retain continuous composite-system evolution, retained relative branches, a physical observer, and an actual branch in the final assessment"
        .normalizedStatement],
    paperClaim .conclusionSetup .qualifiedConclusionSetup .intermediate
      [originalPaper 462
        "assemble pure dynamics, statistical recovery, observer agreement, and the remaining universal-realization bridge for the final assessment"
        .reconstructedStep],
    paperClaim .conclusionCalculation .qualifiedConclusionCalculation
      .intermediate
      [originalPaper 462
        "the relative-state formulation is compared with the domain and predictions of the external-observer formulation"
        .normalizedStatement],
    paperClaim .conclusionResult .qualifiedRelativeStateConclusion
      .mainConclusion
      [originalPaper 462
        "pure Process-2 mechanics is claimed to retain standard predictions while covering closed systems, imperfect measurements, and observer interactions"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExternalSetup, premises := [],
      conclusion := .externalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyExternalCalculation, premises := [],
      conclusion := .externalCalculation, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveExternalResult,
      premises := [.externalSetup, .externalCalculation],
      conclusion := .externalResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .statePureSetup, premises := [],
      conclusion := .pureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPureCalculation, premises := [],
      conclusion := .pureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePureResult,
      premises := [.pureSetup, .pureCalculation],
      conclusion := .pureResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateRelativeSetup, premises := [],
      conclusion := .relativeSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyRelativeCalculation, premises := [],
      conclusion := .relativeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRelativeResult,
      premises := [.relativeSetup, .relativeCalculation],
      conclusion := .relativeResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateMeasurementSetup, premises := [],
      conclusion := .measurementSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMeasurementCalculation, premises := [],
      conclusion := .measurementCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyMeasurementInterpretation, premises := [],
      conclusion := .measurementInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveMeasurementResult,
      premises :=
        [.measurementSetup, .measurementCalculation,
          .measurementInterpretation],
      conclusion := .measurementResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateRepeatSetup, premises := [],
      conclusion := .repeatSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRepeatCalculation, premises := [],
      conclusion := .repeatCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRepeatResult,
      premises := [.repeatSetup, .repeatCalculation],
      conclusion := .repeatResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateMeasureSetup, premises := [],
      conclusion := .measureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMeasureCalculation, premises := [],
      conclusion := .measureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMeasureResult,
      premises := [.measureSetup, .measureCalculation],
      conclusion := .measureResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyTypicalityProducts, premises := [],
      conclusion := .typicalityProducts, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveTypicalitySetup,
      premises := [.measureResult, .typicalityProducts],
      conclusion := .typicalitySetup, inference := .introduce,
      justification := .logicalRule },
    { id := .supplyTypicalityCalculation, premises := [],
      conclusion := .typicalityCalculation, inference := .computation,
      justification := .importedResult },
    { id := .stateTypicalityBridge, premises := [],
      conclusion := .typicalityBridge, inference := .introduce,
      justification := .definition },
    { id := .deriveTypicalityResult,
      premises := [.typicalitySetup, .typicalityCalculation],
      conclusion := .typicalityResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveTypicalSequenceResult,
      premises :=
        [.typicalitySetup, .typicalityCalculation, .typicalityBridge],
      conclusion := .typicalSequenceResult,
      inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateObserversSetup, premises := [],
      conclusion := .observersSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyObserversCalculation, premises := [],
      conclusion := .observersCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveObserversResult,
      premises := [.observersSetup, .observersCalculation],
      conclusion := .observersResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyConclusionBridge, premises := [],
      conclusion := .conclusionBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveConclusionSetup,
      premises :=
        [.pureResult, .typicalityResult, .observersResult,
          .conclusionBridge],
      conclusion := .conclusionSetup, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyConclusionCalculation, premises := [],
      conclusion := .conclusionCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveConclusionResult,
      premises := [.conclusionSetup, .conclusionCalculation],
      conclusion := .conclusionResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateExternalSetup =>
      [originalPaper 454
        "place observer and apparatus inside the isolated system",
       originalPaper 455
        "apply the closed-universe limitation on external observation"]
  | .supplyExternalCalculation =>
      [originalPaper 454
        "compare projection with unitary treatment of the total observer-object system"
        .reconstructedStep]
  | .deriveExternalResult =>
      [originalPaper 455
        "conclude that the external-observation formulation does not cover a closed system"
        .reconstructedStep]
  | .statePureSetup =>
      [originalPaper 455
        "postulate pure wave mechanics with Process 2 only"]
  | .supplyPureCalculation =>
      [originalPaper 455
        "apply the universal linear-wave postulate to every isolated system"
        .normalizedStatement]
  | .derivePureResult =>
      [originalPaper 455
        "embed every observed system in a larger isolated system and omit the observation postulates"
        .reconstructedStep]
  | .stateRelativeSetup =>
      [originalPaper 456
        "decompose a composite state into subsystem states"]
  | .supplyRelativeCalculation =>
      [originalPaper 456
        "construct the unique state of one subsystem relative to a selected state of the other"
        .reconstructedStep]
  | .deriveRelativeResult =>
      [originalPaper 456
        "infer correlated relative rather than independent absolute subsystem states"
        .reconstructedStep]
  | .stateMeasurementSetup =>
      [originalPaper 457
        "state the calibrated good-observation map in equations (10)-(11)"]
  | .supplyMeasurementCalculation =>
      [originalPaper 457
        "use linearity in equation (12) to obtain the correlated record superposition"
        .reconstructedStep]
  | .supplyMeasurementInterpretation =>
      [originalPaper 458
        "interpret each correlated component as a definite relative record without selecting one global outcome"
        .normalizedStatement]
  | .deriveMeasurementResult =>
      [originalPaper 458
        "read definite relative records in each component without a globally selected outcome"
        .normalizedStatement]
  | .stateRepeatSetup =>
      [originalPaper 458
        "let the observer interact with the same object a second time"]
  | .supplyRepeatCalculation =>
      [originalPaper 458
        "apply Rule 2 successively in equations (19)-(23)"
        .reconstructedStep]
  | .deriveRepeatResult =>
      [originalPaper 458
        "derive repeatable records on every observer branch",
       originalPaper 459
        "organize the retained records as a branching memory tree"]
  | .stateMeasureSetup =>
      [originalPaper 460
        "state positivity, phase independence, additivity, and branching conservation of the measure"]
  | .supplyMeasureCalculation =>
      [originalPaper 460
        "derive the allowed weighting function and retain the value-level equations (27)-(31) additivity and m(a) = c |a|^2 chain"
        .reconstructedStep]
  | .deriveMeasureResult =>
      [originalPaper 460
        "deduce uniqueness of square-amplitude measure up to normalization while retaining equations (27)-(31)"
        .reconstructedStep]
  | .supplyTypicalityProducts =>
      [originalPaper 461
        "assign product square-amplitude measure to a memory sequence in equations (33)-(34)"]
  | .deriveTypicalitySetup =>
      [originalPaper 461
        "combine the square-amplitude measure with the product-memory-sequence assignments"
        .reconstructedStep]
  | .supplyTypicalityCalculation =>
      [originalPaper 461
        "import the limiting probability result for exceptional sequences"
        .normalizedStatement]
  | .stateTypicalityBridge =>
      [originalPaper 461
        "identify the exceptional set by failure of the random-sequence criterion and its complement by satisfaction of that criterion"
        .normalizedStatement]
  | .deriveTypicalityResult =>
      [originalPaper 461
        "deduce Process-1 averages and frequencies for almost all infinite memory sequences"
        .reconstructedStep]
  | .deriveTypicalSequenceResult =>
      [originalPaper 461
        "apply the limiting result and exceptional-set criterion to any memory sequence outside that set"
        .reconstructedStep]
  | .stateObserversSetup =>
      [originalPaper 461
        "introduce multiple observations, communication, and a noncommuting intervention",
       originalPaper 462
        "include correlated noninteracting object systems"]
  | .supplyObserversCalculation =>
      [originalPaper 458
        "supply basis calibration for the selected linear measurement map from equations (10)-(12)"
        .normalizedStatement,
       originalPaper 461
        "calibrate the communication map and attach its coefficients to the selected physical states; agreement is derived, not a supplied endpoint"
        .reconstructedStep,
       originalPaper 462
        "keep remote noninteraction separate from communicating record agreement"
        .reconstructedStep]
  | .deriveObserversResult =>
      [originalPaper 461
        "derive agreement after communication and loss of repeat correlation after a noncommuting intervention",
       originalPaper 462
        "derive stability of the first observer's record under remote observation"]
  | .supplyConclusionBridge =>
      [originalPaper 462
        "retain continuous composite-system evolution, retained relative branches, a physical observer, and an actual branch in the final assessment"
        .normalizedStatement]
  | .deriveConclusionSetup =>
      [originalPaper 462
        "assemble continuous composite-system state-function evolution, universal dynamics, relative records, and statistical measure for the final assessment"]
  | .supplyConclusionCalculation =>
      [originalPaper 462
        "compare the relative-state formulation with the domain and predictions of the external formulation"
        .normalizedStatement]
  | .deriveConclusionResult =>
      [originalPaper 462
        "conclude that pure Process-2 mechanics retains the standard predictions within the paper's stated scope"
        .normalizedStatement]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Everett relative-state formulation (1957)"
    sources :=
      [originalPaper 454 "original article introduction and scope"]
    claims := claims
    steps := steps
    mainConclusion := .conclusionResult }

def externalObservationLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .externalObservationLimit
    kind := .closedSystemApplicability
    dependsOn := []
    steps :=
      [.stateExternalSetup, .supplyExternalCalculation,
        .deriveExternalResult]
    outputs := [.externalResult] }

def pureWaveTheoryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pureWaveTheory
    kind := .internalProcessTwoCompletion
    dependsOn := []
    steps :=
      [.statePureSetup, .supplyPureCalculation, .derivePureResult]
    outputs := [.pureResult] }

def relativeStateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeState
    kind := .compositeSubsystemRelativity
    dependsOn := []
    steps :=
      [.stateRelativeSetup, .supplyRelativeCalculation,
        .deriveRelativeResult]
    outputs := [.relativeResult] }

def linearMeasurementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearMeasurement
    kind := .calibratedLinearObservation
    dependsOn := []
    steps :=
      [.stateMeasurementSetup, .supplyMeasurementCalculation,
        .supplyMeasurementInterpretation, .deriveMeasurementResult]
    outputs := [.measurementResult] }

def repeatedBranchingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .repeatedBranching
    kind := .branchRelativeRepeatability
    dependsOn := []
    steps :=
      [.stateRepeatSetup, .supplyRepeatCalculation, .deriveRepeatResult]
    outputs := [.repeatResult] }

def measureUniquenessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .measureUniqueness
    kind := .branchMeasureDerivation
    dependsOn := []
    steps :=
      [.stateMeasureSetup, .supplyMeasureCalculation,
        .deriveMeasureResult]
    outputs := [.measureResult] }

def statisticalTypicalityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .statisticalTypicality
    kind := .asymptoticStatisticalRecovery
    dependsOn := [.measureUniqueness]
    steps :=
      [.supplyTypicalityProducts, .deriveTypicalitySetup,
        .supplyTypicalityCalculation,
        .stateTypicalityBridge, .deriveTypicalityResult,
        .deriveTypicalSequenceResult]
    outputs := [.typicalityResult, .typicalSequenceResult] }

def multipleObserversRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .multipleObservers
    kind := .observerCommunicationConsistency
    dependsOn := []
    steps :=
      [.stateObserversSetup, .supplyObserversCalculation,
        .deriveObserversResult]
    outputs := [.observersResult] }

def qualifiedConclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedConclusion
    kind := .interpretiveScope
    dependsOn := [.pureWaveTheory, .statisticalTypicality, .multipleObservers]
    steps :=
      [.supplyConclusionBridge, .deriveConclusionSetup,
        .supplyConclusionCalculation,
        .deriveConclusionResult]
    outputs := [.conclusionResult] }

def routes :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [externalObservationLimitRoute, pureWaveTheoryRoute, relativeStateRoute,
    linearMeasurementRoute, repeatedBranchingRoute, measureUniquenessRoute,
    statisticalTypicalityRoute, multipleObserversRoute,
    qualifiedConclusionRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem route_order_is_valid :
    routedArgument.routeOrderValid = true := by native_decide

theorem route_outputs_are_produced :
    routedArgument.routeOutputsProduced = true := by native_decide

theorem reductio_scopes_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by native_decide

theorem route_outputs_discharge_temporary_assumptions :
    routedArgument.routeOutputsDischargeTemporaryAssumptions = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    externalObservationLimitRoute.dependsOn = [] ∧
      pureWaveTheoryRoute.dependsOn = [] ∧
      relativeStateRoute.dependsOn = [] ∧
      linearMeasurementRoute.dependsOn = [] ∧
      repeatedBranchingRoute.dependsOn = [] ∧
      measureUniquenessRoute.dependsOn = [] ∧
      statisticalTypicalityRoute.dependsOn = [.measureUniqueness] ∧
      multipleObserversRoute.dependsOn = [] ∧
      qualifiedConclusionRoute.dependsOn =
        [.pureWaveTheory, .statisticalTypicality, .multipleObservers] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateExternalSetup =
        some ([], .externalSetup) ∧
      argument.stepRule? .supplyExternalCalculation =
        some ([], .externalCalculation) ∧
      argument.stepRule? .statePureSetup =
        some ([], .pureSetup) ∧
      argument.stepRule? .supplyPureCalculation =
        some ([], .pureCalculation) ∧
      argument.stepRule? .stateRelativeSetup =
        some ([], .relativeSetup) ∧
      argument.stepRule? .supplyRelativeCalculation =
        some ([], .relativeCalculation) ∧
      argument.stepRule? .stateMeasurementSetup =
        some ([], .measurementSetup) ∧
      argument.stepRule? .supplyMeasurementCalculation =
        some ([], .measurementCalculation) ∧
      argument.stepRule? .supplyMeasurementInterpretation =
        some ([], .measurementInterpretation) ∧
      argument.stepRule? .stateRepeatSetup =
        some ([], .repeatSetup) ∧
      argument.stepRule? .supplyRepeatCalculation =
        some ([], .repeatCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMeasureSetup =
        some ([], .measureSetup) ∧
      argument.stepRule? .supplyMeasureCalculation =
        some ([], .measureCalculation) ∧
      argument.stepRule? .supplyTypicalityProducts =
        some ([], .typicalityProducts) ∧
      argument.stepRule? .supplyTypicalityCalculation =
        some ([], .typicalityCalculation) ∧
      argument.stepRule? .stateTypicalityBridge =
        some ([], .typicalityBridge) ∧
      argument.stepRule? .stateObserversSetup =
        some ([], .observersSetup) ∧
      argument.stepRule? .supplyObserversCalculation =
        some ([], .observersCalculation) ∧
      argument.stepRule? .supplyConclusionBridge =
        some ([], .conclusionBridge) ∧
      argument.stepRule? .supplyConclusionCalculation =
        some ([], .conclusionCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveExternalResult =
        some ([.externalSetup, .externalCalculation], .externalResult) ∧
      argument.stepRule? .derivePureResult =
        some ([.pureSetup, .pureCalculation], .pureResult) ∧
      argument.stepRule? .deriveRelativeResult =
        some ([.relativeSetup, .relativeCalculation], .relativeResult) ∧
      argument.stepRule? .deriveMeasurementResult =
        some ([.measurementSetup, .measurementCalculation,
          .measurementInterpretation], .measurementResult) ∧
      argument.stepRule? .deriveRepeatResult =
        some ([.repeatSetup, .repeatCalculation], .repeatResult) ∧
      argument.stepRule? .deriveMeasureResult =
        some ([.measureSetup, .measureCalculation], .measureResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveTypicalityResult =
        some ([.typicalitySetup, .typicalityCalculation],
          .typicalityResult) ∧
      argument.stepRule? .deriveTypicalSequenceResult =
        some ([.typicalitySetup, .typicalityCalculation,
          .typicalityBridge], .typicalSequenceResult) ∧
      argument.stepRule? .deriveObserversResult =
        some ([.observersSetup, .observersCalculation], .observersResult) ∧
      argument.stepRule? .deriveConclusionResult =
        some ([.conclusionSetup, .conclusionCalculation],
          .conclusionResult) := by
  native_decide

theorem cross_route_joins_apply_exact_semantic_inputs :
    argument.stepRule? .deriveTypicalitySetup =
        some ([.measureResult, .typicalityProducts],
          .typicalitySetup) ∧
      argument.stepRule? .deriveConclusionSetup =
        some ([.pureResult, .typicalityResult, .observersResult,
          .conclusionBridge], .conclusionSetup) := by
  native_decide

theorem typicality_retains_imported_limit_status :
    argument.claimDependsOnJustification
      .typicalityResult .importedResult = true := by
  native_decide

theorem individual_sequence_result_retains_limit_and_bridge_status :
    argument.claimDependsOnJustification
        .typicalSequenceResult .importedResult = true ∧
      argument.claimDependsOnJustification
        .typicalSequenceResult .definition = true := by
  native_decide

theorem final_scope_retains_interpretive_status :
    argument.claimDependsOnJustification
      .conclusionResult .interpretiveInference = true := by
  native_decide

end PhysicsLogic.Papers.Everett1957
