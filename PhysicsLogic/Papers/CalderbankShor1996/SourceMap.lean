import PhysicsLogic.Logic.Route

/-!
# Calderbank-Shor 1996 Source Map

Auxiliary provenance, epistemic classification, and paper order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CalderbankShor1996

open PhysicsLogic.Logic

inductive Atom where
  | quantumCodeSetup
  | twoBasisCodeCalculation
  | establishedTwoBasisCodeStructure
  | declaredSupportedDecoherence
  | bitSyndromeCalculation
  | establishedBitRecovery
  | phaseSyndromeCalculation
  | establishedTwoBasisCorrection
  | arbitraryDecoherenceCalculation
  | establishedExactRecovery
  | weaklySelfDualExistenceCalculation
  | asymptoticBinaryEntropyRateFormula
  | establishedAsymptoticExistence
  | independentChannelAssumption
  | singleQubitFidelityAssumption
  | memorylessChannelCalculation
  | establishedChannelFidelity
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | codeSetup
  | basisCalculation
  | basisResult
  | supportedDecoherence
  | bitCalculation
  | bitResult
  | phaseCalculation
  | phaseResult
  | arbitraryCalculation
  | exactResult
  | existenceCalculation
  | entropyRateFormula
  | existenceResult
  | independentChannel
  | singleFidelity
  | channelCalculation
  | channelResult
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateCodeSetup
  | calculateTwoBasisStructure
  | deriveTwoBasisStructure
  | stateSupportedDecoherence
  | calculateBitSyndrome
  | deriveBitRecovery
  | calculatePhaseSyndrome
  | deriveTwoBasisCorrection
  | calculateArbitraryDecoherence
  | deriveExactRecovery
  | calculateWeaklySelfDualExistence
  | retainAsymptoticEntropyRateFormula
  | deriveAsymptoticExistence
  | stateIndependentChannel
  | stateSingleQubitFidelity
  | calculateMemorylessChannel
  | deriveChannelFidelity
  | retainQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | codeConstruction
  | bitRecovery
  | phaseRecovery
  | exactSupportedRecovery
  | asymptoticExistence
  | memorylessChannelFidelity
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | nestedClassicalCodeConstruction
  | computationalBasisSyndromeRecovery
  | conjugateBasisSyndromeRecovery
  | arbitrarySupportedDecoherenceRecovery
  | nonconstructiveWeaklySelfDualExistence
  | independentChannelFidelity
  | unresolvedCapacityAndNoisyRecoveryScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. R. Calderbank and P. W. Shor, Good Quantum Error-Correcting Codes Exist, Phys. Rev. A 54 (1996) 1098-1105, arXiv:quant-ph/9512032v2"
    locator := locator ++ ": " ++ description
    relation := relation }

def arxivPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("arXiv PDF pp. " ++ pages) description relation

def texSection
    (sectionName description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX, " ++ sectionName) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .codeSetup .quantumCodeSetup .setupPremise
      [texSection "Definitions and Quantum Codes"
        "define a quantum code as a unitary encoding into a code subspace and construct it from nested binary linear codes C2 contained in C1"],
    paperClaim .basisCalculation .twoBasisCodeCalculation .intermediate
      [texSection "Quantum Codes, eqs. (2)-(8)"
        "calculate orthogonal codewords in the computational basis and the dual-code expansion in the rotated basis"],
    paperClaim .basisResult .establishedTwoBasisCodeStructure .mainConclusion
      [arxivPages "7-9"
        "establish the two complementary classical-code representations used for bit and phase correction"
        .reconstructedStep],

    paperClaim .supportedDecoherence .declaredSupportedDecoherence
      .setupPremise
      [texSection "Definitions and Decoding Quantum Codes"
        "model arbitrary decoherence on at most t selected qubits by a unitary coupling to an environment, followed by tracing the environment"],
    paperClaim .bitCalculation .bitSyndromeCalculation .intermediate
      [texSection "Quantum Codes and Decoding Quantum Codes"
        "classically correct computational-basis bit errors, record the error in an ancilla, and measure the decoherence without observing the encoded state"],
    paperClaim .bitResult .establishedBitRecovery .mainConclusion
      [arxivPages "9-12"
        "establish nonrevealing recovery of the supported computational-basis error component"
        .reconstructedStep],

    paperClaim .phaseCalculation .phaseSyndromeCalculation .intermediate
      [texSection "Quantum Codes and Decoding Quantum Codes"
        "rewrite the corrected state in the conjugate codeword basis and identify the unique phase-error correction without spoiling the first stage"],
    paperClaim .phaseResult .establishedTwoBasisCorrection .mainConclusion
      [arxivPages "9-13"
        "establish successive bit and phase recovery for the declared support"
        .reconstructedStep],

    paperClaim .arbitraryCalculation .arbitraryDecoherenceCalculation
      .intermediate
      [texSection "Decoding Quantum Codes, Theorem 1"
        "retain the actual supported binary components, physical local isometries, normalized input, and inverse Fourier expansion; combine them with the preceding bit and phase correction equations to derive one residual ancilla-environment factor for every logical superposition"],
    paperClaim .exactResult .establishedExactRecovery .mainConclusion
      [arxivPages "10-13"
        "unitarily restore the arbitrary encoded state and correct t decohered qubits while factoring the encoded state from the residual systems"],

    paperClaim .existenceCalculation .weaklySelfDualExistenceCalculation
      .intermediate
      [texSection "Weakly Self-Dual Codes"
        "apply the uniform-incidence greedy counting argument to weakly self-dual codes and derive the Gilbert-Varshamov asymptotic rate"],
    paperClaim .entropyRateFormula .asymptoticBinaryEntropyRateFormula
      .intermediate
      [texSection "abstract and Weakly Self-Dual Codes, final two equations"
        "retain H_2(p) = -p log_2 p - (1-p) log_2(1-p), the distinct logical and weakly-self-dual dimensions, R = (n-2k)/n >= 1-2H_2(d/n), and the abstract's achievable rate 1-2H_2(2t/n)"],
    paperClaim .existenceResult .establishedAsymptoticExistence
      .mainConclusion
      [arxivPages "14-15"
        "prove nonconstructively that quantum error-correcting codes exist with the stated asymptotic lower rate bound"],

    paperClaim .independentChannel .independentChannelAssumption
      .setupPremise
      [texSection "Quantum Channels"
        "assume that different qubits decohere independently"],
    paperClaim .singleFidelity .singleQubitFidelityAssumption
      .setupPremise
      [texSection "Quantum Channels"
        "specify the selected single-qubit worst-case channel fidelity"],
    paperClaim .channelCalculation .memorylessChannelCalculation
      .intermediate
      [texSection "Quantum Channels"
        "assume independent single-qubit channel behavior, calculate the binomial projection onto the correctable subspace, and bound worst-case encoded fidelity"],
    paperClaim .channelResult .establishedChannelFidelity .mainConclusion
      [arxivPages "16-18"
        "obtain high-fidelity encoded transmission for the selected memoryless channel when its typical error fraction lies in the correctable range"],

    paperClaim .scope .qualifiedScope .intermediate
      [texSection "Weakly Self-Dual Codes and Quantum Channels"
        "state that the existence proof is nonconstructive, do not establish exact noisy quantum capacity, and do not analyze fault tolerance when the recovery operation itself is noisy"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble code construction, exact supported recovery, asymptotic existence, memoryless-channel fidelity, and retained scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateCodeSetup, premises := [],
      conclusion := .codeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateTwoBasisStructure, premises := [],
      conclusion := .basisCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTwoBasisStructure,
      premises := [.codeSetup, .basisCalculation],
      conclusion := .basisResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSupportedDecoherence, premises := [],
      conclusion := .supportedDecoherence, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateBitSyndrome, premises := [],
      conclusion := .bitCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBitRecovery,
      premises := [.basisResult, .supportedDecoherence, .bitCalculation],
      conclusion := .bitResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculatePhaseSyndrome, premises := [],
      conclusion := .phaseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTwoBasisCorrection,
      premises := [.bitResult, .phaseCalculation],
      conclusion := .phaseResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateArbitraryDecoherence, premises := [],
      conclusion := .arbitraryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExactRecovery,
      premises := [.phaseResult, .arbitraryCalculation],
      conclusion := .exactResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateWeaklySelfDualExistence, premises := [],
      conclusion := .existenceCalculation, inference := .computation,
      justification := .importedResult },
    { id := .retainAsymptoticEntropyRateFormula, premises := [],
      conclusion := .entropyRateFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAsymptoticExistence,
      premises := [.exactResult, .existenceCalculation, .entropyRateFormula],
      conclusion := .existenceResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIndependentChannel, premises := [],
      conclusion := .independentChannel, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateSingleQubitFidelity, premises := [],
      conclusion := .singleFidelity, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateMemorylessChannel, premises := [],
      conclusion := .channelCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveChannelFidelity,
      premises := [.exactResult, .independentChannel, .singleFidelity,
        .channelCalculation],
      conclusion := .channelResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainQualifiedScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.exactResult, .existenceResult, .channelResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateCodeSetup =>
      [texSection "Definitions and Quantum Codes"
        "state the nested-code encoding setup"]
  | .calculateTwoBasisStructure =>
      [texSection "Quantum Codes, eqs. (2)-(8)"
        "calculate computational- and rotated-basis codeword expansions"]
  | .deriveTwoBasisStructure =>
      [arxivPages "7-9" "derive the two-basis code structure"
        .reconstructedStep]
  | .stateSupportedDecoherence =>
      [texSection "Definitions and Decoding Quantum Codes"
        "state arbitrary decoherence on the selected support"]
  | .calculateBitSyndrome =>
      [texSection "Quantum Codes and Decoding Quantum Codes"
        "calculate nonrevealing computational-basis syndrome recovery"]
  | .deriveBitRecovery =>
      [arxivPages "9-12" "derive supported bit recovery" .reconstructedStep]
  | .calculatePhaseSyndrome =>
      [texSection "Decoding Quantum Codes"
        "calculate conjugate-basis phase recovery"]
  | .deriveTwoBasisCorrection =>
      [arxivPages "12-13" "derive the two-stage correction"
        .reconstructedStep]
  | .calculateArbitraryDecoherence =>
      [texSection "Decoding Quantum Codes, Theorem 1"
        "calculate the action of both recovery operators on arbitrary supported decoherence"]
  | .deriveExactRecovery =>
      [arxivPages "13" "factor out the restored codeword and conclude exact recovery"]
  | .calculateWeaklySelfDualExistence =>
      [texSection "Weakly Self-Dual Codes"
        "perform the nonconstructive weakly self-dual counting argument"]
  | .retainAsymptoticEntropyRateFormula =>
      [texSection "abstract and Weakly Self-Dual Codes, final two equations"
        "retain the printed binary entropy, dimension relation, counting lower bound, and separately stated correctable-error rate"]
  | .deriveAsymptoticExistence =>
      [arxivPages "14-15" "derive the asymptotic existence and rate result"]
  | .stateIndependentChannel =>
      [texSection "Quantum Channels"
        "state the independent-qubit channel assumption"]
  | .stateSingleQubitFidelity =>
      [texSection "Quantum Channels"
        "state the selected single-qubit fidelity input"]
  | .calculateMemorylessChannel =>
      [texSection "Quantum Channels"
        "calculate correctable-subspace probability and fidelity"]
  | .deriveChannelFidelity =>
      [arxivPages "16-18" "derive the high-fidelity channel consequence"]
  | .retainQualifiedScope =>
      [texSection "Weakly Self-Dual Codes and Quantum Channels"
        "retain nonconstructivity, capacity limits, and noisy-recovery scope"]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all scoped routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def codeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .codeConstruction, kind := .nestedClassicalCodeConstruction,
    dependsOn := [],
    steps := [.stateCodeSetup, .calculateTwoBasisStructure,
      .deriveTwoBasisStructure],
    outputs := [.basisResult] }

def bitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bitRecovery, kind := .computationalBasisSyndromeRecovery,
    dependsOn := [.codeConstruction],
    steps := [.stateSupportedDecoherence, .calculateBitSyndrome,
      .deriveBitRecovery],
    outputs := [.bitResult] }

def phaseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phaseRecovery, kind := .conjugateBasisSyndromeRecovery,
    dependsOn := [.bitRecovery],
    steps := [.calculatePhaseSyndrome, .deriveTwoBasisCorrection],
    outputs := [.phaseResult] }

def exactRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSupportedRecovery,
    kind := .arbitrarySupportedDecoherenceRecovery,
    dependsOn := [.phaseRecovery],
    steps := [.calculateArbitraryDecoherence, .deriveExactRecovery],
    outputs := [.exactResult] }

def existenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .asymptoticExistence,
    kind := .nonconstructiveWeaklySelfDualExistence,
    dependsOn := [.exactSupportedRecovery],
    steps := [.calculateWeaklySelfDualExistence,
      .retainAsymptoticEntropyRateFormula, .deriveAsymptoticExistence],
    outputs := [.existenceResult] }

def channelRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .memorylessChannelFidelity, kind := .independentChannelFidelity,
    dependsOn := [.exactSupportedRecovery],
    steps := [.stateIndependentChannel, .stateSingleQubitFidelity,
      .calculateMemorylessChannel, .deriveChannelFidelity],
    outputs := [.channelResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .unresolvedCapacityAndNoisyRecoveryScope,
    dependsOn := [], steps := [.retainQualifiedScope], outputs := [.scope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.exactSupportedRecovery, .asymptoticExistence,
      .memorylessChannelFidelity, .qualifiedScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [codeRoute, bitRoute, phaseRoute, exactRoute, existenceRoute,
    channelRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Calderbank-Shor quantum error-correcting codes (1996)"
    sources :=
      [originalPaper "complete author version"
        "original author TeX and stable arXiv PDF"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    codeRoute.dependsOn = [] /\
      bitRoute.dependsOn = [.codeConstruction] /\
      phaseRoute.dependsOn = [.bitRecovery] /\
      exactRoute.dependsOn = [.phaseRecovery] /\
      existenceRoute.dependsOn = [.exactSupportedRecovery] /\
      channelRoute.dependsOn = [.exactSupportedRecovery] /\
      scopeRoute.dependsOn = [] /\
      completeRoute.dependsOn =
        [.exactSupportedRecovery, .asymptoticExistence,
          .memorylessChannelFidelity, .qualifiedScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds codeRoute = [] /\
      routedArgument.routeDependencyIds bitRoute =
        [.codeConstruction] /\
      routedArgument.routeDependencyIds phaseRoute =
        [.bitRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds exactRoute =
        [.phaseRecovery, .bitRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds existenceRoute =
        [.exactSupportedRecovery, .phaseRecovery,
          .bitRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds channelRoute =
        [.exactSupportedRecovery, .phaseRecovery,
          .bitRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds scopeRoute = [] /\
      routedArgument.routeDependencyIds completeRoute =
        [.exactSupportedRecovery, .asymptoticExistence,
          .memorylessChannelFidelity, .qualifiedScope,
          .phaseRecovery, .bitRecovery, .codeConstruction] := by
  native_decide

theorem local_input_steps_are_premise_free :
    argument.stepRule? .stateCodeSetup =
        some ([], .codeSetup) /\
      argument.stepRule? .stateSupportedDecoherence =
        some ([], .supportedDecoherence) /\
      argument.stepRule? .stateIndependentChannel =
        some ([], .independentChannel) /\
      argument.stepRule? .stateSingleQubitFidelity =
        some ([], .singleFidelity) /\
      argument.stepRule? .retainQualifiedScope =
        some ([], .scope) := by
  native_decide

theorem calculation_contract_steps_are_premise_free :
    argument.stepRule? .calculateTwoBasisStructure =
        some ([], .basisCalculation) /\
      argument.stepRule? .calculateBitSyndrome =
        some ([], .bitCalculation) /\
      argument.stepRule? .calculatePhaseSyndrome =
        some ([], .phaseCalculation) /\
      argument.stepRule? .calculateArbitraryDecoherence =
        some ([], .arbitraryCalculation) /\
      argument.stepRule? .calculateWeaklySelfDualExistence =
        some ([], .existenceCalculation) /\
      argument.stepRule? .retainAsymptoticEntropyRateFormula =
        some ([], .entropyRateFormula) /\
      argument.stepRule? .calculateMemorylessChannel =
        some ([], .channelCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveTwoBasisStructure =
        some ([.codeSetup, .basisCalculation], .basisResult) /\
      argument.stepRule? .deriveBitRecovery =
        some ([.basisResult, .supportedDecoherence, .bitCalculation],
          .bitResult) /\
      argument.stepRule? .deriveTwoBasisCorrection =
        some ([.bitResult, .phaseCalculation], .phaseResult) /\
      argument.stepRule? .deriveExactRecovery =
        some ([.phaseResult, .arbitraryCalculation], .exactResult) /\
      argument.stepRule? .deriveAsymptoticExistence =
        some ([.exactResult, .existenceCalculation, .entropyRateFormula],
          .existenceResult) /\
      argument.stepRule? .deriveChannelFidelity =
        some ([.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation], .channelResult) /\
      argument.stepRule? .assembleCompleteResult =
        some ([.exactResult, .existenceResult, .channelResult, .scope],
          .completeResult) := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    codeRoute.outputs = [.basisResult] /\
      bitRoute.outputs = [.bitResult] /\
      phaseRoute.outputs = [.phaseResult] /\
      exactRoute.outputs = [.exactResult] /\
      existenceRoute.outputs = [.existenceResult] /\
      channelRoute.outputs = [.channelResult] /\
      scopeRoute.outputs = [.scope] /\
      completeRoute.outputs = [.completeResult] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .bitResult .deriveTwoBasisStructure /\
      argument.ClaimReliesOnStep .phaseResult .deriveBitRecovery /\
      argument.ClaimReliesOnStep .exactResult .deriveTwoBasisCorrection /\
      argument.ClaimReliesOnStep
        .existenceResult .deriveExactRecovery /\
      argument.ClaimReliesOnStep .channelResult .deriveExactRecovery /\
      argument.ClaimReliesOnStep .completeResult .deriveExactRecovery /\
      argument.ClaimReliesOnStep
        .completeResult .deriveAsymptoticExistence /\
      argument.ClaimReliesOnStep .completeResult .deriveChannelFidelity /\
      argument.ClaimReliesOnStep .completeResult .retainQualifiedScope := by
  native_decide

theorem exact_recovery_retains_supported_arbitrary_decoherence_route :
    argument.ClaimReliesOnJustification
        .exactResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .exactResult .paperDerivation := by
  decide

theorem asymptotic_existence_retains_imported_and_nonconstructive_scope :
    argument.ClaimReliesOnJustification
        .existenceResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

theorem channel_result_retains_independent_channel_model_status :
    argument.ClaimReliesOnJustification
        .channelResult .controlledApproximation := by
  decide

end PhysicsLogic.Papers.CalderbankShor1996
