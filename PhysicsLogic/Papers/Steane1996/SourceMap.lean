import PhysicsLogic.Logic.Route

/-!
# Steane 1996 Source Map

Auxiliary provenance, epistemic classification, and paper order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Steane1996

open PhysicsLogic.Logic

inductive Atom where
  | interferenceSetup
  | parityInterferenceCalculation
  | establishedParityInterpretation
  | codeConstructionSetup
  | cosetCodeCalculation
  | establishedCosetCode
  | declaredSupportedDefection
  | basisOneRecoveryCalculation
  | establishedBasisOneRecovery
  | basisTwoRecoveryCalculation
  | establishedTwoBasisReduction
  | exactRestorationCalculation
  | establishedExactRecovery
  | hammingAndClassicalExistenceBounds
  | binaryEntropyHammingRateFormula
  | simultaneousDualExistenceConjecture
  | equalDistanceExistenceProof
  | equalDistanceInverseEntropyWindowFormula
  | conditionalQuantumRateConclusion
  | completeRateScope
  | stochasticDefectionAssumption
  | independentDefectionAssumption
  | noiselessCorrectionAssumption
  | stochasticReliabilityCalculation
  | establishedModelConditionalReliability
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | interferenceSetup
  | parityCalculation
  | parityResult
  | codeSetup
  | codeCalculation
  | codeResult
  | supportedDefection
  | basisOneCalculation
  | basisOneResult
  | basisTwoCalculation
  | basisTwoResult
  | restorationCalculation
  | exactResult
  | establishedClassicalBounds
  | entropyHammingFormula
  | generalExistenceConjecture
  | equalDistanceProof
  | equalDistanceEntropyWindow
  | conditionalRate
  | rateScope
  | stochasticModel
  | independentDefection
  | noiselessCorrection
  | stochasticCalculation
  | reliabilityResult
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateInterferenceSetup
  | calculateParityInterference
  | deriveParityInterpretation
  | stateCodeConstruction
  | calculateCosetCode
  | deriveCosetCode
  | stateSupportedDefection
  | calculateBasisOneRecovery
  | deriveBasisOneRecovery
  | calculateBasisTwoRecovery
  | deriveTwoBasisReduction
  | calculateExactRestoration
  | deriveExactRecovery
  | calculateClassicalBounds
  | retainBinaryEntropyHammingFormula
  | retainGeneralExistenceConjecture
  | importEqualDistanceProof
  | calculateEqualDistanceEntropyWindow
  | deriveConditionalQuantumRate
  | assembleRateScope
  | stateStochasticModel
  | stateIndependentDefection
  | stateNoiselessCorrection
  | calculateStochasticReliability
  | deriveModelConditionalReliability
  | retainQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | parityInterpretation
  | codeConstruction
  | basisOneRecovery
  | twoBasisReduction
  | exactArbitraryRecovery
  | rateBoundsAndExistence
  | stochasticReliability
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | globalParityMultipleInterference
  | classicalCosetQuantumEncoding
  | firstBasisParallelSyndromeRecovery
  | complementaryBasisErrorReduction
  | arbitraryDefectionEnvironmentalDecoupling
  | provedConjecturalAndConditionalRateAssessment
  | stochasticIndependentErrorReliability
  | noisyCorrectionAndCapacityScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Steane, Multiple Particle Interference and Quantum Error Correction, Proc. R. Soc. Lond. A 452 (1996) 2551-2577, arXiv:quant-ph/9601029v3"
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
    paperClaim .interferenceSetup .interferenceSetup .setupPremise
      [texSection "section 2.1"
        "select an n-particle interference state and the two mutually rotated single-qubit bases"],
    paperClaim .parityCalculation .parityInterferenceCalculation
      .intermediate
      [texSection "sections 2.1-2.2, Theorems 1-4"
        "show that no proper subset reveals the phase, while full measurement exposes it through a parity check and general linear-code checks"],
    paperClaim .parityResult .establishedParityInterpretation
      .mainConclusion
      [arxivPages "5-10"
        "interpret multiple-particle interference as globally stored parity information described by classical codes"
        .reconstructedStep],

    paperClaim .codeSetup .codeConstructionSetup .setupPremise
      [texSection "sections 3.3-3.4, Theorem 5"
        "select related linear codes C+K, C, and its dual with the two required minimum distances and nonoverlapping cosets"],
    paperClaim .codeCalculation .cosetCodeCalculation .intermediate
      [texSection "section 3.4, Theorem 5 and corollary"
        "construct the code subspace from cosets in basis 1 and dual-code cosets in basis 2, with parity matrices specifying encoding and syndrome extraction"],
    paperClaim .codeResult .establishedCosetCode .mainConclusion
      [arxivPages "20-21"
        "establish the K-qubit coset encoding and explicit physical correction procedures"
        .reconstructedStep],

    paperClaim .supportedDefection .declaredSupportedDefection .setupPremise
      [texSection "section 3.5, before and after eq. (20)"
        "allow a completely general error, including environment entanglement, on a subset correctable in both bases"],
    paperClaim .basisOneCalculation .basisOneRecoveryCalculation
      .intermediate
      [texSection "section 3.5, eqs. (18)-(23)"
        "decompose by values of the defecting qubits, retain environment response independent of the logical coset, and correct all basis-1 error syndromes in parallel"],
    paperClaim .basisOneResult .establishedBasisOneRecovery .mainConclusion
      [arxivPages "22-25"
        "establish first-basis recovery without learning the logical superposition, while retaining residual environment entanglement"
        .reconstructedStep],

    paperClaim .basisTwoCalculation .basisTwoRecoveryCalculation
      .intermediate
      [texSection "section 3.5, proof of Theorem 6"
        "retain literal equation Cij and its signed finite syndrome sum, explicitly restore the inverse Fourier normalization suppressed in the author's notation, and combine the resulting actual amplitude identity with both local recovery operations"],
    paperClaim .basisTwoResult .establishedTwoBasisReduction
      .mainConclusion
      [arxivPages "25-26"
        "reduce arbitrary supported defection by correction in both bases"
        .reconstructedStep],

    paperClaim .restorationCalculation .exactRestorationCalculation
      .intermediate
      [texSection "section 3.5, final equations of Theorem 6"
        "retain the physical recovery isometries, norm-preserving supported coupling, and normalized input; the preceding two-basis amplitude calculation then gives a normalized common environment factor and the original reduced density without assuming restoration"],
    paperClaim .exactResult .establishedExactRecovery .mainConclusion
      [arxivPages "26"
        "return the quantum computer to its initial state and completely disentangle it from the environment"],

    paperClaim .establishedClassicalBounds
      .hammingAndClassicalExistenceBounds .intermediate
      [texSection "section 4, eqs. (34)-(36) and (38)-(39)"
        "apply the Hamming upper bound and classical Gilbert-Varshamov existence bounds"],
    paperClaim .entropyHammingFormula .binaryEntropyHammingRateFormula
      .intermediate
      [texSection "section 4, eqs. (35), (38), and (39)"
        "retain H(x) = x log_2(1/x) + (1-x) log_2(1/(1-x)), k_1+k_2=n+K, K/n, and the proved upper bound K/n <= 1-H(d_1/(2n))-H(d_2/(2n))"],
    paperClaim .generalExistenceConjecture
      .simultaneousDualExistenceConjecture .intermediate
      [texSection "section 4, paragraph after eq. (39)"
        "explicitly conjecture that simultaneous satisfaction of the two Gilbert-Varshamov conditions suffices for the related code pair"],
    paperClaim .equalDistanceProof .equalDistanceExistenceProof .intermediate
      [texSection "section 4, Nota bene"
        "record Calderbank and Shor's proof of the conjecture in the equal-distance weakly self-dual case"
        .laterClarification],
    paperClaim .equalDistanceEntropyWindow
      .equalDistanceInverseEntropyWindowFormula .intermediate
      [texSection "section 4, eqs. (41)-(42) and following numerical estimate"
        "retain H(d/n) >= (1-K/n)/2 >= H(d/(2n)), H^{-1}(1/2) <= d/n <= 2H^{-1}(1/2), H^{-1}(1/2) approximately 0.110028, and d/n < 0.22006 in the n much greater than K limit"],
    paperClaim .conditionalRate .conditionalQuantumRateConclusion
      .mainConclusion
      [texSection "section 4, eq. (40)"
        "derive K/n >= 1-H(d_1/n)-H(d_2/n) conditional on the explicitly unproved simultaneous-related-code existence assumption"],
    paperClaim .rateScope .completeRateScope .mainConclusion
      [arxivPages "27-33"
        "retain proved upper bounds, classical existence, the general conjecture, the equal-distance proof, the conditional lower bound, and the absence of a full noisy-channel capacity theorem"
        .reconstructedStep],

    paperClaim .stochasticModel .stochasticDefectionAssumption .setupPremise
      [texSection "section 4, paragraphs after eq. (42)"
        "assume a stochastic model in which a qubit defects with probability p during a time interval"],
    paperClaim .independentDefection .independentDefectionAssumption
      .setupPremise
      [texSection "section 4, paragraphs after eq. (42)"
        "assume errors in different qubits are independent"],
    paperClaim .noiselessCorrection .noiselessCorrectionAssumption
      .setupPremise
      [texSection "sections 4-5"
        "assume correction itself introduces no additional defection"],
    paperClaim .stochasticCalculation .stochasticReliabilityCalculation
      .intermediate
      [texSection "section 4, eqs. (43)-(44) and following large-number estimate"
        "use the binomial law and large-number estimate to calculate exponentially falling failure probability when correctable distance exceeds mean errors"],
    paperClaim .reliabilityResult
      .establishedModelConditionalReliability .mainConclusion
      [arxivPages "31-33"
        "establish exponential stabilization with polynomial resource increase inside the stated stochastic and noiseless-correction model"],

    paperClaim .scope .qualifiedScope .intermediate
      [texSection "section 5, concluding remarks"
        "retain noisy correction, full channel capacity, and the physical adequacy of the stochastic error model as unresolved"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble interference, code construction, exact recovery, rate analysis, model-conditional reliability, and open scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateInterferenceSetup, premises := [],
      conclusion := .interferenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateParityInterference, premises := [],
      conclusion := .parityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveParityInterpretation,
      premises := [.interferenceSetup, .parityCalculation],
      conclusion := .parityResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateCodeConstruction, premises := [],
      conclusion := .codeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateCosetCode, premises := [],
      conclusion := .codeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCosetCode, premises := [.codeSetup, .codeCalculation],
      conclusion := .codeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSupportedDefection, premises := [],
      conclusion := .supportedDefection, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateBasisOneRecovery, premises := [],
      conclusion := .basisOneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBasisOneRecovery,
      premises := [.codeResult, .supportedDefection, .basisOneCalculation],
      conclusion := .basisOneResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateBasisTwoRecovery, premises := [],
      conclusion := .basisTwoCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTwoBasisReduction,
      premises := [.basisOneResult, .basisTwoCalculation],
      conclusion := .basisTwoResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateExactRestoration, premises := [],
      conclusion := .restorationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExactRecovery,
      premises := [.basisTwoResult, .restorationCalculation],
      conclusion := .exactResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateClassicalBounds, premises := [],
      conclusion := .establishedClassicalBounds, inference := .computation,
      justification := .importedResult },
    { id := .retainBinaryEntropyHammingFormula, premises := [],
      conclusion := .entropyHammingFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .retainGeneralExistenceConjecture, premises := [],
      conclusion := .generalExistenceConjecture, inference := .introduce,
      justification := .authorExpectation },
    { id := .importEqualDistanceProof, premises := [],
      conclusion := .equalDistanceProof, inference := .introduce,
      justification := .importedResult },
    { id := .calculateEqualDistanceEntropyWindow,
      premises := [.entropyHammingFormula, .equalDistanceProof],
      conclusion := .equalDistanceEntropyWindow, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConditionalQuantumRate,
      premises := [.establishedClassicalBounds, .entropyHammingFormula,
        .generalExistenceConjecture],
      conclusion := .conditionalRate, inference := .computation,
      justification := .controlledApproximation },
    { id := .assembleRateScope,
      premises := [.establishedClassicalBounds, .entropyHammingFormula,
        .generalExistenceConjecture, .equalDistanceProof,
        .equalDistanceEntropyWindow, .conditionalRate],
      conclusion := .rateScope, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStochasticModel, premises := [],
      conclusion := .stochasticModel, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateIndependentDefection, premises := [],
      conclusion := .independentDefection, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateNoiselessCorrection, premises := [],
      conclusion := .noiselessCorrection, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateStochasticReliability, premises := [],
      conclusion := .stochasticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveModelConditionalReliability,
      premises := [.exactResult, .stochasticModel, .independentDefection,
        .noiselessCorrection, .stochasticCalculation],
      conclusion := .reliabilityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainQualifiedScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateInterferenceSetup =>
      [texSection "section 2.1" "state the selected multiple-interference setup"]
  | .calculateParityInterference =>
      [texSection "sections 2.1-2.2" "calculate the global parity realization"]
  | .deriveParityInterpretation =>
      [arxivPages "5-10" "derive the parity interpretation"
        .reconstructedStep]
  | .stateCodeConstruction =>
      [texSection "section 3.4, Theorem 5" "state the related-code setup"]
  | .calculateCosetCode =>
      [texSection "section 3.4" "construct basis-1 and basis-2 coset codes"]
  | .deriveCosetCode =>
      [arxivPages "20-21" "derive the code and physical procedures"]
  | .stateSupportedDefection =>
      [texSection "section 3.5" "state arbitrary supported defection"]
  | .calculateBasisOneRecovery =>
      [texSection "section 3.5, eqs. (18)-(23)"
        "calculate first-basis parallel syndrome recovery"]
  | .deriveBasisOneRecovery =>
      [arxivPages "22-25" "derive the first-basis recovery"
        .reconstructedStep]
  | .calculateBasisTwoRecovery =>
      [texSection "section 3.5, proof of Theorem 6"
        "calculate complementary-basis recovery"]
  | .deriveTwoBasisReduction =>
      [arxivPages "25-26" "derive arbitrary-error reduction"
        .reconstructedStep]
  | .calculateExactRestoration =>
      [texSection "section 3.5, final equations"
        "factor the computer from environment and apparatus"]
  | .deriveExactRecovery =>
      [arxivPages "26" "derive exact restoration and disentanglement"]
  | .calculateClassicalBounds =>
      [texSection "section 4, eqs. (34)-(36) and (38)-(39)"
        "calculate Hamming and classical Gilbert-Varshamov bounds"]
  | .retainBinaryEntropyHammingFormula =>
      [texSection "section 4, eqs. (35), (38), and (39)"
        "retain the binary-entropy definition, related-code dimension identity, quantum rate, and Hamming upper formula"]
  | .retainGeneralExistenceConjecture =>
      [texSection "section 4, after eq. (39)"
        "retain the simultaneous-code existence conjecture"]
  | .importEqualDistanceProof =>
      [texSection "section 4, Nota bene"
        "record the independent Calderbank-Shor equal-distance proof"
        .laterClarification]
  | .calculateEqualDistanceEntropyWindow =>
      [texSection "section 4, eqs. (41)-(42) and numerical estimate"
        "calculate the equal-distance entropy inequalities, inverse-entropy interval, and approximately 0.11 to 0.22006 distance window"]
  | .deriveConditionalQuantumRate =>
      [texSection "section 4, eq. (40)"
        "derive the conditional quantum-rate inequalities"]
  | .assembleRateScope =>
      [arxivPages "27-33" "assemble proved, conjectural, and open rate claims"
        .reconstructedStep]
  | .stateStochasticModel =>
      [texSection "section 4, after eq. (42)"
        "state the stochastic defection model"]
  | .stateIndependentDefection =>
      [texSection "section 4, after eq. (42)"
        "state independence of defections on different qubits"]
  | .stateNoiselessCorrection =>
      [texSection "sections 4-5"
        "state the noiseless-correction assumption"]
  | .calculateStochasticReliability =>
      [texSection "section 4, eqs. (43)-(44) and following large-number estimate"
        "calculate binomial success and exponential suppression"]
  | .deriveModelConditionalReliability =>
      [arxivPages "31-33" "derive reliability within the assumed model"]
  | .retainQualifiedScope =>
      [texSection "section 5" "retain noisy-correction and capacity obligations"]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all scoped routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def parityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityInterpretation, kind := .globalParityMultipleInterference,
    dependsOn := [],
    steps := [.stateInterferenceSetup, .calculateParityInterference,
      .deriveParityInterpretation],
    outputs := [.parityResult] }

def codeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .codeConstruction, kind := .classicalCosetQuantumEncoding,
    dependsOn := [],
    steps := [.stateCodeConstruction, .calculateCosetCode,
      .deriveCosetCode],
    outputs := [.codeResult] }

def firstBasisRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .basisOneRecovery, kind := .firstBasisParallelSyndromeRecovery,
    dependsOn := [.codeConstruction],
    steps := [.stateSupportedDefection, .calculateBasisOneRecovery,
      .deriveBasisOneRecovery],
    outputs := [.basisOneResult] }

def twoBasisRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoBasisReduction, kind := .complementaryBasisErrorReduction,
    dependsOn := [.basisOneRecovery],
    steps := [.calculateBasisTwoRecovery, .deriveTwoBasisReduction],
    outputs := [.basisTwoResult] }

def exactRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactArbitraryRecovery,
    kind := .arbitraryDefectionEnvironmentalDecoupling,
    dependsOn := [.twoBasisReduction],
    steps := [.calculateExactRestoration, .deriveExactRecovery],
    outputs := [.exactResult] }

def rateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rateBoundsAndExistence,
    kind := .provedConjecturalAndConditionalRateAssessment,
    dependsOn := [],
    steps := [.calculateClassicalBounds, .retainBinaryEntropyHammingFormula,
      .retainGeneralExistenceConjecture, .importEqualDistanceProof,
      .calculateEqualDistanceEntropyWindow, .deriveConditionalQuantumRate,
      .assembleRateScope],
    outputs := [.rateScope] }

def reliabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stochasticReliability,
    kind := .stochasticIndependentErrorReliability,
    dependsOn := [.exactArbitraryRecovery],
    steps := [.stateStochasticModel, .stateIndependentDefection,
      .stateNoiselessCorrection, .calculateStochasticReliability,
      .deriveModelConditionalReliability],
    outputs := [.reliabilityResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .noisyCorrectionAndCapacityScope,
    dependsOn := [], steps := [.retainQualifiedScope], outputs := [.scope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.parityInterpretation, .codeConstruction,
      .exactArbitraryRecovery, .rateBoundsAndExistence,
      .stochasticReliability, .qualifiedScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [parityRoute, codeRoute, firstBasisRoute, twoBasisRoute, exactRoute,
    rateRoute, reliabilityRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Steane multiple-particle interference and QEC (1996)"
    sources :=
      [originalPaper "complete final author version"
        "original final author TeX and stable arXiv PDF"]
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
    parityRoute.dependsOn = [] /\
      codeRoute.dependsOn = [] /\
      firstBasisRoute.dependsOn = [.codeConstruction] /\
      twoBasisRoute.dependsOn = [.basisOneRecovery] /\
      exactRoute.dependsOn = [.twoBasisReduction] /\
      rateRoute.dependsOn = [] /\
      reliabilityRoute.dependsOn = [.exactArbitraryRecovery] /\
      scopeRoute.dependsOn = [] /\
      completeRoute.dependsOn =
        [.parityInterpretation, .codeConstruction,
          .exactArbitraryRecovery, .rateBoundsAndExistence,
          .stochasticReliability, .qualifiedScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds parityRoute = [] /\
      routedArgument.routeDependencyIds codeRoute = [] /\
      routedArgument.routeDependencyIds firstBasisRoute =
        [.codeConstruction] /\
      routedArgument.routeDependencyIds twoBasisRoute =
        [.basisOneRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds exactRoute =
        [.twoBasisReduction, .basisOneRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds rateRoute = [] /\
      routedArgument.routeDependencyIds reliabilityRoute =
        [.exactArbitraryRecovery, .twoBasisReduction,
          .basisOneRecovery, .codeConstruction] /\
      routedArgument.routeDependencyIds scopeRoute = [] /\
      routedArgument.routeDependencyIds completeRoute =
        [.parityInterpretation, .codeConstruction,
          .exactArbitraryRecovery, .rateBoundsAndExistence,
          .stochasticReliability, .qualifiedScope,
          .twoBasisReduction, .basisOneRecovery] := by
  native_decide

theorem local_input_steps_are_premise_free :
    argument.stepRule? .stateInterferenceSetup =
        some ([], .interferenceSetup) /\
      argument.stepRule? .stateCodeConstruction =
        some ([], .codeSetup) /\
      argument.stepRule? .stateSupportedDefection =
        some ([], .supportedDefection) /\
      argument.stepRule? .retainGeneralExistenceConjecture =
        some ([], .generalExistenceConjecture) /\
      argument.stepRule? .importEqualDistanceProof =
        some ([], .equalDistanceProof) /\
      argument.stepRule? .stateStochasticModel =
        some ([], .stochasticModel) /\
      argument.stepRule? .stateIndependentDefection =
        some ([], .independentDefection) /\
      argument.stepRule? .stateNoiselessCorrection =
        some ([], .noiselessCorrection) /\
      argument.stepRule? .retainQualifiedScope =
        some ([], .scope) := by
  native_decide

theorem calculation_contract_steps_are_premise_free :
    argument.stepRule? .calculateParityInterference =
        some ([], .parityCalculation) /\
      argument.stepRule? .calculateCosetCode =
        some ([], .codeCalculation) /\
      argument.stepRule? .calculateBasisOneRecovery =
        some ([], .basisOneCalculation) /\
      argument.stepRule? .calculateBasisTwoRecovery =
        some ([], .basisTwoCalculation) /\
      argument.stepRule? .calculateExactRestoration =
        some ([], .restorationCalculation) /\
      argument.stepRule? .calculateClassicalBounds =
        some ([], .establishedClassicalBounds) /\
      argument.stepRule? .retainBinaryEntropyHammingFormula =
        some ([], .entropyHammingFormula) /\
      argument.stepRule? .calculateStochasticReliability =
        some ([], .stochasticCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveParityInterpretation =
        some ([.interferenceSetup, .parityCalculation], .parityResult) /\
      argument.stepRule? .deriveCosetCode =
        some ([.codeSetup, .codeCalculation], .codeResult) /\
      argument.stepRule? .deriveBasisOneRecovery =
        some ([.codeResult, .supportedDefection, .basisOneCalculation],
          .basisOneResult) /\
      argument.stepRule? .deriveTwoBasisReduction =
        some ([.basisOneResult, .basisTwoCalculation],
          .basisTwoResult) /\
      argument.stepRule? .deriveExactRecovery =
        some ([.basisTwoResult, .restorationCalculation], .exactResult) /\
      argument.stepRule? .calculateEqualDistanceEntropyWindow =
        some ([.entropyHammingFormula, .equalDistanceProof],
          .equalDistanceEntropyWindow) /\
      argument.stepRule? .deriveConditionalQuantumRate =
        some ([.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture], .conditionalRate) /\
      argument.stepRule? .assembleRateScope =
        some ([.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate], .rateScope) /\
      argument.stepRule? .deriveModelConditionalReliability =
        some ([.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation],
          .reliabilityResult) /\
      argument.stepRule? .assembleCompleteResult =
        some ([.parityResult, .codeResult, .exactResult, .rateScope,
          .reliabilityResult, .scope], .completeResult) := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    parityRoute.outputs = [.parityResult] /\
      codeRoute.outputs = [.codeResult] /\
      firstBasisRoute.outputs = [.basisOneResult] /\
      twoBasisRoute.outputs = [.basisTwoResult] /\
      exactRoute.outputs = [.exactResult] /\
      rateRoute.outputs = [.rateScope] /\
      reliabilityRoute.outputs = [.reliabilityResult] /\
      scopeRoute.outputs = [.scope] /\
      completeRoute.outputs = [.completeResult] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .basisOneResult .deriveCosetCode /\
      argument.ClaimReliesOnStep .basisTwoResult .deriveBasisOneRecovery /\
      argument.ClaimReliesOnStep .exactResult .deriveTwoBasisReduction /\
      argument.ClaimReliesOnStep
        .reliabilityResult .deriveExactRecovery /\
      argument.ClaimReliesOnStep
        .completeResult .deriveParityInterpretation /\
      argument.ClaimReliesOnStep .completeResult .deriveCosetCode /\
      argument.ClaimReliesOnStep .completeResult .deriveExactRecovery /\
      argument.ClaimReliesOnStep .completeResult .assembleRateScope /\
      argument.ClaimReliesOnStep
        .completeResult .deriveModelConditionalReliability /\
      argument.ClaimReliesOnStep
        .completeResult .retainQualifiedScope := by
  native_decide

theorem rate_scope_retains_general_conjecture_and_imported_equal_case :
    argument.ClaimReliesOnJustification
        .rateScope .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .rateScope .importedResult := by
  decide

theorem conditional_rate_depends_on_explicit_general_existence_conjecture :
    argument.ClaimReliesOnStep
        .conditionalRate .retainGeneralExistenceConjecture ∧
      argument.ClaimReliesOnJustification
        .conditionalRate .authorExpectation := by
  decide

theorem equal_distance_window_depends_on_proof_not_general_conjecture :
    argument.ClaimReliesOnStep
        .equalDistanceEntropyWindow .importEqualDistanceProof ∧
      ¬argument.ClaimReliesOnStep
        .equalDistanceEntropyWindow .retainGeneralExistenceConjecture := by
  decide

theorem reliability_retains_stochastic_model_status :
    argument.ClaimReliesOnJustification
        .reliabilityResult .controlledApproximation := by
  decide

theorem complete_result_retains_noisy_correction_open_obligation :
    argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Steane1996
