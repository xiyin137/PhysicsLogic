import PhysicsLogic.Logic.Route

/-!
# Hastings-Koma 2006 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.HastingsKoma2006`. The graph records no physical premise
or conclusion by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HastingsKoma2006

open PhysicsLogic.Logic

inductive Atom where
  | powerLawSetup
  | powerLawSupportChain
  | powerLawCalculation
  | powerLawInterpretation
  | powerLawPropagation
  | exponentialSetup
  | exponentialSupportChain
  | exponentialCalculation
  | propagationInterpretation
  | exponentialPropagation
  | filteringSetup
  | spectralDecomposition
  | gaussianFilterLemma
  | filteringCalculation
  | spectralFiltering
  | bosonicSetup
  | realTimeIntegral
  | decayOptimization
  | finiteVolumeSetup
  | finiteVolumeTransfer
  | thermodynamicTransfer
  | bosonicCalculation
  | bosonicClustering
  | fermionicSetup
  | fermionicRealTimeIntegral
  | fermionicDecayOptimization
  | fermionicCalculation
  | projectionIdentity
  | fermionicBridge
  | fermionicDecay
  | selfSimilaritySetup
  | selfSimilarityMatrix
  | selfSimilarityBridge
  | selfSimilarityStrengthening
  | uOneSetup
  | importedUOneDecay
  | translationSelfSimilarity
  | uOneUpgradeCalculation
  | uOneModelUpgrade
  | infiniteDegeneracySetup
  | infiniteDegeneracyMatrix
  | infiniteDegeneracyCalculation
  | infiniteDegeneracyExtension
  | paperScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | powerLawSetup
  | powerLawSupportChain
  | powerLawCalculation
  | powerLawInterpretation
  | powerLawPropagation
  | exponentialSetup
  | exponentialSupportChain
  | exponentialCalculation
  | propagationInterpretation
  | exponentialPropagation
  | filteringSetup
  | spectralDecomposition
  | gaussianFilterLemma
  | filteringCalculation
  | spectralFiltering
  | bosonicSetup
  | realTimeIntegral
  | decayOptimization
  | finiteVolumeSetup
  | finiteVolumeTransfer
  | thermodynamicTransfer
  | bosonicCalculation
  | bosonicClustering
  | fermionicSetup
  | fermionicRealTimeIntegral
  | fermionicDecayOptimization
  | fermionicCalculation
  | projectionIdentity
  | fermionicBridge
  | fermionicDecay
  | selfSimilaritySetup
  | selfSimilarityMatrix
  | selfSimilarityBridge
  | selfSimilarityStrengthening
  | uOneSetup
  | importedUOneDecay
  | translationSelfSimilarity
  | uOneUpgradeCalculation
  | uOneModelUpgrade
  | infiniteDegeneracySetup
  | infiniteDegeneracyMatrix
  | infiniteDegeneracyCalculation
  | infiniteDegeneracyExtension
  | paperScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePowerLawSetup
  | supplyPowerLawSupportChain
  | supplyPowerLawCalculation
  | supplyPowerLawInterpretation
  | derivePowerLawPropagation
  | stateExponentialSetup
  | supplyExponentialSupportChain
  | supplyExponentialCalculation
  | supplyPropagationInterpretation
  | deriveExponentialPropagation
  | stateFilteringSetup
  | supplySpectralDecomposition
  | supplyGaussianFilterLemma
  | supplyFilteringCalculation
  | deriveSpectralFiltering
  | stateBosonicSetup
  | supplyRealTimeIntegral
  | supplyDecayOptimization
  | stateFiniteVolumeSetup
  | supplyFiniteVolumeTransfer
  | transferThermodynamicLimit
  | supplyBosonicCalculation
  | deriveBosonicClustering
  | stateFermionicSetup
  | supplyFermionicRealTimeIntegral
  | supplyFermionicDecayOptimization
  | supplyFermionicCalculation
  | supplyProjectionIdentity
  | supplyFermionicBridge
  | deriveFermionicDecay
  | stateSelfSimilaritySetup
  | supplySelfSimilarityMatrix
  | supplySelfSimilarityBridge
  | deriveSelfSimilarityStrengthening
  | stateUOneSetup
  | supplyImportedUOneDecay
  | supplyTranslationSelfSimilarity
  | supplyUOneUpgradeCalculation
  | deriveUOneModelUpgrade
  | stateInfiniteDegeneracySetup
  | supplyInfiniteDegeneracyMatrix
  | supplyInfiniteDegeneracyCalculation
  | deriveInfiniteDegeneracyExtension
  | recordPaperScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | powerLawPropagation
  | exponentialPropagation
  | spectralFiltering
  | bosonicCorrectedClustering
  | fermionicCorrelationDecay
  | selfSimilarityStrengthening
  | uOneModelUpgrade
  | infiniteDegeneracyExtension
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | powerLawSupportChainIteration
  | exponentialSupportChainIteration
  | gaussianNegativeFrequencyFiltering
  | correctedBosonicGapClustering
  | anticommutatorFermionClustering
  | selfSimilarityMatrixVanishing
  | importedUOneApplication
  | controlledDegeneracyExtension
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. B. Hastings and T. Koma, Spectral Gap and Exponential Decay of Correlations, arXiv:math-ph/0507008v3, Commun. Math. Phys. 265 (2006), 781-804"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperPage
    (page texLines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("v3 PDF p. " ++ page ++ ", author TeX lines " ++ texLines)
    description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .powerLawSetup .powerLawSetup .setupPremise
      [paperPage "3-5, 18" "166-258, 1321-1335"
        "state the lattice, local Hamiltonian, separated observables, and either power-law interaction assumption"],
    paperClaim .powerLawSupportChain .powerLawSupportChain .intermediate
      [paperPage "18-20" "1367-1505"
        "derive the real-time commutator integral inequality and iterate overlapping supports"
        .reconstructedStep],
    paperClaim .powerLawCalculation .powerLawCalculation .intermediate
      [paperPage "20-22" "1508-1660"
        "control the support-chain sums and resum the power series"
        .reconstructedStep],
    paperClaim .powerLawInterpretation .powerLawInterpretation .intermediate
      [paperPage "1-2, 6, 18-22" "125-160, 388-405, 1305-1315, 1321-1660"
        "interpret the power-law velocity parameter as an upper information-propagation speed with an algebraic spatial tail"],
    paperClaim .powerLawPropagation .powerLawPropagation .mainConclusion
      [paperPage "18-22" "1321-1340, 1367-1660"
        "establish the power-law Lieb-Robinson bound, including the fermionic anticommutator variant"],

    paperClaim .exponentialSetup .exponentialSetup .setupPremise
      [paperPage "3-5, 18" "260-305, 1343-1358"
        "state either exponential interaction assumption for separated local observables"],
    paperClaim .exponentialSupportChain .exponentialSupportChain .intermediate
      [paperPage "18-20" "1367-1505"
        "derive and iterate the same real-time support-chain inequality"
        .reconstructedStep],
    paperClaim .exponentialCalculation .exponentialCalculation .intermediate
      [paperPage "18-22" "1343-1364, 1367-1660"
        "insert exponential interaction control into the support-chain expansion"
        .reconstructedStep],
    paperClaim .propagationInterpretation .propagationInterpretation
      .intermediate
      [paperPage "1-2, 6, 18" "125-160, 388-405, 1305-1315"
        "interpret the velocity parameter as an upper information-propagation speed while restricting the proof to real time"],
    paperClaim .exponentialPropagation .exponentialPropagation
      .mainConclusion
      [paperPage "18-22" "1343-1364, 1367-1660"
        "establish an exponentially suppressed, state-independent real-time propagation bound"],

    paperClaim .filteringSetup .filteringSetup .setupPremise
      [paperPage "5-6, 10" "308-365, 735-807"
        "select a uniformly gapped ground sector and separated local observables"],
    paperClaim .spectralDecomposition .spectralDecomposition .intermediate
      [paperPage "10-11" "751-806"
        "decompose commutator matrix elements into excited- and ground-sector frequency components"
        .reconstructedStep],
    paperClaim .gaussianFilterLemma .gaussianFilterLemma .intermediate
      [paperPage "11-12" "809-926"
        "prove the Gaussian negative-frequency filter lemma"
        .reconstructedStep],
    paperClaim .filteringCalculation .filteringCalculation .intermediate
      [paperPage "12" "928-943"
        "extract the negative-frequency contribution and isolate the ground-sector term"
        .reconstructedStep],
    paperClaim .spectralFiltering .spectralFiltering .mainConclusion
      [paperPage "10-12" "735-943"
        "establish the paper's spectral-filtering route"],

    paperClaim .bosonicSetup .bosonicSetup .setupPremise
      [paperPage "6-7, 10" "431-456, 738-755"
        "combine exponential propagation, spectral filtering, and a separated bosonic pair"],
    paperClaim .realTimeIntegral .realTimeIntegral .intermediate
      [paperPage "12-13" "945-978"
        "bound the Gaussian real-time integral by the Lieb-Robinson estimate"
        .reconstructedStep],
    paperClaim .decayOptimization .decayOptimization .intermediate
      [paperPage "13-14" "979-1034"
        "optimize the filter parameter against distance and the spectral gap"
        .reconstructedStep],
    paperClaim .finiteVolumeSetup .finiteVolumeSetup .setupPremise
      [paperPage "3, 6-7, 13-14" "308-365, 431-456, 943-1034"
        "select the matrix ground bands, normalized vector-state family, uniform estimate with vanishing finite-volume error, and weak-star limiting state"],
    paperClaim .finiteVolumeTransfer .finiteVolumeTransfer .intermediate
      [paperPage "3, 13-14" "344-365, 943-1034"
        "transfer the actual corrected correlations and vanishing finite-volume error through their weak-star limits"
        .reconstructedStep],
    paperClaim .thermodynamicTransfer .thermodynamicTransfer .intermediate
      [paperPage "13-14, 17-22" "943-1034, 1367-1660"
        "transfer the uniformly controlled finite-volume estimate through the selected infinite-volume ground-state limit"
        .reconstructedStep],
    paperClaim .bosonicCalculation .bosonicCalculation .intermediate
      [paperPage "13-14" "1008-1035"
        "calculate the bosonic correlation after subtracting its ground-sector correction"
        .reconstructedStep,
       paperPage "6-7" "431-456"
        "retain the corrected-correlation subtraction, tilde eta/mu rates, all-positive-separation domain, and selected power-law or exponential bound branch"],
    paperClaim .bosonicClustering .bosonicClustering .mainConclusion
      [paperPage "6-7, 10-14" "431-456, 735-1037"
        "prove shared-channel power-law or exponential decay of the corrected bosonic correlation while retaining the printed value-level bound"],

    paperClaim .fermionicSetup .fermionicSetup .setupPremise
      [paperPage "5-6, 14" "332-429, 1058-1066"
        "combine propagation and filtering for a separated fermionic pair"],
    paperClaim .fermionicRealTimeIntegral .fermionicRealTimeIntegral
      .intermediate
      [paperPage "12-14" "945-978, 1058-1076"
        "apply the real-time propagation estimate to the anticommutator route"
        .reconstructedStep],
    paperClaim .fermionicDecayOptimization .fermionicDecayOptimization
      .intermediate
      [paperPage "13-14" "979-1034, 1058-1076"
        "use the same gap-versus-propagation optimization for the fermionic route"
        .reconstructedStep],
    paperClaim .fermionicCalculation .fermionicCalculation .intermediate
      [paperPage "14" "1038-1088"
        "derive corrected bounds with the anticommutator signs, retaining both the arbitrary vector-state limit and the separate normalized ground-sector average"
        .reconstructedStep],
    paperClaim .projectionIdentity .projectionIdentity .intermediate
      [paperPage "6, 14" "407-429, 1038-1044, 1077-1085"
        "preserve trace cyclicity through the projected bilinear weak-star limit of the normalized ground-sector average"],
    paperClaim .fermionicBridge .fermionicBridge .intermediate
      [paperPage "14" "1077-1088"
        "combine the corrected bound for the normalized ground-sector average with its projection identity to obtain the unsubtracted bound"
        .reconstructedStep],
    paperClaim .fermionicDecay .fermionicDecay .mainConclusion
      [paperPage "5-6, 14" "367-429, 1058-1088"
        "retain corrected clustering for the chosen vector-state limit and prove unsubtracted decay for the normalized ground-sector average"],

    paperClaim .selfSimilaritySetup .selfSimilaritySetup .setupPremise
      [paperPage "7-8, 15" "450-516, 1093-1110"
        "add finite ground-sector degeneracy, distant symmetry copies, and prior decay to zero"],
    paperClaim .selfSimilarityMatrix .selfSimilarityMatrix .intermediate
      [paperPage "15-17" "1175-1254"
        "use linear dependence among distant-copy ground-sector matrix-element vectors to force vanishing"
        .reconstructedStep],
    paperClaim .selfSimilarityBridge .selfSimilarityBridge .intermediate
      [paperPage "15-17" "1103-1110, 1175-1254"
        "remove the ground-sector correction from the bosonic clustering bound"
        .reconstructedStep],
    paperClaim .selfSimilarityStrengthening .selfSimilarityStrengthening
      .mainConclusion
      [paperPage "7-8, 15-17" "458-530, 1093-1254"
        "upgrade corrected bosonic clustering to decay of the full correlation under self-similarity"],

    paperClaim .uOneSetup .uOneSetup .setupPremise
      [paperPage "8-10" "533-732"
        "select the gapped finite-range U(1)-symmetric XXZ or Hubbard examples in dimension below two"],
    paperClaim .importedUOneDecay .importedUOneDecay .intermediate
      [paperPage "8-10" "533-580, 622-645, 671-727"
        "invoke Koma's earlier stretched-exponential decay bounds for U(1)-vector observables"
        .reconstructedStep],
    paperClaim .translationSelfSimilarity .translationSelfSimilarity
      .intermediate
      [paperPage "8, 10" "519-523, 581-588, 728-732"
        "identify translation invariance as a realization of self-similarity"],
    paperClaim .uOneUpgradeCalculation .uOneUpgradeCalculation
      .intermediate
      [paperPage "8-10" "573-588, 637-645, 728-732"
        "combine imported decay, translation self-similarity, and corrected clustering"
        .reconstructedStep],
    paperClaim .uOneModelUpgrade .uOneModelUpgrade .mainConclusion
      [paperPage "8-10" "573-588, 622-732"
        "upgrade the selected XXZ and Hubbard correlations to exponential decay"],

    paperClaim .infiniteDegeneracySetup .infiniteDegeneracySetup
      .setupPremise
      [paperPage "15-16" "1093-1173"
        "allow finite-volume ground-sector degeneracy to grow subject to the stated distance-decay control"],
    paperClaim .infiniteDegeneracyMatrix .infiniteDegeneracyMatrix
      .intermediate
      [paperPage "16-17" "1175-1254"
        "derive the finite-volume distant-copy matrix estimate"
        .reconstructedStep],
    paperClaim .infiniteDegeneracyCalculation
      .infiniteDegeneracyCalculation .intermediate
      [paperPage "16-17" "1138-1254"
        "take the controlled infinite-volume limit and remove the correction"
        .reconstructedStep],
    paperClaim .infiniteDegeneracyExtension .infiniteDegeneracyExtension
      .mainConclusion
      [paperPage "16-17" "1138-1266"
        "extend the bosonic result when finite-volume degeneracy grows slowly enough"],

    paperClaim .paperScope .paperScope .intermediate
      [paperPage "6, 14, 17-18" "397-405, 1086-1088, 1256-1319"
        "retain finite optimized rates, real-time-only propagation, nonconverse scope, and the necessity of a bosonic ground-sector correction"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [paperPage "1-22" "100-1660"
        "assemble all propagation, filtering, clustering, application, and scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePowerLawSetup, premises := [],
      conclusion := .powerLawSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPowerLawSupportChain, premises := [],
      conclusion := .powerLawSupportChain, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPowerLawCalculation, premises := [],
      conclusion := .powerLawCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPowerLawInterpretation, premises := [],
      conclusion := .powerLawInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .derivePowerLawPropagation,
      premises := [.powerLawSetup, .powerLawSupportChain,
        .powerLawCalculation, .powerLawInterpretation],
      conclusion := .powerLawPropagation,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateExponentialSetup, premises := [],
      conclusion := .exponentialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyExponentialSupportChain, premises := [],
      conclusion := .exponentialSupportChain, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyExponentialCalculation, premises := [],
      conclusion := .exponentialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPropagationInterpretation, premises := [],
      conclusion := .propagationInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveExponentialPropagation,
      premises := [.exponentialSetup, .exponentialSupportChain,
        .exponentialCalculation, .propagationInterpretation],
      conclusion := .exponentialPropagation,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateFilteringSetup, premises := [],
      conclusion := .filteringSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpectralDecomposition, premises := [],
      conclusion := .spectralDecomposition, inference := .reduction,
      justification := .paperDerivation },
    { id := .supplyGaussianFilterLemma, premises := [],
      conclusion := .gaussianFilterLemma, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFilteringCalculation, premises := [],
      conclusion := .filteringCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSpectralFiltering,
      premises := [.filteringSetup, .spectralDecomposition,
        .gaussianFilterLemma, .filteringCalculation],
      conclusion := .spectralFiltering,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateBosonicSetup, premises := [],
      conclusion := .bosonicSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRealTimeIntegral, premises := [],
      conclusion := .realTimeIntegral, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyDecayOptimization, premises := [],
      conclusion := .decayOptimization, inference := .computation,
      justification := .paperDerivation },
    { id := .stateFiniteVolumeSetup, premises := [],
      conclusion := .finiteVolumeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFiniteVolumeTransfer, premises := [],
      conclusion := .finiteVolumeTransfer, inference := .transport,
      justification := .paperDerivation },
    { id := .transferThermodynamicLimit,
      premises := [.finiteVolumeSetup, .finiteVolumeTransfer],
      conclusion := .thermodynamicTransfer, inference := .transport,
      justification := .paperDerivation },
    { id := .supplyBosonicCalculation, premises := [],
      conclusion := .bosonicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBosonicClustering,
      premises := [.bosonicSetup, .realTimeIntegral, .decayOptimization,
        .thermodynamicTransfer, .bosonicCalculation],
      conclusion := .bosonicClustering,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateFermionicSetup, premises := [],
      conclusion := .fermionicSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFermionicRealTimeIntegral, premises := [],
      conclusion := .fermionicRealTimeIntegral, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFermionicDecayOptimization, premises := [],
      conclusion := .fermionicDecayOptimization, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFermionicCalculation, premises := [],
      conclusion := .fermionicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyProjectionIdentity, premises := [],
      conclusion := .projectionIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFermionicBridge, premises := [],
      conclusion := .fermionicBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveFermionicDecay,
      premises := [.fermionicSetup, .fermionicRealTimeIntegral,
        .fermionicDecayOptimization, .fermionicCalculation,
        .projectionIdentity, .fermionicBridge],
      conclusion := .fermionicDecay,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateSelfSimilaritySetup, premises := [],
      conclusion := .selfSimilaritySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySelfSimilarityMatrix, premises := [],
      conclusion := .selfSimilarityMatrix, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySelfSimilarityBridge, premises := [],
      conclusion := .selfSimilarityBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveSelfSimilarityStrengthening,
      premises := [.selfSimilaritySetup, .selfSimilarityMatrix,
        .selfSimilarityBridge],
      conclusion := .selfSimilarityStrengthening,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateUOneSetup, premises := [],
      conclusion := .uOneSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyImportedUOneDecay, premises := [],
      conclusion := .importedUOneDecay, inference := .transport,
      justification := .importedResult },
    { id := .supplyTranslationSelfSimilarity, premises := [],
      conclusion := .translationSelfSimilarity,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyUOneUpgradeCalculation, premises := [],
      conclusion := .uOneUpgradeCalculation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveUOneModelUpgrade,
      premises := [.uOneSetup, .importedUOneDecay,
        .translationSelfSimilarity, .bosonicClustering,
        .uOneUpgradeCalculation],
      conclusion := .uOneModelUpgrade,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateInfiniteDegeneracySetup, premises := [],
      conclusion := .infiniteDegeneracySetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyInfiniteDegeneracyMatrix, premises := [],
      conclusion := .infiniteDegeneracyMatrix, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyInfiniteDegeneracyCalculation, premises := [],
      conclusion := .infiniteDegeneracyCalculation,
      inference := .transport, justification := .paperDerivation },
    { id := .deriveInfiniteDegeneracyExtension,
      premises := [.infiniteDegeneracySetup, .infiniteDegeneracyMatrix,
        .infiniteDegeneracyCalculation],
      conclusion := .infiniteDegeneracyExtension,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .recordPaperScope, premises := [],
      conclusion := .paperScope, inference := .obstruction,
      justification := .paperDerivation },
    { id := .assembleCompleteResult,
      premises := [.powerLawPropagation, .exponentialPropagation,
        .spectralFiltering, .bosonicClustering, .fermionicDecay,
        .selfSimilarityStrengthening, .uOneModelUpgrade,
        .infiniteDegeneracyExtension, .paperScope],
      conclusion := .completeResult,
      inference := .logicalComposition, justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .statePowerLawSetup =>
      [paperPage "3-5, 18" "166-258, 1321-1335"
        "state the power-law propagation setup"]
  | .supplyPowerLawSupportChain =>
      [paperPage "18-20" "1367-1505" "derive and iterate the commutator inequality"
        .reconstructedStep]
  | .supplyPowerLawCalculation =>
      [paperPage "20-22" "1508-1660" "control and resum power-law support chains"
        .reconstructedStep]
  | .supplyPowerLawInterpretation =>
      [paperPage "1-2, 6, 18-22"
        "125-160, 388-405, 1305-1315, 1321-1660"
        "interpret the power-law velocity bound and algebraic spatial tail"]
  | .derivePowerLawPropagation =>
      [paperPage "18-22" "1321-1340, 1367-1660"
        "derive the power-law propagation theorem"]
  | .stateExponentialSetup =>
      [paperPage "3-5, 18" "260-305, 1343-1358"
        "state the exponential propagation setup"]
  | .supplyExponentialSupportChain =>
      [paperPage "18-20" "1367-1505" "derive and iterate the commutator inequality"
        .reconstructedStep]
  | .supplyExponentialCalculation =>
      [paperPage "18-22" "1343-1364, 1367-1660"
        "insert exponential interaction control" .reconstructedStep]
  | .supplyPropagationInterpretation =>
      [paperPage "1-2, 6, 18" "125-160, 388-405, 1305-1315"
        "interpret the velocity bound and retain real-time scope"]
  | .deriveExponentialPropagation =>
      [paperPage "18-22" "1343-1364, 1367-1660"
        "derive exponential finite-velocity propagation"]
  | .stateFilteringSetup =>
      [paperPage "5-6, 10" "308-365, 735-807"
        "state the uniformly gapped filtering setup"]
  | .supplySpectralDecomposition =>
      [paperPage "10-11" "751-806" "decompose the frequency contributions"
        .reconstructedStep]
  | .supplyGaussianFilterLemma =>
      [paperPage "11-12" "809-926" "prove the Gaussian filter lemma"
        .reconstructedStep]
  | .supplyFilteringCalculation =>
      [paperPage "12" "928-943" "extract the negative-frequency component"
        .reconstructedStep]
  | .deriveSpectralFiltering =>
      [paperPage "10-12" "735-943" "assemble spectral filtering"
        .reconstructedStep]
  | .stateBosonicSetup =>
      [paperPage "6-7, 10" "431-456, 738-755"
        "state the bosonic clustering setup"]
  | .supplyRealTimeIntegral =>
      [paperPage "12-13" "945-978" "bound the real-time integral"
        .reconstructedStep]
  | .supplyDecayOptimization =>
      [paperPage "13-14" "979-1034" "optimize the filter parameter"
        .reconstructedStep]
  | .stateFiniteVolumeSetup =>
      [paperPage "3, 6-7, 13-14" "308-365, 431-456, 943-1034"
        "state the finite-volume family, uniform estimate, and selected weak-star limit"]
  | .supplyFiniteVolumeTransfer =>
      [paperPage "3, 13-14" "344-365, 943-1034"
        "supply the finite-volume-to-limit transfer calculation"
        .reconstructedStep]
  | .transferThermodynamicLimit =>
      [paperPage "13-14, 17-22" "943-1034, 1367-1660"
        "use uniform finite-volume bounds and the selected weak-star limit to pass to infinite volume"
        .reconstructedStep]
  | .supplyBosonicCalculation =>
      [paperPage "13-14" "1008-1035" "calculate the corrected correlation bound"
        .reconstructedStep,
       paperPage "6-7" "431-456"
        "retain the printed subtraction, tilde-rate definitions, and selected decay branch"]
  | .deriveBosonicClustering =>
      [paperPage "6-7, 10-14" "431-456, 735-1037"
        "derive corrected bosonic clustering while retaining the printed bound"]
  | .stateFermionicSetup =>
      [paperPage "5-6, 14" "332-429, 1058-1066"
        "state the fermionic clustering setup"]
  | .supplyFermionicRealTimeIntegral =>
      [paperPage "12-14" "945-978, 1058-1076"
        "bound the anticommutator real-time integral" .reconstructedStep]
  | .supplyFermionicDecayOptimization =>
      [paperPage "13-14" "979-1034, 1058-1076"
        "optimize the fermionic decay parameter" .reconstructedStep]
  | .supplyFermionicCalculation =>
      [paperPage "14" "1058-1076" "perform the anticommutator calculation"
        .reconstructedStep]
  | .supplyProjectionIdentity =>
      [paperPage "6, 14" "407-429, 1038-1044, 1077-1085"
        "apply the normalized projection identity"]
  | .supplyFermionicBridge =>
      [paperPage "14" "1077-1088" "remove the fermionic correction"
        .reconstructedStep]
  | .deriveFermionicDecay =>
      [paperPage "5-6, 14" "367-429, 1058-1088"
        "derive unsubtracted fermionic decay"]
  | .stateSelfSimilaritySetup =>
      [paperPage "7-8, 15" "450-516, 1093-1110"
        "state finite-degeneracy self-similarity"]
  | .supplySelfSimilarityMatrix =>
      [paperPage "15-17" "1175-1254" "derive matrix-element vanishing"
        .reconstructedStep]
  | .supplySelfSimilarityBridge =>
      [paperPage "15-17" "1103-1110, 1175-1254"
        "remove the bosonic ground-sector correction" .reconstructedStep]
  | .deriveSelfSimilarityStrengthening =>
      [paperPage "7-8, 15-17" "458-530, 1093-1254"
        "derive the self-similarity strengthening"]
  | .stateUOneSetup =>
      [paperPage "8-10" "533-732"
        "state the finite-range U(1)-symmetric model setup"]
  | .supplyImportedUOneDecay =>
      [paperPage "8-10" "533-580, 622-727" "import Koma's prior decay theorem"
        .reconstructedStep]
  | .supplyTranslationSelfSimilarity =>
      [paperPage "8, 10" "519-523, 581-588, 728-732"
        "realize self-similarity by translation"]
  | .supplyUOneUpgradeCalculation =>
      [paperPage "8-10" "573-588, 637-645, 728-732"
        "combine prior decay and corrected clustering" .reconstructedStep]
  | .deriveUOneModelUpgrade =>
      [paperPage "8-10" "573-588, 622-732"
        "derive exponential model correlation decay"]
  | .stateInfiniteDegeneracySetup =>
      [paperPage "15-16" "1093-1173"
        "state the controlled finite-volume degeneracy hypothesis"]
  | .supplyInfiniteDegeneracyMatrix =>
      [paperPage "16-17" "1175-1254" "derive the distant-copy matrix estimate"
        .reconstructedStep]
  | .supplyInfiniteDegeneracyCalculation =>
      [paperPage "16-17" "1138-1254" "transfer the estimate to the limit"
        .reconstructedStep]
  | .deriveInfiniteDegeneracyExtension =>
      [paperPage "16-17" "1138-1266"
        "derive the controlled infinite-degeneracy extension"]
  | .recordPaperScope =>
      [paperPage "6, 14, 17-18" "397-405, 1086-1088, 1256-1319"
        "record rate, converse, correction, and real-time scope"]
  | .assembleCompleteResult =>
      [paperPage "1-22" "100-1660" "assemble all paper routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def powerLawRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .powerLawPropagation,
    kind := .powerLawSupportChainIteration,
    dependsOn := [],
    steps := [.statePowerLawSetup, .supplyPowerLawSupportChain,
      .supplyPowerLawCalculation, .supplyPowerLawInterpretation,
      .derivePowerLawPropagation],
    outputs := [.powerLawPropagation, .powerLawInterpretation] }

def exponentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exponentialPropagation,
    kind := .exponentialSupportChainIteration,
    dependsOn := [],
    steps := [.stateExponentialSetup, .supplyExponentialSupportChain,
      .supplyExponentialCalculation, .supplyPropagationInterpretation,
      .deriveExponentialPropagation],
    outputs := [.exponentialPropagation, .propagationInterpretation] }

def filteringRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectralFiltering,
    kind := .gaussianNegativeFrequencyFiltering,
    dependsOn := [],
    steps := [.stateFilteringSetup, .supplySpectralDecomposition,
      .supplyGaussianFilterLemma, .supplyFilteringCalculation,
      .deriveSpectralFiltering],
    outputs := [.spectralFiltering] }

def bosonicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bosonicCorrectedClustering,
    kind := .correctedBosonicGapClustering,
    dependsOn := [.powerLawPropagation, .exponentialPropagation,
      .spectralFiltering],
    steps := [.stateBosonicSetup, .supplyRealTimeIntegral,
      .supplyDecayOptimization, .stateFiniteVolumeSetup,
      .supplyFiniteVolumeTransfer, .transferThermodynamicLimit,
      .supplyBosonicCalculation,
      .deriveBosonicClustering],
    outputs := [.bosonicClustering] }

def fermionicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fermionicCorrelationDecay,
    kind := .anticommutatorFermionClustering,
    dependsOn := [.powerLawPropagation, .exponentialPropagation,
      .spectralFiltering],
    steps := [.stateFermionicSetup, .supplyFermionicRealTimeIntegral,
      .supplyFermionicDecayOptimization, .supplyFermionicCalculation,
      .supplyProjectionIdentity, .supplyFermionicBridge,
      .deriveFermionicDecay],
    outputs := [.fermionicDecay] }

def selfSimilarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selfSimilarityStrengthening,
    kind := .selfSimilarityMatrixVanishing,
    dependsOn := [.bosonicCorrectedClustering],
    steps := [.stateSelfSimilaritySetup, .supplySelfSimilarityMatrix,
      .supplySelfSimilarityBridge, .deriveSelfSimilarityStrengthening],
    outputs := [.selfSimilarityStrengthening] }

def uOneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uOneModelUpgrade,
    kind := .importedUOneApplication,
    dependsOn := [.bosonicCorrectedClustering],
    steps := [.stateUOneSetup, .supplyImportedUOneDecay,
      .supplyTranslationSelfSimilarity, .supplyUOneUpgradeCalculation,
      .deriveUOneModelUpgrade],
    outputs := [.uOneModelUpgrade] }

def infiniteDegeneracyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteDegeneracyExtension,
    kind := .controlledDegeneracyExtension,
    dependsOn := [.bosonicCorrectedClustering],
    steps := [.stateInfiniteDegeneracySetup,
      .supplyInfiniteDegeneracyMatrix,
      .supplyInfiniteDegeneracyCalculation,
      .deriveInfiniteDegeneracyExtension],
    outputs := [.infiniteDegeneracyExtension] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult,
    kind := .completePaperAssessment,
    dependsOn := [.powerLawPropagation, .exponentialPropagation,
      .spectralFiltering, .bosonicCorrectedClustering,
      .fermionicCorrelationDecay, .selfSimilarityStrengthening,
      .uOneModelUpgrade, .infiniteDegeneracyExtension],
    steps := [.recordPaperScope, .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [powerLawRoute, exponentialRoute, filteringRoute, bosonicRoute,
    fermionicRoute, selfSimilarityRoute, uOneRoute,
    infiniteDegeneracyRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Spectral gap and exponential decay of correlations (2006)"
    sources :=
      [originalPaper "complete arXiv v3 and published-paper text"
        "authors' primary paper, including the long-range Lieb-Robinson appendix"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    powerLawRoute.dependsOn = [] ∧
      exponentialRoute.dependsOn = [] ∧
      filteringRoute.dependsOn = [] ∧
      bosonicRoute.dependsOn =
        [.powerLawPropagation, .exponentialPropagation,
          .spectralFiltering] ∧
      fermionicRoute.dependsOn =
        [.powerLawPropagation, .exponentialPropagation,
          .spectralFiltering] ∧
      selfSimilarityRoute.dependsOn = [.bosonicCorrectedClustering] ∧
      uOneRoute.dependsOn = [.bosonicCorrectedClustering] ∧
      infiniteDegeneracyRoute.dependsOn =
        [.bosonicCorrectedClustering] ∧
      completeRoute.dependsOn =
        [.powerLawPropagation, .exponentialPropagation,
          .spectralFiltering, .bosonicCorrectedClustering,
          .fermionicCorrelationDecay, .selfSimilarityStrengthening,
          .uOneModelUpgrade, .infiniteDegeneracyExtension] := by
  native_decide

theorem propagation_and_filtering_source_contracts_are_independent_hypotheses :
    argument.stepRule? .statePowerLawSetup =
        some ([], .powerLawSetup) ∧
      argument.stepRule? .supplyPowerLawSupportChain =
        some ([], .powerLawSupportChain) ∧
      argument.stepRule? .supplyPowerLawCalculation =
        some ([], .powerLawCalculation) ∧
      argument.stepRule? .supplyPowerLawInterpretation =
        some ([], .powerLawInterpretation) ∧
      argument.stepRule? .stateExponentialSetup =
        some ([], .exponentialSetup) ∧
      argument.stepRule? .supplyExponentialSupportChain =
        some ([], .exponentialSupportChain) ∧
      argument.stepRule? .supplyExponentialCalculation =
        some ([], .exponentialCalculation) ∧
      argument.stepRule? .supplyPropagationInterpretation =
        some ([], .propagationInterpretation) ∧
      argument.stepRule? .stateFilteringSetup =
        some ([], .filteringSetup) ∧
      argument.stepRule? .supplySpectralDecomposition =
        some ([], .spectralDecomposition) ∧
      argument.stepRule? .supplyGaussianFilterLemma =
        some ([], .gaussianFilterLemma) ∧
      argument.stepRule? .supplyFilteringCalculation =
        some ([], .filteringCalculation) := by
  native_decide

theorem clustering_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateBosonicSetup =
        some ([], .bosonicSetup) ∧
      argument.stepRule? .supplyRealTimeIntegral =
        some ([], .realTimeIntegral) ∧
      argument.stepRule? .supplyDecayOptimization =
        some ([], .decayOptimization) ∧
      argument.stepRule? .stateFiniteVolumeSetup =
        some ([], .finiteVolumeSetup) ∧
      argument.stepRule? .supplyFiniteVolumeTransfer =
        some ([], .finiteVolumeTransfer) ∧
      argument.stepRule? .supplyBosonicCalculation =
        some ([], .bosonicCalculation) ∧
      argument.stepRule? .stateFermionicSetup =
        some ([], .fermionicSetup) ∧
      argument.stepRule? .supplyFermionicRealTimeIntegral =
        some ([], .fermionicRealTimeIntegral) ∧
      argument.stepRule? .supplyFermionicDecayOptimization =
        some ([], .fermionicDecayOptimization) ∧
      argument.stepRule? .supplyFermionicCalculation =
        some ([], .fermionicCalculation) ∧
      argument.stepRule? .supplyProjectionIdentity =
        some ([], .projectionIdentity) ∧
      argument.stepRule? .supplyFermionicBridge =
        some ([], .fermionicBridge) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSelfSimilaritySetup =
        some ([], .selfSimilaritySetup) ∧
      argument.stepRule? .supplySelfSimilarityMatrix =
        some ([], .selfSimilarityMatrix) ∧
      argument.stepRule? .supplySelfSimilarityBridge =
        some ([], .selfSimilarityBridge) ∧
      argument.stepRule? .stateUOneSetup =
        some ([], .uOneSetup) ∧
      argument.stepRule? .supplyImportedUOneDecay =
        some ([], .importedUOneDecay) ∧
      argument.stepRule? .supplyTranslationSelfSimilarity =
        some ([], .translationSelfSimilarity) ∧
      argument.stepRule? .supplyUOneUpgradeCalculation =
        some ([], .uOneUpgradeCalculation) ∧
      argument.stepRule? .stateInfiniteDegeneracySetup =
        some ([], .infiniteDegeneracySetup) ∧
      argument.stepRule? .supplyInfiniteDegeneracyMatrix =
        some ([], .infiniteDegeneracyMatrix) ∧
      argument.stepRule? .supplyInfiniteDegeneracyCalculation =
        some ([], .infiniteDegeneracyCalculation) ∧
      argument.stepRule? .recordPaperScope =
        some ([], .paperScope) := by
  native_decide

theorem propagation_filtering_and_transfer_results_apply_exact_inputs :
    argument.stepRule? .derivePowerLawPropagation =
        some ([.powerLawSetup, .powerLawSupportChain,
          .powerLawCalculation, .powerLawInterpretation],
          .powerLawPropagation) ∧
      argument.stepRule? .deriveExponentialPropagation =
        some ([.exponentialSetup, .exponentialSupportChain,
          .exponentialCalculation, .propagationInterpretation],
          .exponentialPropagation) ∧
      argument.stepRule? .deriveSpectralFiltering =
        some ([.filteringSetup, .spectralDecomposition,
          .gaussianFilterLemma, .filteringCalculation],
          .spectralFiltering) ∧
      argument.stepRule? .transferThermodynamicLimit =
        some ([.finiteVolumeSetup, .finiteVolumeTransfer],
          .thermodynamicTransfer) := by
  native_decide

theorem clustering_and_late_results_apply_exact_inputs :
    argument.stepRule? .deriveBosonicClustering =
        some ([.bosonicSetup, .realTimeIntegral, .decayOptimization,
          .thermodynamicTransfer, .bosonicCalculation],
          .bosonicClustering) ∧
      argument.stepRule? .deriveFermionicDecay =
        some ([.fermionicSetup, .fermionicRealTimeIntegral,
          .fermionicDecayOptimization, .fermionicCalculation,
          .projectionIdentity, .fermionicBridge],
          .fermionicDecay) ∧
      argument.stepRule? .deriveSelfSimilarityStrengthening =
        some ([.selfSimilaritySetup, .selfSimilarityMatrix,
          .selfSimilarityBridge], .selfSimilarityStrengthening) ∧
      argument.stepRule? .deriveUOneModelUpgrade =
        some ([.uOneSetup, .importedUOneDecay,
          .translationSelfSimilarity, .bosonicClustering,
          .uOneUpgradeCalculation], .uOneModelUpgrade) ∧
      argument.stepRule? .deriveInfiniteDegeneracyExtension =
        some ([.infiniteDegeneracySetup, .infiniteDegeneracyMatrix,
          .infiniteDegeneracyCalculation],
          .infiniteDegeneracyExtension) := by
  native_decide

theorem complete_result_applies_every_scoped_branch :
    argument.stepRule? .assembleCompleteResult =
      some ([.powerLawPropagation, .exponentialPropagation,
        .spectralFiltering, .bosonicClustering, .fermionicDecay,
        .selfSimilarityStrengthening, .uOneModelUpgrade,
        .infiniteDegeneracyExtension, .paperScope],
        .completeResult) := by
  native_decide

theorem power_law_propagation_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .powerLawPropagation .interpretiveInference := by
  decide

theorem exponential_propagation_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .exponentialPropagation .interpretiveInference := by
  decide

theorem bosonic_clustering_depends_on_thermodynamic_transfer :
    argument.ClaimReliesOnStep
      .bosonicClustering .transferThermodynamicLimit := by
  decide

theorem uone_upgrade_retains_imported_status :
    argument.ClaimReliesOnJustification
      .uOneModelUpgrade .importedResult := by
  decide

theorem infinite_degeneracy_extension_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .infiniteDegeneracyExtension .controlledApproximation := by
  decide

theorem complete_result_retains_imported_interpretive_and_controlled_scope :
    argument.ClaimReliesOnJustification
        .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation := by
  decide

end PhysicsLogic.Papers.HastingsKoma2006
