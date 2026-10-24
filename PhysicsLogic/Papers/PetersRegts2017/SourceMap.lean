import PhysicsLogic.Logic.Route

/-!
# Peters and Regts 2017 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in
`PhysicsLogic.Papers.PetersRegts2017`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PetersRegts2017

open PhysicsLogic.Logic

inductive Atom where
  | finiteHardCoreModelSetup
  | witnessVertexMembership
  | ratioIdentityCalculation
  | ratioIdentityResult
  | angularSmallActivitySetup
  | angularInvariantCalculation
  | angularFinalBoundCalculation
  | angularFinalCancellation
  | angularZeroFreeResult
  | thresholdRegimeSetup
  | regularTreeDynamicsCalculation
  | regularTreeDynamicsResult
  | parabolicBifurcationInput
  | boundaryZeroCalculation
  | thresholdOptimalityResult
  | coordinateSelectionCalculation
  | coordinateSelectionResult
  | uniformContractionCalculation
  | uniformContractionResult
  | complexDomainConstruction
  | complexDomainResult
  | weitzRatioCalculation
  | weitzRatioResult
  | emptyGraphBase
  | recurrenceDomainControl
  | partitionCancellation
  | vertexSubsetInductionStep
  | multivariateTubeNonzero
  | univariateDomainConstruction
  | sokalDomainResult
  | externalInterpolationBridge
  | polynomialTimeApproximation
  | multivariateCounterexampleCalculation
  | multivariateCounterexampleExclusionBridge
  | multivariateCounterexampleResult
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | modelSetup
  | vertexMembership
  | ratioCalculation
  | ratioResult
  | angularSetup
  | angularInvariant
  | angularFinalBound
  | angularFinal
  | angularResult
  | thresholdSetup
  | treeCalculation
  | treeResult
  | bifurcationInput
  | boundaryCalculation
  | optimalityResult
  | coordinateCalculation
  | coordinateResult
  | contractionCalculation
  | contractionResult
  | domainCalculation
  | domainResult
  | weitzCalculation
  | weitzResult
  | baseCalculation
  | recurrenceControl
  | cancellationCalculation
  | inductionStep
  | tubeResult
  | univariateConstruction
  | sokalResult
  | interpolationBridge
  | algorithmResult
  | counterexampleCalculation
  | counterexampleExclusionBridge
  | counterexampleResult
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateModelSetup
  | stateWitnessVertexMembership
  | supplyRatioCalculation
  | deriveRatioResult
  | stateAngularSetup
  | supplyAngularInvariant
  | supplyAngularFinalBound
  | supplyAngularFinal
  | deriveAngularResult
  | stateThresholdSetup
  | supplyTreeCalculation
  | deriveTreeResult
  | importBifurcationInput
  | supplyBoundaryCalculation
  | deriveOptimalityResult
  | supplyCoordinateCalculation
  | deriveCoordinateResult
  | supplyContractionCalculation
  | deriveContractionResult
  | supplyDomainConstruction
  | deriveDomainResult
  | supplyWeitzCalculation
  | deriveWeitzResult
  | supplyEmptyBase
  | supplyRecurrenceControl
  | supplyCancellationCalculation
  | supplyInductionStep
  | deriveTubeResult
  | supplyUnivariateConstruction
  | deriveSokalResult
  | importInterpolationBridge
  | deriveAlgorithmResult
  | supplyCounterexampleCalculation
  | supplyCounterexampleExclusionBridge
  | deriveCounterexampleResult
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | modelAndRatio
  | angularWarmup
  | regularTreeAndOptimality
  | explicitCoordinateContraction
  | complexInvariantDomain
  | finiteGraphInduction
  | univariateAndAlgorithmicConsequences
  | multivariateLimitationAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | hardCorePartitionAndOccupationRatio
  | elementaryAngularZeroFreeRegion
  | regularTreeComplexDynamics
  | doubleLogCoordinateContraction
  | complexInvariantRegion
  | vertexSubsetNonvanishingInduction
  | sokalDomainAndExternalInterpolation
  | multivariateCounterexampleAndScope
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Peters and G. Regts, On a conjecture of Sokal concerning roots of the independence polynomial, arXiv:1701.08049v1 (2017)"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .modelSetup .finiteHardCoreModelSetup .setupPremise
      [originalPaper "Introduction, Preliminaries, and Theorem 4.2"
        "select actual finite graph edges, bounded vertex degree, complex site activities, the sum over independent sets of occupied-vertex activity products, constant-activity specialization, and vertex-count induction complexity"],
    paperClaim .vertexMembership .witnessVertexMembership .setupPremise
      [originalPaper "Setup, equations (2.1)-(2.3)"
        "select the vertex at which the partition split and occupation ratio are evaluated"
        .normalizedStatement],
    paperClaim .ratioCalculation .ratioIdentityCalculation .intermediate
      [originalPaper "Setup, equations (2.1)-(2.3)"
        "split the partition function at one vertex, define the occupation ratio, and identify -1 as the cancellation value"
        .reconstructedStep],
    paperClaim .ratioResult .ratioIdentityResult .mainConclusion
      [originalPaper "Setup, equation (2.3)"
        "nonvanishing of the parent partition function is equivalent to the defined occupation ratio avoiding -1"],
    paperClaim .angularSetup .angularSmallActivitySetup .setupPremise
      [originalPaper "Theorem 2.1"
        "impose the multivariate magnitude and argument bounds"],
    paperClaim .angularInvariant .angularInvariantCalculation .intermediate
      [originalPaper "proof of Theorem 2.1"
        "inductively preserve the ratio magnitude bound and positive real part"
        .reconstructedStep],
    paperClaim .angularFinalBound .angularFinalBoundCalculation
      .setupPremise
      [originalPaper "proof of Theorem 2.1, final vertex"
        "retain the distinct degree-Delta final-angle estimate"
        .reconstructedStep],
    paperClaim .angularFinal .angularFinalCancellation .intermediate
      [originalPaper "proof of Theorem 2.1, final vertex"
        "use the distinct degree-Delta angle estimate to exclude ratio -1"
        .reconstructedStep],
    paperClaim .angularResult .angularZeroFreeResult .mainConclusion
      [originalPaper "Theorem 2.1"
        "obtain the elementary multivariate zero-free region"],
    paperClaim .thresholdSetup .thresholdRegimeSetup .setupPremise
      [originalPaper "Introduction, Theorem 1.1"
        "fix maximum degree at least three and a positive margin below the regular-tree uniqueness threshold"],
    paperClaim .treeCalculation .regularTreeDynamicsCalculation .intermediate
      [originalPaper "Regular trees, equation (2.4) and parameterization (2.5)"
        "identify tree occupation ratios with iteration of the rational map and its attracting fixed-point region"
        .reconstructedStep],
    paperClaim .treeResult .regularTreeDynamicsResult .mainConclusion
      [originalPaper "Proposition 2.1(i)"
        "the regular-tree partition functions do not vanish in the attracting fixed-point region"],
    paperClaim .bifurcationInput .parabolicBifurcationInput .setupPremise
      [originalPaper "Appendix, Theorem A.3"
        "import the parabolic-bifurcation reachability result"
        .normalizedStatement],
    paperClaim .boundaryCalculation .boundaryZeroCalculation .intermediate
      [originalPaper "Appendix, Lemma A.2 and Theorem A.3"
        "use maximality of the parameter region and bifurcation to make an iterate hit -1"
        .reconstructedStep],
    paperClaim .optimalityResult .thresholdOptimalityResult .mainConclusion
      [originalPaper "Proposition 1.2 and Proposition 2.1(ii)"
        "regular-tree zeros occur arbitrarily close to the threshold boundary"],
    paperClaim .coordinateCalculation .coordinateSelectionCalculation
      .intermediate
      [originalPaper "Section 3.1, Proposition 3.1"
        "choose the double-log coordinate and normalize the second derivative at the parabolic fixed point"
        .reconstructedStep],
    paperClaim .coordinateResult .coordinateSelectionResult .intermediate
      [originalPaper "Proposition 3.1 and Corollary 3.2"
        "obtain a coordinate adapted to the endpoint map"],
    paperClaim .contractionCalculation .uniformContractionCalculation
      .intermediate
      [originalPaper "Section 3.2, Lemmas 3.3-3.5 and Proposition 3.6"
        "control degree and activity dependence to prove a uniform derivative bound below threshold"
        .reconstructedStep],
    paperClaim .contractionResult .uniformContractionResult .mainConclusion
      [originalPaper "Proposition 3.6"
        "all conjugated recurrences of internal arity contract uniformly below threshold"],
    paperClaim .domainCalculation .complexDomainConstruction .intermediate
      [originalPaper "Lemma 4.1"
        "extend contraction to a complex tube and reduce unequal inputs through convexity of the exponential image"
        .reconstructedStep],
    paperClaim .domainResult .complexDomainResult .mainConclusion
      [originalPaper "Lemma 4.1"
        "construct a transformed invariant domain with a separate final-root cancellation exclusion"],
    paperClaim .weitzCalculation .weitzRatioCalculation .intermediate
      [originalPaper "Lemma 2.2"
        "telescope vertex-deleted subgraphs to obtain the general occupation-ratio recurrence"
        .reconstructedStep],
    paperClaim .weitzResult .weitzRatioResult .mainConclusion
      [originalPaper "Lemma 2.2"
        "represent graph occupation ratios by internal arity at most Delta-1 and a final root of degree at most Delta"],
    paperClaim .baseCalculation .emptyGraphBase .intermediate
      [originalPaper "proof of Theorem 4.2"
        "start the subset induction at the empty induced graph"
        .reconstructedStep],
    paperClaim .recurrenceControl .recurrenceDomainControl .intermediate
      [originalPaper "proof of Theorem 4.2"
        "transport invariant-domain control through the recursive occupation-ratio representation"
        .reconstructedStep],
    paperClaim .cancellationCalculation .partitionCancellation .intermediate
      [originalPaper "equation (2.3) and proof of Theorem 4.2"
        "combine nonzero recursive subpartitions with ratio exclusion to prevent parent cancellation"
        .reconstructedStep],
    paperClaim .inductionStep .vertexSubsetInductionStep .intermediate
      [originalPaper "proof of Theorem 4.2"
        "advance nonvanishing by induction over induced vertex subsets and then reserve a final vertex whose degree may be Delta"
        .reconstructedStep],
    paperClaim .tubeResult .multivariateTubeNonzero .mainConclusion
      [originalPaper "Theorem 4.2"
        "for every positive threshold margin, a coordinatewise complex tube is zero-free on all bounded-degree graphs"],
    paperClaim .univariateConstruction .univariateDomainConstruction
      .intermediate
      [originalPaper "proof of Theorem 1.1"
        "take a union over margins tending to zero to build one open univariate domain"
        .reconstructedStep],
    paperClaim .sokalResult .sokalDomainResult .mainConclusion
      [originalPaper "Theorem 1.1"
        "confirm the strong univariate Sokal conjecture up to the strict tree threshold"],
    paperClaim .interpolationBridge .externalInterpolationBridge .intermediate
      [originalPaper "Motivation and Concluding remarks"
        "invoke Patel-Regts interpolation results for bounded-degree graph polynomials"
        .normalizedStatement],
    paperClaim .algorithmResult .polynomialTimeApproximation .mainConclusion
      [originalPaper "Motivation and Concluding remarks"
        "obtain deterministic polynomial-time approximation for fixed positive activity below threshold"],
    paperClaim .counterexampleCalculation .multivariateCounterexampleCalculation
      .intermediate
      [originalPaper "Appendix, Proposition A.6"
        "use non-autonomous regular-tree dynamics and Julia-set reachability to hit -1"
        .reconstructedStep],
    paperClaim .counterexampleExclusionBridge
      .multivariateCounterexampleExclusionBridge .setupPremise
      [originalPaper "Appendix, Theorem A.5"
        "a product-domain counterexample excludes the literal multivariate zero-free claim"
        .normalizedStatement],
    paperClaim .counterexampleResult .multivariateCounterexampleResult
      .mainConclusion
      [originalPaper "Appendix, Theorem A.5"
        "the literal coordinatewise product version of the univariate domain theorem is false"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper "Introduction, Theorem 1.1, Proposition 1.2, and Appendix"
        "record the strict endpoint, finite-graph zero-free, and multivariate scopes"],
    paperClaim .scopeResult .scopeConclusion .mainConclusion
      [originalPaper "Introduction and Concluding remarks"
        "do not upgrade the result to thermodynamic analyticity, a phase-transition theorem, a converse correlation-decay theorem, or endpoint inclusion"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelSetup, premises := [], conclusion := .modelSetup,
      inference := .introduce, justification := .definition },
    { id := .stateWitnessVertexMembership, premises := [],
      conclusion := .vertexMembership, inference := .introduce,
      justification := .definition },
    { id := .supplyRatioCalculation, premises := [],
      conclusion := .ratioCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRatioResult,
      premises := [.modelSetup, .vertexMembership, .ratioCalculation],
      conclusion := .ratioResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAngularSetup, premises := [],
      conclusion := .angularSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAngularInvariant, premises := [],
      conclusion := .angularInvariant, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAngularFinalBound, premises := [],
      conclusion := .angularFinalBound, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAngularFinal, premises := [],
      conclusion := .angularFinal, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAngularResult,
      premises := [.modelSetup, .vertexMembership, .ratioCalculation,
        .angularSetup, .angularInvariant, .angularFinalBound,
        .angularFinal],
      conclusion := .angularResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateThresholdSetup, premises := [],
      conclusion := .thresholdSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTreeCalculation, premises := [],
      conclusion := .treeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTreeResult,
      premises := [.thresholdSetup, .treeCalculation],
      conclusion := .treeResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .importBifurcationInput, premises := [],
      conclusion := .bifurcationInput, inference := .transport,
      justification := .importedResult },
    { id := .supplyBoundaryCalculation, premises := [],
      conclusion := .boundaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOptimalityResult,
      premises := [.treeResult, .bifurcationInput, .boundaryCalculation],
      conclusion := .optimalityResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCoordinateCalculation, premises := [],
      conclusion := .coordinateCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCoordinateResult,
      premises := [.thresholdSetup, .coordinateCalculation],
      conclusion := .coordinateResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyContractionCalculation, premises := [],
      conclusion := .contractionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveContractionResult,
      premises := [.coordinateResult, .contractionCalculation],
      conclusion := .contractionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDomainConstruction, premises := [],
      conclusion := .domainCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDomainResult,
      premises := [.contractionResult, .domainCalculation],
      conclusion := .domainResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyWeitzCalculation, premises := [],
      conclusion := .weitzCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWeitzResult,
      premises := [.weitzCalculation],
      conclusion := .weitzResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyEmptyBase, premises := [],
      conclusion := .baseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyRecurrenceControl, premises := [],
      conclusion := .recurrenceControl, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCancellationCalculation, premises := [],
      conclusion := .cancellationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyInductionStep, premises := [],
      conclusion := .inductionStep, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveTubeResult,
      premises := [.ratioCalculation, .domainResult, .weitzResult,
        .baseCalculation, .recurrenceControl, .cancellationCalculation,
        .inductionStep],
      conclusion := .tubeResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyUnivariateConstruction, premises := [],
      conclusion := .univariateConstruction, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSokalResult,
      premises := [.tubeResult, .univariateConstruction],
      conclusion := .sokalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .importInterpolationBridge, premises := [],
      conclusion := .interpolationBridge, inference := .transport,
      justification := .importedResult },
    { id := .deriveAlgorithmResult,
      premises := [.sokalResult, .thresholdSetup, .interpolationBridge],
      conclusion := .algorithmResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCounterexampleCalculation, premises := [],
      conclusion := .counterexampleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyCounterexampleExclusionBridge, premises := [],
      conclusion := .counterexampleExclusionBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveCounterexampleResult,
      premises := [.sokalResult, .counterexampleCalculation,
        .counterexampleExclusionBridge],
      conclusion := .counterexampleResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveScopeResult, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateModelSetup =>
      [originalPaper "Introduction and Preliminaries"
        "define Z_G(lambda) as the sum over independent vertex sets of the product of their complex site activities" .reconstructedStep]
  | .stateWitnessVertexMembership =>
      [originalPaper "equations (2.1)-(2.3)"
        "select the vertex used in the ratio calculation"
        .reconstructedStep]
  | .supplyRatioCalculation =>
      [originalPaper "equations (2.1)-(2.3)"
        "calculate the partition split and ratio criterion"
        .reconstructedStep]
  | .deriveRatioResult =>
      [originalPaper "equation (2.3)" "record cancellation at ratio -1"
        .reconstructedStep]
  | .stateAngularSetup =>
      [originalPaper "Theorem 2.1" "state magnitude and argument bounds"
        .reconstructedStep]
  | .supplyAngularInvariant =>
      [originalPaper "proof of Theorem 2.1"
        "perform the internal subset induction" .reconstructedStep]
  | .supplyAngularFinalBound =>
      [originalPaper "proof of Theorem 2.1"
        "supply the distinct final-root angle estimate"
        .reconstructedStep]
  | .supplyAngularFinal =>
      [originalPaper "proof of Theorem 2.1"
        "perform the separate final-root angle estimate"
        .reconstructedStep]
  | .deriveAngularResult =>
      [originalPaper "Theorem 2.1" "conclude elementary zero-freeness"
        .reconstructedStep]
  | .stateThresholdSetup =>
      [originalPaper "Theorem 1.1" "select a margin below the tree threshold"
        .reconstructedStep]
  | .supplyTreeCalculation =>
      [originalPaper "Regular trees" "translate ratios into rational dynamics"
        .reconstructedStep]
  | .deriveTreeResult =>
      [originalPaper "Proposition 2.1(i)"
        "conclude regular-tree nonvanishing" .reconstructedStep]
  | .importBifurcationInput =>
      [originalPaper "Appendix, Theorem A.3"
        "use classical parabolic-bifurcation technology"
        .reconstructedStep]
  | .supplyBoundaryCalculation =>
      [originalPaper "Appendix" "make a nearby tree iterate hit -1"
        .reconstructedStep]
  | .deriveOptimalityResult =>
      [originalPaper "Proposition 1.2"
        "deduce optimality of the threshold boundary" .reconstructedStep]
  | .supplyCoordinateCalculation =>
      [originalPaper "Proposition 3.1"
        "select the double-log coordinate parameter" .reconstructedStep]
  | .deriveCoordinateResult =>
      [originalPaper "Corollary 3.2"
        "record endpoint derivative control" .reconstructedStep]
  | .supplyContractionCalculation =>
      [originalPaper "Lemmas 3.3-3.5 and Proposition 3.6"
        "control all internal degrees and activities" .reconstructedStep]
  | .deriveContractionResult =>
      [originalPaper "Proposition 3.6"
        "record uniform real contraction" .reconstructedStep]
  | .supplyDomainConstruction =>
      [originalPaper "Lemma 4.1"
        "extend to complex inputs and use convex reduction"
        .reconstructedStep]
  | .deriveDomainResult =>
      [originalPaper "Lemma 4.1"
        "collect internal invariance and final exclusion"
        .reconstructedStep]
  | .supplyWeitzCalculation =>
      [originalPaper "Lemma 2.2"
        "telescope vertex-deleted subgraphs" .reconstructedStep]
  | .deriveWeitzResult =>
      [originalPaper "Lemma 2.2"
        "record the general graph ratio recurrence" .reconstructedStep]
  | .supplyEmptyBase =>
      [originalPaper "proof of Theorem 4.2"
        "establish the empty induced-graph base" .reconstructedStep]
  | .supplyRecurrenceControl =>
      [originalPaper "proof of Theorem 4.2"
        "transport the invariant domain to graph ratios"
        .reconstructedStep]
  | .supplyCancellationCalculation =>
      [originalPaper "equation (2.3) and proof of Theorem 4.2"
        "exclude cancellation in the parent split" .reconstructedStep]
  | .supplyInductionStep =>
      [originalPaper "proof of Theorem 4.2"
        "advance the vertex-subset induction using graph-indexed tube assignments and the vertex-count measure"
        .reconstructedStep]
  | .deriveTubeResult =>
      [originalPaper "Theorem 4.2"
        "complete multivariate tube nonvanishing" .reconstructedStep]
  | .supplyUnivariateConstruction =>
      [originalPaper "proof of Theorem 1.1"
        "take the union over shrinking margins" .reconstructedStep]
  | .deriveSokalResult =>
      [originalPaper "Theorem 1.1"
        "obtain the univariate zero-free domain" .reconstructedStep]
  | .importInterpolationBridge =>
      [originalPaper "Motivation and Concluding remarks"
        "invoke Patel-Regts interpolation" .reconstructedStep]
  | .deriveAlgorithmResult =>
      [originalPaper "Concluding remarks"
        "deduce deterministic polynomial-time approximation"
        .reconstructedStep]
  | .supplyCounterexampleCalculation =>
      [originalPaper "Appendix, Proposition A.6"
        "construct a non-autonomous tree recurrence hitting -1"
        .reconstructedStep]
  | .supplyCounterexampleExclusionBridge =>
      [originalPaper "Appendix, Theorem A.5"
        "state why the counterexample refutes the literal product domain"
        .reconstructedStep]
  | .deriveCounterexampleResult =>
      [originalPaper "Appendix, Theorem A.5"
        "refute the literal product-domain statement" .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper "Introduction and Appendix" "state exact result scope"
        .reconstructedStep]
  | .deriveScopeResult =>
      [originalPaper "Introduction and Concluding remarks"
        "retain endpoint, phase, and converse distinctions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def modelAndRatioRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelAndRatio, kind := .hardCorePartitionAndOccupationRatio,
    dependsOn := [],
    steps := [.stateModelSetup, .stateWitnessVertexMembership,
      .supplyRatioCalculation,
      .deriveRatioResult],
    outputs := [.modelSetup, .vertexMembership, .ratioCalculation,
      .ratioResult] }

def angularWarmupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angularWarmup, kind := .elementaryAngularZeroFreeRegion,
    dependsOn := [.modelAndRatio],
    steps := [.stateAngularSetup, .supplyAngularInvariant,
      .supplyAngularFinalBound, .supplyAngularFinal,
      .deriveAngularResult],
    outputs := [.angularResult] }

def regularTreeAndOptimalityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regularTreeAndOptimality, kind := .regularTreeComplexDynamics,
    dependsOn := [],
    steps := [.stateThresholdSetup, .supplyTreeCalculation,
      .deriveTreeResult, .importBifurcationInput,
      .supplyBoundaryCalculation, .deriveOptimalityResult],
    outputs := [.thresholdSetup, .treeResult, .optimalityResult] }

def explicitCoordinateContractionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .explicitCoordinateContraction,
    kind := .doubleLogCoordinateContraction,
    dependsOn := [.regularTreeAndOptimality],
    steps := [.supplyCoordinateCalculation, .deriveCoordinateResult,
      .supplyContractionCalculation, .deriveContractionResult],
    outputs := [.coordinateResult, .contractionResult] }

def complexInvariantDomainRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .complexInvariantDomain, kind := .complexInvariantRegion,
    dependsOn := [.explicitCoordinateContraction],
    steps := [.supplyDomainConstruction, .deriveDomainResult],
    outputs := [.domainResult] }

def finiteGraphInductionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteGraphInduction,
    kind := .vertexSubsetNonvanishingInduction,
    dependsOn := [.modelAndRatio, .complexInvariantDomain],
    steps := [.supplyWeitzCalculation, .deriveWeitzResult,
      .supplyEmptyBase, .supplyRecurrenceControl,
      .supplyCancellationCalculation, .supplyInductionStep,
      .deriveTubeResult],
    outputs := [.weitzResult, .tubeResult] }

def univariateAndAlgorithmicConsequencesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .univariateAndAlgorithmicConsequences,
    kind := .sokalDomainAndExternalInterpolation,
    dependsOn := [.finiteGraphInduction],
    steps := [.supplyUnivariateConstruction, .deriveSokalResult,
      .importInterpolationBridge, .deriveAlgorithmResult],
    outputs := [.sokalResult, .algorithmResult] }

def multivariateLimitationAndScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .multivariateLimitationAndScope,
    kind := .multivariateCounterexampleAndScope,
    dependsOn := [.univariateAndAlgorithmicConsequences],
    steps := [.supplyCounterexampleCalculation,
      .supplyCounterexampleExclusionBridge, .deriveCounterexampleResult,
      .stateScopeAssessment,
      .deriveScopeResult],
    outputs := [.counterexampleResult, .scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [modelAndRatioRoute, angularWarmupRoute, regularTreeAndOptimalityRoute,
    explicitCoordinateContractionRoute, complexInvariantDomainRoute,
    finiteGraphInductionRoute, univariateAndAlgorithmicConsequencesRoute,
    multivariateLimitationAndScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Peters and Regts' hard-core occupation-ratio route to a zero-free Sokal domain"
    sources :=
      [originalPaper "complete original v1 submission"
        "author TeX and stable PDF" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .sokalResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    modelAndRatioRoute.dependsOn = [] ∧
      angularWarmupRoute.dependsOn = [.modelAndRatio] ∧
      regularTreeAndOptimalityRoute.dependsOn = [] ∧
      explicitCoordinateContractionRoute.dependsOn =
        [.regularTreeAndOptimality] ∧
      complexInvariantDomainRoute.dependsOn =
        [.explicitCoordinateContraction] ∧
      finiteGraphInductionRoute.dependsOn =
        [.modelAndRatio, .complexInvariantDomain] ∧
      univariateAndAlgorithmicConsequencesRoute.dependsOn =
        [.finiteGraphInduction] ∧
      multivariateLimitationAndScopeRoute.dependsOn =
        [.univariateAndAlgorithmicConsequences] := by
  native_decide

theorem model_and_angular_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateModelSetup =
        some ([], .modelSetup) ∧
      argument.stepRule? .stateWitnessVertexMembership =
        some ([], .vertexMembership) ∧
      argument.stepRule? .supplyRatioCalculation =
        some ([], .ratioCalculation) ∧
      argument.stepRule? .stateAngularSetup =
        some ([], .angularSetup) ∧
      argument.stepRule? .supplyAngularInvariant =
        some ([], .angularInvariant) ∧
      argument.stepRule? .supplyAngularFinalBound =
        some ([], .angularFinalBound) ∧
      argument.stepRule? .supplyAngularFinal =
        some ([], .angularFinal) := by
  native_decide

theorem tree_coordinate_and_domain_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateThresholdSetup =
        some ([], .thresholdSetup) ∧
      argument.stepRule? .supplyTreeCalculation =
        some ([], .treeCalculation) ∧
      argument.stepRule? .importBifurcationInput =
        some ([], .bifurcationInput) ∧
      argument.stepRule? .supplyBoundaryCalculation =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .supplyCoordinateCalculation =
        some ([], .coordinateCalculation) ∧
      argument.stepRule? .supplyContractionCalculation =
        some ([], .contractionCalculation) ∧
      argument.stepRule? .supplyDomainConstruction =
        some ([], .domainCalculation) := by
  native_decide

theorem finite_induction_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyWeitzCalculation =
        some ([], .weitzCalculation) ∧
      argument.stepRule? .supplyEmptyBase =
        some ([], .baseCalculation) ∧
      argument.stepRule? .supplyRecurrenceControl =
        some ([], .recurrenceControl) ∧
      argument.stepRule? .supplyCancellationCalculation =
        some ([], .cancellationCalculation) ∧
      argument.stepRule? .supplyInductionStep =
        some ([], .inductionStep) := by
  native_decide

theorem univariate_and_limitation_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyUnivariateConstruction =
        some ([], .univariateConstruction) ∧
      argument.stepRule? .importInterpolationBridge =
        some ([], .interpolationBridge) ∧
      argument.stepRule? .supplyCounterexampleCalculation =
        some ([], .counterexampleCalculation) ∧
      argument.stepRule? .supplyCounterexampleExclusionBridge =
        some ([], .counterexampleExclusionBridge) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveRatioResult =
        some ([.modelSetup, .vertexMembership, .ratioCalculation],
          .ratioResult) ∧
      argument.stepRule? .deriveAngularResult =
        some ([.modelSetup, .vertexMembership, .ratioCalculation,
          .angularSetup, .angularInvariant, .angularFinalBound,
          .angularFinal], .angularResult) ∧
      argument.stepRule? .deriveTreeResult =
        some ([.thresholdSetup, .treeCalculation], .treeResult) ∧
      argument.stepRule? .deriveOptimalityResult =
        some ([.treeResult, .bifurcationInput, .boundaryCalculation],
          .optimalityResult) ∧
      argument.stepRule? .deriveCoordinateResult =
        some ([.thresholdSetup, .coordinateCalculation],
          .coordinateResult) ∧
      argument.stepRule? .deriveContractionResult =
        some ([.coordinateResult, .contractionCalculation],
          .contractionResult) ∧
      argument.stepRule? .deriveDomainResult =
        some ([.contractionResult, .domainCalculation],
          .domainResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveWeitzResult =
        some ([.weitzCalculation], .weitzResult) ∧
      argument.stepRule? .deriveTubeResult =
        some ([.ratioCalculation, .domainResult, .weitzResult,
          .baseCalculation, .recurrenceControl, .cancellationCalculation,
          .inductionStep], .tubeResult) ∧
      argument.stepRule? .deriveSokalResult =
        some ([.tubeResult, .univariateConstruction], .sokalResult) ∧
      argument.stepRule? .deriveAlgorithmResult =
        some ([.sokalResult, .thresholdSetup, .interpolationBridge],
          .algorithmResult) ∧
      argument.stepRule? .deriveCounterexampleResult =
        some ([.sokalResult, .counterexampleCalculation,
          .counterexampleExclusionBridge], .counterexampleResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem optimality_result_retains_imported_bifurcation_input :
    argument.ClaimReliesOnJustification
      .optimalityResult .importedResult := by decide

theorem algorithmic_result_retains_external_interpolation_technology :
    argument.ClaimReliesOnJustification
      .algorithmResult .importedResult := by decide

end PhysicsLogic.Papers.PetersRegts2017
