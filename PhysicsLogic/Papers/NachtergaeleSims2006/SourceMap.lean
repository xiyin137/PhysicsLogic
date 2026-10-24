import PhysicsLogic.Logic.Route

/-!
# Nachtergaele-Sims 2006 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.NachtergaeleSims2006`. The graph records no physical
premise or conclusion by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NachtergaeleSims2006

open PhysicsLogic.Logic

inductive Atom where
  | dynamicsSetup
  | dynamicsConstruction
  | dynamicsResult
  | localCommutatorSetup
  | commutatorIdentity
  | matrixUnitCalculation
  | integralInequality
  | positiveIteration
  | explicitConeCalculation
  | coneInterpretation
  | coneScope
  | finiteVelocityCone
  | complexTimeSetup
  | complexTimeSubstitution
  | complexTimeOpenBound
  | complexTimeAssessment
  | gappedRepresentationSetup
  | analyticApproximation
  | cauchyContour
  | spectralGapEstimate
  | gaussianSplit
  | commutatorIntegral
  | correlationOptimization
  | exponentialClustering
  | nondegenerateSetup
  | connectedCorrelationInterpretation
  | connectedClustering
  | finiteVolumeLimitSetup
  | finiteVolumeTransfer
  | finiteVolumeLimitResult
  | directInfiniteSetup
  | directInfiniteCalculation
  | directInfiniteResult
  | quasiDegenerateSetup
  | quasiDegenerateCalculation
  | quasiDegenerateScope
  | quasiDegenerateAssessment
  | fermionicSetup
  | sourceEvenParity
  | targetEvenParity
  | fermionicParityCalculation
  | fermionicExtension
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | dynamicsSetup
  | dynamicsConstruction
  | dynamicsResult
  | localCommutatorSetup
  | commutatorIdentity
  | matrixUnitCalculation
  | integralInequality
  | positiveIteration
  | explicitConeCalculation
  | coneInterpretation
  | coneScope
  | finiteVelocityCone
  | complexTimeSetup
  | complexTimeSubstitution
  | complexTimeOpenBound
  | complexTimeAssessment
  | gappedRepresentationSetup
  | analyticApproximation
  | cauchyContour
  | spectralGapEstimate
  | gaussianSplit
  | commutatorIntegral
  | correlationOptimization
  | exponentialClustering
  | nondegenerateSetup
  | connectedCorrelationInterpretation
  | connectedClustering
  | finiteVolumeLimitSetup
  | finiteVolumeTransfer
  | finiteVolumeLimitResult
  | directInfiniteSetup
  | directInfiniteCalculation
  | directInfiniteResult
  | quasiDegenerateSetup
  | quasiDegenerateCalculation
  | quasiDegenerateScope
  | quasiDegenerateAssessment
  | fermionicSetup
  | sourceEvenParity
  | targetEvenParity
  | fermionicParityCalculation
  | fermionicExtension
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateDynamicsSetup
  | supplyDynamicsConstruction
  | deriveDynamicsResult
  | stateLocalCommutatorSetup
  | supplyCommutatorIdentity
  | supplyMatrixUnitCalculation
  | supplyIntegralInequality
  | supplyPositiveIteration
  | supplyExplicitConeCalculation
  | supplyConeInterpretation
  | supplyConeScope
  | deriveFiniteVelocityCone
  | stateComplexTimeSetup
  | supplyComplexTimeSubstitution
  | supplyComplexTimeOpenBound
  | deriveComplexTimeAssessment
  | stateGappedRepresentationSetup
  | supplyAnalyticApproximation
  | supplyCauchyContour
  | supplySpectralGapEstimate
  | supplyGaussianSplit
  | supplyCommutatorIntegral
  | supplyCorrelationOptimization
  | deriveExponentialClustering
  | stateNondegenerateSetup
  | supplyConnectedCorrelationInterpretation
  | deriveConnectedClustering
  | stateFiniteVolumeLimitSetup
  | supplyFiniteVolumeTransfer
  | deriveFiniteVolumeLimitResult
  | stateDirectInfiniteSetup
  | supplyDirectInfiniteCalculation
  | deriveDirectInfiniteResult
  | stateQuasiDegenerateSetup
  | supplyQuasiDegenerateCalculation
  | supplyQuasiDegenerateScope
  | deriveQuasiDegenerateAssessment
  | stateFermionicSetup
  | stateSourceEvenParity
  | stateTargetEvenParity
  | supplyFermionicParityCalculation
  | deriveFermionicExtension
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | quantumDynamics
  | finiteVelocityCommutatorCone
  | complexTimeAssessment
  | exponentialClustering
  | connectedEqualTimeClustering
  | finiteVolumeThermodynamicLimit
  | directInfiniteSystem
  | quasiDegenerateExtension
  | fermionicParityExtension
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | importedDynamicsConstruction
  | metricSpaceCommutatorIteration
  | unresolvedComplexTimeExtension
  | spectralGapContourClustering
  | nondegenerateConnectedCorrelation
  | uniformFiniteVolumeTransfer
  | directInfiniteVolumeAnalysis
  | qualifiedQuasiDegenerateExtension
  | fermionicParityGeneralization
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "B. Nachtergaele and R. Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, published in Commun. Math. Phys. 265 (2006), 119-130"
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
    paperClaim .dynamicsSetup .dynamicsSetup .setupPremise
      [paperPage "2-3" "103-157"
        "define full local matrix algebras on a metric vertex set, the Hamiltonian interaction sum, quasi-local completion, and the supremum of incident interaction norms with cardinality, dimension, and diameter weights"],
    paperClaim .dynamicsConstruction .dynamicsConstruction .intermediate
      [paperPage "3" "131-143"
        "invoke standard infinite-volume techniques for convergence to strongly continuous automorphisms"
        .reconstructedStep],
    paperClaim .dynamicsResult .dynamicsResult .intermediate
      [paperPage "2-3" "103-157"
        "obtain the selected finite- and infinite-volume dynamics"],

    paperClaim .localCommutatorSetup .localCommutatorSetup .setupPremise
      [paperPage "3-4" "159-177"
        "select genuinely disjoint metric-separated local observables, their actual unequal-time operator commutator, and its zero initial value"],
    paperClaim .commutatorIdentity .commutatorIdentity .intermediate
      [paperPage "5" "322-329"
        "apply the fundamental theorem of calculus to the commutator"
        .reconstructedStep],
    paperClaim .matrixUnitCalculation .matrixUnitCalculation .intermediate
      [paperPage "5-6" "331-360"
        "expand local interaction commutators in matrix units and bound product commutators"
        .reconstructedStep],
    paperClaim .integralInequality .integralInequality .intermediate
      [paperPage "6" "360-375"
        "derive the integral inequality for the normalized commutator"
        .reconstructedStep],
    paperClaim .positiveIteration .positiveIteration .intermediate
      [paperPage "6-7" "377-431"
        "iterate the nonnegative kernel and resum it using the weighted interaction norm"
        .reconstructedStep],
    paperClaim .explicitConeCalculation .explicitConeCalculation
      .intermediate
      [paperPage "3-4, 7" "179-223, 432-438"
        "derive the general bound and retain the printed one-site-source strict-support and separated-support exponential commutator formulas with their coefficients"
        .reconstructedStep],
    paperClaim .coneInterpretation .coneInterpretation .intermediate
      [paperPage "1-2, 4" "69-100, 203-223"
        "interpret exponential exterior-cone suppression as finite propagation speed up to exponentially small corrections"],
    paperClaim .coneScope .coneScope .intermediate
      [paperPage "4" "196-235"
        "withhold exact locality, useful overlapping-support improvement, long-time decay, and a good complex-time initial bound"],
    paperClaim .finiteVelocityCone .finiteVelocityCone .mainConclusion
      [paperPage "1, 3-7" "45-49, 159-223, 316-438"
        "establish the state-independent finite-velocity cone while retaining the printed local-observable bounds and velocity readout"],

    paperClaim .complexTimeSetup .complexTimeSetup .setupPremise
      [paperPage "4" "225-229"
        "restrict to local observables analytic in a complex-time disk"],
    paperClaim .complexTimeSubstitution .complexTimeSubstitution .intermediate
      [paperPage "4" "225-233"
        "substitute an imaginary-time translated observable into the real-time theorem"
        .reconstructedStep],
    paperClaim .complexTimeOpenBound .complexTimeOpenBound .intermediate
      [paperPage "4" "234-235"
        "leave good bounds on the initial complex-time commutator as an open question"],
    paperClaim .complexTimeAssessment .complexTimeAssessment .mainConclusion
      [paperPage "4" "225-235"
        "retain the complex-time extension only as a qualified assessment"],

    paperClaim .gappedRepresentationSetup .gappedRepresentationSetup
      .setupPremise
      [paperPage "4-5" "237-286"
        "choose a dynamical representation, zero-energy ground vector, ground projection, nonzero spectral gap, and target projection condition"],
    paperClaim .analyticApproximation .analyticApproximation .intermediate
      [paperPage "7" "440-459"
        "approximate the local target by entire analytic elements"
        .reconstructedStep],
    paperClaim .cauchyContour .cauchyContour .intermediate
      [paperPage "7-8" "461-494"
        "use a Cauchy contour and the gap to reduce the imaginary-time correlation to a real-time integral"
        .reconstructedStep],
    paperClaim .spectralGapEstimate .spectralGapEstimate .intermediate
      [paperPage "8" "523-554"
        "apply the spectral theorem and gap to the first Gaussian term"
        .reconstructedStep],
    paperClaim .gaussianSplit .gaussianSplit .intermediate
      [paperPage "8" "496-518"
        "split the integral into spectral, commutator, and Gaussian-penalty terms"
        .reconstructedStep],
    paperClaim .commutatorIntegral .commutatorIntegral .intermediate
      [paperPage "8-9" "557-581"
        "apply the Lieb-Robinson bound to the short-real-time commutator contribution"
        .reconstructedStep],
    paperClaim .correlationOptimization .correlationOptimization
      .intermediate
      [paperPage "9-10" "585-647"
        "bound the penalty term, choose Gaussian parameters, and retain the printed mu formula, prefactor, validity window, and imaginary-time decay inequality"
        .reconstructedStep],
    paperClaim .exponentialClustering .exponentialClustering
      .mainConclusion
      [paperPage "1, 4-10" "45-49, 237-312, 440-647"
        "prove that a nonzero spectral gap implies exponential clustering while retaining the explicit decay formula"],

    paperClaim .nondegenerateSetup .nondegenerateSetup .setupPremise
      [paperPage "5" "294-297"
        "specialize to a nondegenerate ground state"],
    paperClaim .connectedCorrelationInterpretation
      .connectedCorrelationInterpretation .intermediate
      [paperPage "5" "294-302"
        "rewrite the projection condition as subtraction of one-point functions and retain the printed zero-time connected formula"],
    paperClaim .connectedClustering .connectedClustering .mainConclusion
      [paperPage "5" "294-302"
        "derive exponential decay of the equal-time connected correlation with its explicit zero-time formula"],

    paperClaim .finiteVolumeLimitSetup .finiteVolumeLimitSetup .setupPremise
      [paperPage "11" "724-735"
        "require unique weak-star-convergent finite-volume ground states, a uniform gap, and uniform estimates"],
    paperClaim .finiteVolumeTransfer .finiteVolumeTransfer .intermediate
      [paperPage "11" "726-735"
        "carry uniform finite-volume estimates to thermodynamic-limit states"
        .reconstructedStep],
    paperClaim .finiteVolumeLimitResult .finiteVolumeLimitResult
      .mainConclusion
      [paperPage "11" "724-735"
        "establish the finite-volume route to thermodynamic-limit clustering"],

    paperClaim .directInfiniteSetup .directInfiniteSetup .setupPremise
      [paperPage "11" "737-739"
        "work directly in the infinite system with an independently established spectral gap"],
    paperClaim .directInfiniteCalculation .directInfiniteCalculation
      .intermediate
      [paperPage "11" "737-739"
        "apply the clustering theorem directly in the infinite representation"
        .reconstructedStep],
    paperClaim .directInfiniteResult .directInfiniteResult .mainConclusion
      [paperPage "11" "737-739"
        "establish the direct infinite-system route"],

    paperClaim .quasiDegenerateSetup .quasiDegenerateSetup .setupPremise
      [paperPage "11" "741-746"
        "select a quasi-degenerate ground sector separated from excitations by a nonzero gap"],
    paperClaim .quasiDegenerateCalculation .quasiDegenerateCalculation
      .intermediate
      [paperPage "11" "741-746"
        "state the clustering generalization conditional on the enlarged ground-sector projection condition"
        .reconstructedStep],
    paperClaim .quasiDegenerateScope .quasiDegenerateScope .intermediate
      [paperPage "11" "741-746"
        "warn that the enlarged projection condition may be difficult to verify"],
    paperClaim .quasiDegenerateAssessment .quasiDegenerateAssessment
      .mainConclusion
      [paperPage "11" "741-746"
        "retain the quasi-degenerate extension as qualified and conditional"],

    paperClaim .fermionicSetup .fermionicSetup .setupPremise
      [paperPage "11" "748-752"
        "select a fermionic system with an even interaction"],
    paperClaim .sourceEvenParity .sourceEvenParity .setupPremise
      [paperPage "11" "748-752"
        "select the even-parity source observable for the commutator branch"],
    paperClaim .targetEvenParity .targetEvenParity .setupPremise
      [paperPage "11" "748-752"
        "select the even-parity target observable for the commutator branch"],
    paperClaim .fermionicParityCalculation .fermionicParityCalculation
      .intermediate
      [paperPage "11" "748-752"
        "preserve the commutator bound for even observables and replace it by an anticommutator bound for two odd observables"
        .reconstructedStep],
    paperClaim .fermionicExtension .fermionicExtension .mainConclusion
      [paperPage "11" "748-752"
        "establish the parity-scoped fermionic generalization"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [paperPage "1-11" "45-752"
        "assemble dynamics, finite velocity, clustering, limits, and qualified generalizations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDynamicsSetup, premises := [],
      conclusion := .dynamicsSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyDynamicsConstruction, premises := [],
      conclusion := .dynamicsConstruction, inference := .transport,
      justification := .importedResult },
    { id := .deriveDynamicsResult,
      premises := [.dynamicsSetup, .dynamicsConstruction],
      conclusion := .dynamicsResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateLocalCommutatorSetup, premises := [],
      conclusion := .localCommutatorSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyCommutatorIdentity, premises := [],
      conclusion := .commutatorIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyMatrixUnitCalculation, premises := [],
      conclusion := .matrixUnitCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .supplyIntegralInequality, premises := [],
      conclusion := .integralInequality, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPositiveIteration, premises := [],
      conclusion := .positiveIteration, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyExplicitConeCalculation, premises := [],
      conclusion := .explicitConeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyConeInterpretation, premises := [],
      conclusion := .coneInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyConeScope, premises := [],
      conclusion := .coneScope, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveFiniteVelocityCone,
      premises := [.localCommutatorSetup, .commutatorIdentity,
        .matrixUnitCalculation, .integralInequality, .positiveIteration,
        .explicitConeCalculation, .coneInterpretation, .coneScope],
      conclusion := .finiteVelocityCone,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateComplexTimeSetup, premises := [],
      conclusion := .complexTimeSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyComplexTimeSubstitution, premises := [],
      conclusion := .complexTimeSubstitution, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyComplexTimeOpenBound, premises := [],
      conclusion := .complexTimeOpenBound, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveComplexTimeAssessment,
      premises := [.complexTimeSetup, .complexTimeSubstitution,
        .complexTimeOpenBound],
      conclusion := .complexTimeAssessment,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateGappedRepresentationSetup, premises := [],
      conclusion := .gappedRepresentationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAnalyticApproximation, premises := [],
      conclusion := .analyticApproximation, inference := .approximation,
      justification := .importedResult },
    { id := .supplyCauchyContour, premises := [],
      conclusion := .cauchyContour, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySpectralGapEstimate, premises := [],
      conclusion := .spectralGapEstimate, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyGaussianSplit, premises := [],
      conclusion := .gaussianSplit, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyCommutatorIntegral, premises := [],
      conclusion := .commutatorIntegral, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyCorrelationOptimization, premises := [],
      conclusion := .correlationOptimization, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExponentialClustering,
      premises := [.gappedRepresentationSetup, .analyticApproximation,
        .cauchyContour, .spectralGapEstimate, .gaussianSplit,
        .commutatorIntegral, .correlationOptimization],
      conclusion := .exponentialClustering,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateNondegenerateSetup, premises := [],
      conclusion := .nondegenerateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConnectedCorrelationInterpretation, premises := [],
      conclusion := .connectedCorrelationInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveConnectedClustering,
      premises := [.nondegenerateSetup, .connectedCorrelationInterpretation],
      conclusion := .connectedClustering,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateFiniteVolumeLimitSetup, premises := [],
      conclusion := .finiteVolumeLimitSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFiniteVolumeTransfer, premises := [],
      conclusion := .finiteVolumeTransfer, inference := .transport,
      justification := .paperDerivation },
    { id := .deriveFiniteVolumeLimitResult,
      premises := [.finiteVolumeLimitSetup, .finiteVolumeTransfer],
      conclusion := .finiteVolumeLimitResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateDirectInfiniteSetup, premises := [],
      conclusion := .directInfiniteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDirectInfiniteCalculation, premises := [],
      conclusion := .directInfiniteCalculation, inference := .transport,
      justification := .paperDerivation },
    { id := .deriveDirectInfiniteResult,
      premises := [.directInfiniteSetup, .directInfiniteCalculation],
      conclusion := .directInfiniteResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateQuasiDegenerateSetup, premises := [],
      conclusion := .quasiDegenerateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyQuasiDegenerateCalculation, premises := [],
      conclusion := .quasiDegenerateCalculation,
      inference := .deformation,
      justification := .controlledApproximation },
    { id := .supplyQuasiDegenerateScope, premises := [],
      conclusion := .quasiDegenerateScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveQuasiDegenerateAssessment,
      premises := [.quasiDegenerateSetup, .quasiDegenerateCalculation,
        .quasiDegenerateScope],
      conclusion := .quasiDegenerateAssessment,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateFermionicSetup, premises := [],
      conclusion := .fermionicSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSourceEvenParity, premises := [],
      conclusion := .sourceEvenParity, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateTargetEvenParity, premises := [],
      conclusion := .targetEvenParity, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFermionicParityCalculation, premises := [],
      conclusion := .fermionicParityCalculation,
      inference := .deformation, justification := .paperDerivation },
    { id := .deriveFermionicExtension,
      premises := [.fermionicSetup, .sourceEvenParity,
        .targetEvenParity, .fermionicParityCalculation],
      conclusion := .fermionicExtension,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.dynamicsResult, .finiteVelocityCone,
        .complexTimeAssessment, .exponentialClustering,
        .connectedClustering, .finiteVolumeLimitResult,
        .directInfiniteResult, .quasiDegenerateAssessment,
        .fermionicExtension],
      conclusion := .completeResult,
      inference := .logicalComposition, justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateDynamicsSetup =>
      [paperPage "2-3" "103-157" "state the metric quantum-system setup"]
  | .supplyDynamicsConstruction =>
      [paperPage "3" "131-143" "import the infinite-volume dynamics construction"
        .reconstructedStep]
  | .deriveDynamicsResult =>
      [paperPage "2-3" "103-157" "assemble the dynamics output"
        .reconstructedStep]
  | .stateLocalCommutatorSetup =>
      [paperPage "3-4" "159-177" "state the separated local commutator problem"]
  | .supplyCommutatorIdentity =>
      [paperPage "5" "322-329" "derive the commutator identity"
        .reconstructedStep]
  | .supplyMatrixUnitCalculation =>
      [paperPage "5-6" "331-360" "perform the matrix-unit reduction"
        .reconstructedStep]
  | .supplyIntegralInequality =>
      [paperPage "6" "360-375" "derive the integral inequality"
        .reconstructedStep]
  | .supplyPositiveIteration =>
      [paperPage "6-7" "377-431" "iterate and resum the positive kernel"
        .reconstructedStep]
  | .supplyExplicitConeCalculation =>
      [paperPage "3-4, 7" "179-223, 432-438" "derive the explicit cone bound"
        .reconstructedStep]
  | .supplyConeInterpretation =>
      [paperPage "1-2" "69-100" "interpret the bound as finite propagation speed"]
  | .supplyConeScope =>
      [paperPage "4" "196-235" "record the non-exact and long-time scope"]
  | .deriveFiniteVelocityCone =>
      [paperPage "1, 3-7" "45-49, 159-223, 316-438"
        "assemble the finite-velocity result" .reconstructedStep]
  | .stateComplexTimeSetup =>
      [paperPage "4" "225-229" "state the analytic complex-time setup"]
  | .supplyComplexTimeSubstitution =>
      [paperPage "4" "225-233" "substitute the imaginary-time observable"
        .reconstructedStep]
  | .supplyComplexTimeOpenBound =>
      [paperPage "4" "234-235" "record the missing initial estimate"]
  | .deriveComplexTimeAssessment =>
      [paperPage "4" "225-235" "assemble the qualified complex-time result"]
  | .stateGappedRepresentationSetup =>
      [paperPage "4-5" "237-286" "state the gapped representation setup"]
  | .supplyAnalyticApproximation =>
      [paperPage "7" "440-459" "import entire analytic approximants"
        .reconstructedStep]
  | .supplyCauchyContour =>
      [paperPage "7-8" "461-494" "reduce to the real-time contour integral"
        .reconstructedStep]
  | .supplySpectralGapEstimate =>
      [paperPage "8" "523-554" "bound the first spectral contribution"
        .reconstructedStep]
  | .supplyGaussianSplit =>
      [paperPage "8" "496-518" "split the Gaussian-regularized integral"
        .reconstructedStep]
  | .supplyCommutatorIntegral =>
      [paperPage "8-9" "557-581" "control the commutator contribution"
        .reconstructedStep]
  | .supplyCorrelationOptimization =>
      [paperPage "9-10" "585-647" "optimize parameters and obtain the decay rate"
        .reconstructedStep]
  | .deriveExponentialClustering =>
      [paperPage "4-10" "237-312, 440-647" "derive exponential clustering"]
  | .stateNondegenerateSetup =>
      [paperPage "5" "294-297" "state nondegeneracy"]
  | .supplyConnectedCorrelationInterpretation =>
      [paperPage "5" "294-302" "identify the connected correlator"]
  | .deriveConnectedClustering =>
      [paperPage "5" "294-302" "derive the equal-time connected bound"]
  | .stateFiniteVolumeLimitSetup =>
      [paperPage "11" "724-735" "state uniform finite-volume hypotheses"]
  | .supplyFiniteVolumeTransfer =>
      [paperPage "11" "726-735" "transfer the uniform bounds"
        .reconstructedStep]
  | .deriveFiniteVolumeLimitResult =>
      [paperPage "11" "724-735" "derive limit-state clustering"]
  | .stateDirectInfiniteSetup =>
      [paperPage "11" "737-739" "state the direct infinite-system route"]
  | .supplyDirectInfiniteCalculation =>
      [paperPage "11" "737-739" "apply the theorem directly"
        .reconstructedStep]
  | .deriveDirectInfiniteResult =>
      [paperPage "11" "737-739" "derive the direct infinite-system result"]
  | .stateQuasiDegenerateSetup =>
      [paperPage "11" "741-746" "state the quasi-degenerate ground sector"]
  | .supplyQuasiDegenerateCalculation =>
      [paperPage "11" "741-746" "extend the theorem conditionally"
        .reconstructedStep]
  | .supplyQuasiDegenerateScope =>
      [paperPage "11" "741-746" "record the difficult projection condition"]
  | .deriveQuasiDegenerateAssessment =>
      [paperPage "11" "741-746" "assemble the qualified extension"]
  | .stateFermionicSetup =>
      [paperPage "11" "748-752" "state the even-interaction fermion setup"]
  | .stateSourceEvenParity =>
      [paperPage "11" "748-752" "state even parity for the source observable"]
  | .stateTargetEvenParity =>
      [paperPage "11" "748-752" "state even parity for the target observable"]
  | .supplyFermionicParityCalculation =>
      [paperPage "11" "748-752" "separate even and odd observable brackets"
        .reconstructedStep]
  | .deriveFermionicExtension =>
      [paperPage "11" "748-752" "derive the parity-scoped extension"]
  | .assembleCompleteResult =>
      [paperPage "1-11" "45-752" "assemble all paper routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def dynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumDynamics,
    kind := .importedDynamicsConstruction,
    dependsOn := [],
    steps := [.stateDynamicsSetup, .supplyDynamicsConstruction,
      .deriveDynamicsResult],
    outputs := [.dynamicsResult] }

def coneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteVelocityCommutatorCone,
    kind := .metricSpaceCommutatorIteration,
    dependsOn := [.quantumDynamics],
    steps := [.stateLocalCommutatorSetup, .supplyCommutatorIdentity,
      .supplyMatrixUnitCalculation, .supplyIntegralInequality,
      .supplyPositiveIteration, .supplyExplicitConeCalculation,
      .supplyConeInterpretation, .supplyConeScope,
      .deriveFiniteVelocityCone],
    outputs := [.finiteVelocityCone, .coneInterpretation] }

def complexTimeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .complexTimeAssessment,
    kind := .unresolvedComplexTimeExtension,
    dependsOn := [.finiteVelocityCommutatorCone],
    steps := [.stateComplexTimeSetup, .supplyComplexTimeSubstitution,
      .supplyComplexTimeOpenBound, .deriveComplexTimeAssessment],
    outputs := [.complexTimeAssessment] }

def clusteringRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exponentialClustering,
    kind := .spectralGapContourClustering,
    dependsOn := [.finiteVelocityCommutatorCone],
    steps := [.stateGappedRepresentationSetup,
      .supplyAnalyticApproximation, .supplyCauchyContour,
      .supplySpectralGapEstimate, .supplyGaussianSplit,
      .supplyCommutatorIntegral, .supplyCorrelationOptimization,
      .deriveExponentialClustering],
    outputs := [.exponentialClustering] }

def connectedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .connectedEqualTimeClustering,
    kind := .nondegenerateConnectedCorrelation,
    dependsOn := [.exponentialClustering],
    steps := [.stateNondegenerateSetup,
      .supplyConnectedCorrelationInterpretation, .deriveConnectedClustering],
    outputs := [.connectedClustering] }

def finiteLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteVolumeThermodynamicLimit,
    kind := .uniformFiniteVolumeTransfer,
    dependsOn := [.exponentialClustering],
    steps := [.stateFiniteVolumeLimitSetup,
      .supplyFiniteVolumeTransfer, .deriveFiniteVolumeLimitResult],
    outputs := [.finiteVolumeLimitResult] }

def directInfiniteRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .directInfiniteSystem,
    kind := .directInfiniteVolumeAnalysis,
    dependsOn := [],
    steps := [.stateDirectInfiniteSetup,
      .supplyDirectInfiniteCalculation, .deriveDirectInfiniteResult],
    outputs := [.directInfiniteResult] }

def quasiDegenerateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiDegenerateExtension,
    kind := .qualifiedQuasiDegenerateExtension,
    dependsOn := [.finiteVelocityCommutatorCone],
    steps := [.stateQuasiDegenerateSetup,
      .supplyQuasiDegenerateCalculation, .supplyQuasiDegenerateScope,
      .deriveQuasiDegenerateAssessment],
    outputs := [.quasiDegenerateAssessment] }

def fermionicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fermionicParityExtension,
    kind := .fermionicParityGeneralization,
    dependsOn := [.finiteVelocityCommutatorCone],
    steps := [.stateFermionicSetup,
      .stateSourceEvenParity, .stateTargetEvenParity,
      .supplyFermionicParityCalculation, .deriveFermionicExtension],
    outputs := [.fermionicExtension] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult,
    kind := .completePaperAssessment,
    dependsOn := [.quantumDynamics, .finiteVelocityCommutatorCone,
      .complexTimeAssessment, .exponentialClustering,
      .connectedEqualTimeClustering, .finiteVolumeThermodynamicLimit,
      .directInfiniteSystem, .quasiDegenerateExtension,
      .fermionicParityExtension],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dynamicsRoute, coneRoute, complexTimeRoute, clusteringRoute,
    connectedRoute, finiteLimitRoute, directInfiniteRoute,
    quasiDegenerateRoute, fermionicRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Lieb-Robinson bounds and exponential clustering (2006)"
    sources :=
      [originalPaper "complete arXiv v3 and published-paper text"
        "authors' corrected primary paper, including the updated proof of Theorem 2"]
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
    dynamicsRoute.dependsOn = [] ∧
      coneRoute.dependsOn = [.quantumDynamics] ∧
      complexTimeRoute.dependsOn = [.finiteVelocityCommutatorCone] ∧
      clusteringRoute.dependsOn = [.finiteVelocityCommutatorCone] ∧
      connectedRoute.dependsOn = [.exponentialClustering] ∧
      finiteLimitRoute.dependsOn = [.exponentialClustering] ∧
      directInfiniteRoute.dependsOn = [] ∧
      quasiDegenerateRoute.dependsOn =
        [.finiteVelocityCommutatorCone] ∧
      fermionicRoute.dependsOn = [.finiteVelocityCommutatorCone] ∧
      completeRoute.dependsOn =
        [.quantumDynamics, .finiteVelocityCommutatorCone,
          .complexTimeAssessment, .exponentialClustering,
          .connectedEqualTimeClustering, .finiteVolumeThermodynamicLimit,
          .directInfiniteSystem, .quasiDegenerateExtension,
          .fermionicParityExtension] := by
  native_decide

theorem dynamics_and_cone_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateDynamicsSetup =
        some ([], .dynamicsSetup) ∧
      argument.stepRule? .supplyDynamicsConstruction =
        some ([], .dynamicsConstruction) ∧
      argument.stepRule? .stateLocalCommutatorSetup =
        some ([], .localCommutatorSetup) ∧
      argument.stepRule? .supplyCommutatorIdentity =
        some ([], .commutatorIdentity) ∧
      argument.stepRule? .supplyMatrixUnitCalculation =
        some ([], .matrixUnitCalculation) ∧
      argument.stepRule? .supplyIntegralInequality =
        some ([], .integralInequality) ∧
      argument.stepRule? .supplyPositiveIteration =
        some ([], .positiveIteration) ∧
      argument.stepRule? .supplyExplicitConeCalculation =
        some ([], .explicitConeCalculation) ∧
      argument.stepRule? .supplyConeInterpretation =
        some ([], .coneInterpretation) ∧
      argument.stepRule? .supplyConeScope =
        some ([], .coneScope) := by
  native_decide

theorem complex_time_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateComplexTimeSetup =
        some ([], .complexTimeSetup) ∧
      argument.stepRule? .supplyComplexTimeSubstitution =
        some ([], .complexTimeSubstitution) ∧
      argument.stepRule? .supplyComplexTimeOpenBound =
        some ([], .complexTimeOpenBound) := by
  native_decide

theorem clustering_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateGappedRepresentationSetup =
        some ([], .gappedRepresentationSetup) ∧
      argument.stepRule? .supplyAnalyticApproximation =
        some ([], .analyticApproximation) ∧
      argument.stepRule? .supplyCauchyContour =
        some ([], .cauchyContour) ∧
      argument.stepRule? .supplySpectralGapEstimate =
        some ([], .spectralGapEstimate) ∧
      argument.stepRule? .supplyGaussianSplit =
        some ([], .gaussianSplit) ∧
      argument.stepRule? .supplyCommutatorIntegral =
        some ([], .commutatorIntegral) ∧
      argument.stepRule? .supplyCorrelationOptimization =
        some ([], .correlationOptimization) := by
  native_decide

theorem connected_limit_and_direct_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateNondegenerateSetup =
        some ([], .nondegenerateSetup) ∧
      argument.stepRule? .supplyConnectedCorrelationInterpretation =
        some ([], .connectedCorrelationInterpretation) ∧
      argument.stepRule? .stateFiniteVolumeLimitSetup =
        some ([], .finiteVolumeLimitSetup) ∧
      argument.stepRule? .supplyFiniteVolumeTransfer =
        some ([], .finiteVolumeTransfer) ∧
      argument.stepRule? .stateDirectInfiniteSetup =
        some ([], .directInfiniteSetup) ∧
      argument.stepRule? .supplyDirectInfiniteCalculation =
        some ([], .directInfiniteCalculation) := by
  native_decide

theorem qualified_and_fermionic_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateQuasiDegenerateSetup =
        some ([], .quasiDegenerateSetup) ∧
      argument.stepRule? .supplyQuasiDegenerateCalculation =
        some ([], .quasiDegenerateCalculation) ∧
      argument.stepRule? .supplyQuasiDegenerateScope =
        some ([], .quasiDegenerateScope) ∧
      argument.stepRule? .stateFermionicSetup =
        some ([], .fermionicSetup) ∧
      argument.stepRule? .stateSourceEvenParity =
        some ([], .sourceEvenParity) ∧
      argument.stepRule? .stateTargetEvenParity =
        some ([], .targetEvenParity) ∧
      argument.stepRule? .supplyFermionicParityCalculation =
        some ([], .fermionicParityCalculation) := by
  native_decide

theorem dynamics_cone_complex_and_clustering_results_apply_exact_inputs :
    argument.stepRule? .deriveDynamicsResult =
        some ([.dynamicsSetup, .dynamicsConstruction],
          .dynamicsResult) ∧
      argument.stepRule? .deriveFiniteVelocityCone =
        some ([.localCommutatorSetup, .commutatorIdentity,
          .matrixUnitCalculation, .integralInequality,
          .positiveIteration, .explicitConeCalculation,
          .coneInterpretation, .coneScope], .finiteVelocityCone) ∧
      argument.stepRule? .deriveComplexTimeAssessment =
        some ([.complexTimeSetup, .complexTimeSubstitution,
          .complexTimeOpenBound], .complexTimeAssessment) ∧
      argument.stepRule? .deriveExponentialClustering =
        some ([.gappedRepresentationSetup, .analyticApproximation,
          .cauchyContour, .spectralGapEstimate, .gaussianSplit,
          .commutatorIntegral, .correlationOptimization],
          .exponentialClustering) := by
  native_decide

theorem late_results_apply_exact_inputs :
    argument.stepRule? .deriveConnectedClustering =
        some ([.nondegenerateSetup, .connectedCorrelationInterpretation],
          .connectedClustering) ∧
      argument.stepRule? .deriveFiniteVolumeLimitResult =
        some ([.finiteVolumeLimitSetup, .finiteVolumeTransfer],
          .finiteVolumeLimitResult) ∧
      argument.stepRule? .deriveDirectInfiniteResult =
        some ([.directInfiniteSetup, .directInfiniteCalculation],
          .directInfiniteResult) ∧
      argument.stepRule? .deriveQuasiDegenerateAssessment =
        some ([.quasiDegenerateSetup, .quasiDegenerateCalculation,
          .quasiDegenerateScope], .quasiDegenerateAssessment) ∧
      argument.stepRule? .deriveFermionicExtension =
        some ([.fermionicSetup, .sourceEvenParity,
          .targetEvenParity, .fermionicParityCalculation],
          .fermionicExtension) := by
  native_decide

theorem complete_result_applies_every_scoped_branch :
    argument.stepRule? .assembleCompleteResult =
      some ([.dynamicsResult, .finiteVelocityCone,
        .complexTimeAssessment, .exponentialClustering,
        .connectedClustering, .finiteVolumeLimitResult,
        .directInfiniteResult, .quasiDegenerateAssessment,
        .fermionicExtension], .completeResult) := by
  native_decide

theorem dynamics_result_retains_imported_status :
    argument.ClaimReliesOnJustification
      .dynamicsResult .importedResult := by
  decide

theorem finite_velocity_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .finiteVelocityCone .interpretiveInference := by
  decide

theorem complex_time_result_retains_open_status :
    argument.ClaimReliesOnJustification
      .complexTimeAssessment .openObligation := by
  decide

theorem clustering_result_retains_imported_analytic_input :
    argument.ClaimReliesOnJustification
      .exponentialClustering .importedResult := by
  decide

theorem connected_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .connectedClustering .interpretiveInference := by
  decide

theorem quasi_degenerate_result_retains_approximate_and_open_status :
    argument.ClaimReliesOnJustification
        .quasiDegenerateAssessment .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .quasiDegenerateAssessment .openObligation := by
  decide

theorem complete_result_retains_imported_interpretive_approximate_and_open_scope :
    argument.ClaimReliesOnJustification
        .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
            .completeResult .controlledApproximation ∧
          argument.ClaimReliesOnJustification
            .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.NachtergaeleSims2006
