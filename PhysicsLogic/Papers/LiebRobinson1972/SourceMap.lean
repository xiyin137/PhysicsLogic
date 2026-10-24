import PhysicsLogic.Logic.Route

/-!
# Lieb-Robinson 1972 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.LiebRobinson1972`. The graph records no physical premise
or conclusion by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiebRobinson1972

open PhysicsLogic.Logic

inductive Atom where
  | dynamicsSetup
  | dynamicsConstruction
  | dynamicsResult
  | localSetup
  | basisReductionCalculation
  | basisReductionResult
  | differentialInequalityCalculation
  | differentialInequalityResult
  | greenFunctionCalculation
  | greenFunctionResult
  | contourEstimateCalculation
  | contourEstimateResult
  | localConeBound
  | physicalInterpretationBridge
  | finiteInformationVelocity
  | exactZeroScope
  | finiteGroupVelocity
  | exponentialTailSetup
  | exponentialTailRefinement
  | exponentialTailConeResult
  | exponentialTailInterpretationBridge
  | exponentialTailVelocity
  | exponentialTailCalculationScope
  | exponentialTailResult
  | slowerTailSetup
  | slowerTailRefinement
  | slowerTailDecreaseResult
  | slowerTailCalculationScope
  | slowerTailAssessment
  | velocityUpperBoundCalculation
  | velocityUpperBoundAssessment
  | hierarchyConvergenceOpen
  | qualifiedVelocityAssessment
  | quasiLocalSetup
  | quasiLocalCalculation
  | quasiLocalResult
  | invariantRepresentationSetup
  | coneMeanCalculation
  | gAbelianInference
  | gAbelianResult
  | decompositionSetup
  | decompositionTheorem
  | decompositionResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | dynamicsSetup
  | dynamicsConstruction
  | dynamicsResult
  | localSetup
  | basisReductionCalculation
  | basisReductionResult
  | differentialInequalityCalculation
  | differentialInequalityResult
  | greenFunctionCalculation
  | greenFunctionResult
  | contourEstimateCalculation
  | contourEstimateResult
  | localConeBound
  | physicalInterpretationBridge
  | finiteInformationVelocity
  | exactZeroScope
  | finiteGroupVelocity
  | exponentialTailSetup
  | exponentialTailRefinement
  | exponentialTailConeResult
  | exponentialTailInterpretationBridge
  | exponentialTailVelocity
  | exponentialTailCalculationScope
  | exponentialTailResult
  | slowerTailSetup
  | slowerTailRefinement
  | slowerTailDecreaseResult
  | slowerTailCalculationScope
  | slowerTailAssessment
  | velocityUpperBoundCalculation
  | velocityUpperBoundAssessment
  | hierarchyConvergenceOpen
  | qualifiedVelocityAssessment
  | quasiLocalSetup
  | quasiLocalCalculation
  | quasiLocalResult
  | invariantRepresentationSetup
  | coneMeanCalculation
  | gAbelianInference
  | gAbelianResult
  | decompositionSetup
  | decompositionTheorem
  | decompositionResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateDynamicsSetup
  | supplyDynamicsConstruction
  | deriveDynamicsResult
  | stateLocalSetup
  | supplyBasisReductionCalculation
  | deriveBasisReductionResult
  | supplyDifferentialInequalityCalculation
  | deriveDifferentialInequalityResult
  | supplyGreenFunctionCalculation
  | deriveGreenFunctionResult
  | supplyContourEstimateCalculation
  | deriveContourEstimateResult
  | assembleLocalConeBound
  | statePhysicalInterpretationBridge
  | deriveFiniteInformationVelocity
  | recordExactZeroScope
  | deriveFiniteGroupVelocity
  | stateExponentialTailSetup
  | deferExponentialTailRefinement
  | deriveExponentialTailConeResult
  | stateExponentialTailInterpretationBridge
  | deriveExponentialTailVelocity
  | recordExponentialTailCalculationScope
  | deriveExponentialTailResult
  | stateSlowerTailSetup
  | deferSlowerTailRefinement
  | deriveSlowerTailDecreaseResult
  | recordSlowerTailCalculationScope
  | deriveSlowerTailAssessment
  | supplyVelocityUpperBoundCalculation
  | deriveVelocityUpperBoundAssessment
  | recordHierarchyConvergenceOpen
  | deriveQualifiedVelocityAssessment
  | stateQuasiLocalSetup
  | supplyQuasiLocalExtensionCalculation
  | deriveQuasiLocalResult
  | stateInvariantRepresentationSetup
  | supplyConeMeanCalculation
  | supplyGAbelianInference
  | deriveGAbelianResult
  | stateDecompositionSetup
  | supplyDecompositionTheorem
  | deriveDecompositionResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | quasiLocalDynamics
  | localCommutatorCone
  | exponentialTailExtension
  | slowerTailAssessment
  | velocityEstimateAssessment
  | quasiLocalAsymptoticAbelianness
  | gAbelianness
  | invariantStateDecomposition
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | importedDynamicsConstruction
  | equationsOfMotionConeEstimate
  | deferredExponentialTailRefinement
  | qualifiedSlowerTailRefinement
  | crudeVelocityBoundAssessment
  | normDensityExtension
  | invariantMeanCompression
  | extremalStateDecomposition
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. H. Lieb and D. W. Robinson, The Finite Group Velocity of Quantum Spin Systems, Centre de Physique Theorique report 72/P.457 (April 1972), published in Commun. Math. Phys. 28 (1972), 251-257"
    locator := locator ++ ": " ++ description
    relation := relation }

def reportPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("report p. " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .dynamicsSetup .dynamicsSetup .setupPremise
      [reportPage "3-4"
        "define the cubic-lattice local and quasi-local operator algebras, local self-adjoint interaction terms, and their finite-volume Hamiltonian sum"],
    paperClaim .dynamicsConstruction .dynamicsConstruction .intermediate
      [reportPage "4"
        "recall the earlier construction of the strongly continuous quasi-local time-translation automorphisms"
        .reconstructedStep],
    paperClaim .dynamicsResult .dynamicsResult .intermediate
      [reportPage "4"
        "obtain norm-preserving analytic local dynamics as the limit of exponential Hamiltonian conjugation"],

    paperClaim .localSetup .localSetup .setupPremise
      [reportPage "5"
        "select two strictly local observables and their translated unequal-time commutator"],
    paperClaim .basisReductionCalculation .basisReductionCalculation
      .intermediate
      [reportPage "5-6"
        "supply the finite one-site basis reduction calculation"
        .reconstructedStep],
    paperClaim .basisReductionResult .basisReductionResult .intermediate
      [reportPage "5-6"
        "reduce arbitrary strictly local observables to products of a finite one-site matrix basis"],
    paperClaim .differentialInequalityCalculation
      .differentialInequalityCalculation .intermediate
      [reportPage "6-7"
        "supply the equations-of-motion calculation for the commutator inequality"
        .reconstructedStep],
    paperClaim .differentialInequalityResult
      .differentialInequalityResult .intermediate
      [reportPage "6-7"
        "derive the commutator differential inequality from the local setup and basis reduction"],
    paperClaim .greenFunctionCalculation .greenFunctionCalculation
      .intermediate
      [reportPage "7-8"
        "supply the adjoint Green-function comparison calculation"
        .reconstructedStep],
    paperClaim .greenFunctionResult .greenFunctionResult .intermediate
      [reportPage "7-8"
        "obtain positivity, analyticity, and domination of the commutator norm"],
    paperClaim .contourEstimateCalculation .contourEstimateCalculation
      .intermediate
      [reportPage "8-9"
        "supply the Fourier-contour estimate"
        .reconstructedStep],
    paperClaim .contourEstimateResult .contourEstimateResult .intermediate
      [reportPage "5, 8-9"
        "obtain the p. 5 asymptotic exp(mu(v)|t|)-weighted commutator limit together with the finite threshold and decreasing positive decay rate from the contour estimate"],
    paperClaim .localConeBound .localConeBound .mainConclusion
      [reportPage "5, 8-9"
        "establish the original exterior-cone limit, finite threshold velocity, and positive decreasing decay rate for all strictly local commutators"],
    paperClaim .physicalInterpretationBridge .physicalInterpretationBridge
      .intermediate
      [reportPage "1-2, 5"
        "interpret the state-independent commutator cone as finite propagation velocity for information"],
    paperClaim .finiteInformationVelocity .finiteInformationVelocity
      .intermediate
      [reportPage "1-2, 5"
        "apply the interpretation to the calculated cone"],
    paperClaim .exactZeroScope .exactZeroScope .intermediate
      [reportPage "5"
        "the theorem asserts asymptotic exponential decay, not exact commutator vanishing outside the cone"],
    paperClaim .finiteGroupVelocity .finiteGroupVelocity .mainConclusion
      [reportPage "1, 5"
        "state the finite group-velocity conclusion with its asymptotic scope"],

    paperClaim .exponentialTailSetup .exponentialTailSetup .setupPremise
      [reportPage "9"
        "select an admissible member of the unspecified infinite-range class with exponential decrease and defined dynamics"],
    paperClaim .exponentialTailRefinement .exponentialTailRefinement
      .intermediate
      [reportPage "9"
        "supply the omitted simple-refinement calculation contract"
        .reconstructedStep],
    paperClaim .exponentialTailConeResult .exponentialTailConeResult
      .intermediate
      [reportPage "9"
        "obtain the same finite-threshold exponential cone conclusion for the selected admissible interaction"],
    paperClaim .exponentialTailInterpretationBridge
      .exponentialTailInterpretationBridge .intermediate
      [reportPage "9"
        "carry the finite-information-velocity interpretation to the exponentially decreasing class"],
    paperClaim .exponentialTailVelocity .exponentialTailVelocity
      .intermediate
      [reportPage "9"
        "apply that interpretation to the refined cone result"],
    paperClaim .exponentialTailCalculationScope
      .exponentialTailCalculationScope .intermediate
      [reportPage "9"
        "state the extension without displaying the refinement calculation"],
    paperClaim .exponentialTailResult .exponentialTailResult
      .mainConclusion
      [reportPage "9"
        "retain finite group velocity for the qualified exponentially decreasing class"],

    paperClaim .slowerTailSetup .slowerTailSetup .setupPremise
      [reportPage "9"
        "select an admissible member of the unspecified slower-decreasing class with defined dynamics"],
    paperClaim .slowerTailRefinement .slowerTailRefinement .intermediate
      [reportPage "9"
        "supply the omitted further-refinement calculation contract"
        .reconstructedStep],
    paperClaim .slowerTailDecreaseResult .slowerTailDecreaseResult
      .intermediate
      [reportPage "9"
        "link the commutator decrease to the interaction tail and state that it is not exponential"],
    paperClaim .slowerTailCalculationScope .slowerTailCalculationScope
      .intermediate
      [reportPage "9"
        "state the slower-tail extension without displaying the refinement calculation"],
    paperClaim .slowerTailAssessment .slowerTailAssessment .mainConclusion
      [reportPage "9"
        "state the qualified slower-tail conclusion"],

    paperClaim .velocityUpperBoundCalculation .velocityUpperBoundCalculation
      .intermediate
      [reportPage "10"
        "supply the assessment of the bound produced by the finite-range proof"
        .reconstructedStep],
    paperClaim .velocityUpperBoundAssessment .velocityUpperBoundAssessment
      .intermediate
      [reportPage "10"
        "classify the estimate as crude but computable, require every hierarchy truncation to remain an upper bound, and retain improved estimation as a proposal"],
    paperClaim .hierarchyConvergenceOpen .hierarchyConvergenceOpen
      .intermediate
      [reportPage "10"
        "leave convergence of successive bounds to the true group velocity as an open question"],
    paperClaim .qualifiedVelocityAssessment .qualifiedVelocityAssessment
      .mainConclusion
      [reportPage "10"
        "retain both calculability and unresolved convergence"],

    paperClaim .quasiLocalSetup .quasiLocalSetup .setupPremise
      [reportPage "11"
        "combine the strict-local cone theorem with norm density and norm preservation"],
    paperClaim .quasiLocalCalculation .quasiLocalCalculation .intermediate
      [reportPage "11"
        "approximate arbitrary quasi-local observables by strictly local observables"
        .reconstructedStep],
    paperClaim .quasiLocalResult .quasiLocalResult .mainConclusion
      [reportPage "11"
        "establish asymptotic abelianness of the quasi-local algebra in the exterior cone"],

    paperClaim .invariantRepresentationSetup
      .invariantRepresentationSetup .setupPremise
      [reportPage "11"
        "choose a spacetime-invariant state, its representation, unitary implementation, and invariant-subspace projector"],
    paperClaim .coneMeanCalculation .coneMeanCalculation .intermediate
      [reportPage "11"
        "use the cited lemma identifying the weak cone mean of the implementing unitaries with the invariant projector"
        .reconstructedStep],
    paperClaim .gAbelianInference .gAbelianInference .intermediate
      [reportPage "11"
        "average the asymptotic commutator and infer abelianness of the compressed algebra"
        .reconstructedStep],
    paperClaim .gAbelianResult .gAbelianResult .mainConclusion
      [reportPage "11"
        "conclude that the quasi-local algebra is G-abelian for spacetime translations"],

    paperClaim .decompositionSetup .decompositionSetup .setupPremise
      [reportPage "11-12"
        "take the established G-abelian invariant-state representation"],
    paperClaim .decompositionTheorem .decompositionTheorem .intermediate
      [reportPage "12"
        "invoke the decomposition consequence for invariant states"
        .reconstructedStep],
    paperClaim .decompositionResult .decompositionResult .mainConclusion
      [reportPage "12"
        "conclude unique barycentric decomposition into extremal invariant states"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [reportPage "2-12"
        "assemble dynamics, propagation, interaction scope, estimate scope, and algebraic consequences"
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

    { id := .stateLocalSetup, premises := [.dynamicsResult],
      conclusion := .localSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyBasisReductionCalculation, premises := [],
      conclusion := .basisReductionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBasisReductionResult,
      premises := [.localSetup, .basisReductionCalculation],
      conclusion := .basisReductionResult, inference := .reduction,
      justification := .paperDerivation },
    { id := .supplyDifferentialInequalityCalculation, premises := [],
      conclusion := .differentialInequalityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveDifferentialInequalityResult,
      premises := [.localSetup, .basisReductionResult,
        .differentialInequalityCalculation],
      conclusion := .differentialInequalityResult,
      inference := .computation,
      justification := .paperDerivation },
    { id := .supplyGreenFunctionCalculation, premises := [],
      conclusion := .greenFunctionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGreenFunctionResult,
      premises := [.differentialInequalityResult,
        .greenFunctionCalculation],
      conclusion := .greenFunctionResult, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyContourEstimateCalculation, premises := [],
      conclusion := .contourEstimateCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveContourEstimateResult,
      premises := [.greenFunctionResult, .contourEstimateCalculation],
      conclusion := .contourEstimateResult, inference := .computation,
      justification := .paperDerivation },
    { id := .assembleLocalConeBound,
      premises := [.localSetup, .basisReductionResult,
        .differentialInequalityResult, .greenFunctionResult,
        .contourEstimateResult],
      conclusion := .localConeBound, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .statePhysicalInterpretationBridge, premises := [],
      conclusion := .physicalInterpretationBridge,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveFiniteInformationVelocity,
      premises := [.contourEstimateResult,
        .physicalInterpretationBridge],
      conclusion := .finiteInformationVelocity,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .recordExactZeroScope, premises := [],
      conclusion := .exactZeroScope, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveFiniteGroupVelocity,
      premises := [.localConeBound, .finiteInformationVelocity,
        .exactZeroScope],
      conclusion := .finiteGroupVelocity,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateExponentialTailSetup, premises := [],
      conclusion := .exponentialTailSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deferExponentialTailRefinement, premises := [],
      conclusion := .exponentialTailRefinement,
      inference := .deformation, justification := .deferredCalculation },
    { id := .deriveExponentialTailConeResult,
      premises := [.exponentialTailSetup, .exponentialTailRefinement],
      conclusion := .exponentialTailConeResult,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .stateExponentialTailInterpretationBridge, premises := [],
      conclusion := .exponentialTailInterpretationBridge,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveExponentialTailVelocity,
      premises := [.exponentialTailConeResult,
        .exponentialTailInterpretationBridge],
      conclusion := .exponentialTailVelocity,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .recordExponentialTailCalculationScope, premises := [],
      conclusion := .exponentialTailCalculationScope,
      inference := .obstruction, justification := .deferredCalculation },
    { id := .deriveExponentialTailResult,
      premises := [.exponentialTailSetup, .exponentialTailConeResult,
        .exponentialTailVelocity, .exponentialTailCalculationScope],
      conclusion := .exponentialTailResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateSlowerTailSetup, premises := [],
      conclusion := .slowerTailSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deferSlowerTailRefinement, premises := [],
      conclusion := .slowerTailRefinement,
      inference := .deformation, justification := .deferredCalculation },
    { id := .deriveSlowerTailDecreaseResult,
      premises := [.slowerTailSetup, .slowerTailRefinement],
      conclusion := .slowerTailDecreaseResult,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .recordSlowerTailCalculationScope, premises := [],
      conclusion := .slowerTailCalculationScope,
      inference := .obstruction, justification := .deferredCalculation },
    { id := .deriveSlowerTailAssessment,
      premises := [.slowerTailSetup, .slowerTailDecreaseResult,
        .slowerTailCalculationScope],
      conclusion := .slowerTailAssessment,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplyVelocityUpperBoundCalculation, premises := [],
      conclusion := .velocityUpperBoundCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveVelocityUpperBoundAssessment,
      premises := [.finiteGroupVelocity, .velocityUpperBoundCalculation],
      conclusion := .velocityUpperBoundAssessment,
      inference := .computation, justification := .paperDerivation },
    { id := .recordHierarchyConvergenceOpen, premises := [],
      conclusion := .hierarchyConvergenceOpen,
      inference := .obstruction, justification := .openObligation },
    { id := .deriveQualifiedVelocityAssessment,
      premises := [.finiteGroupVelocity, .velocityUpperBoundAssessment,
        .hierarchyConvergenceOpen],
      conclusion := .qualifiedVelocityAssessment,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateQuasiLocalSetup,
      premises := [.finiteGroupVelocity],
      conclusion := .quasiLocalSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyQuasiLocalExtensionCalculation, premises := [],
      conclusion := .quasiLocalCalculation,
      inference := .approximation, justification := .paperDerivation },
    { id := .deriveQuasiLocalResult,
      premises := [.quasiLocalSetup, .quasiLocalCalculation],
      conclusion := .quasiLocalResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateInvariantRepresentationSetup,
      premises := [.quasiLocalResult],
      conclusion := .invariantRepresentationSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyConeMeanCalculation, premises := [],
      conclusion := .coneMeanCalculation,
      inference := .transport, justification := .importedResult },
    { id := .supplyGAbelianInference, premises := [],
      conclusion := .gAbelianInference,
      inference := .transport, justification := .paperDerivation },
    { id := .deriveGAbelianResult,
      premises := [.invariantRepresentationSetup, .coneMeanCalculation,
        .gAbelianInference],
      conclusion := .gAbelianResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateDecompositionSetup, premises := [.gAbelianResult],
      conclusion := .decompositionSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyDecompositionTheorem, premises := [],
      conclusion := .decompositionTheorem, inference := .transport,
      justification := .importedResult },
    { id := .deriveDecompositionResult,
      premises := [.decompositionSetup, .decompositionTheorem],
      conclusion := .decompositionResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.dynamicsResult, .finiteGroupVelocity,
        .exponentialTailResult, .slowerTailAssessment,
        .qualifiedVelocityAssessment, .quasiLocalResult,
        .gAbelianResult, .decompositionResult],
      conclusion := .completeResult,
      inference := .logicalComposition, justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateDynamicsSetup =>
      [reportPage "3-4" "state the spin-system and finite-range setup"]
  | .supplyDynamicsConstruction =>
      [reportPage "4" "import the earlier dynamics construction"
        .reconstructedStep]
  | .deriveDynamicsResult =>
      [reportPage "4" "assemble the dynamics output"
        .reconstructedStep]
  | .stateLocalSetup =>
      [reportPage "5" "state the local commutator problem"]
  | .supplyBasisReductionCalculation =>
      [reportPage "5-6" "supply the one-site basis reduction calculation"
        .reconstructedStep]
  | .deriveBasisReductionResult =>
      [reportPage "5-6" "apply the basis reduction calculation"
        .reconstructedStep]
  | .supplyDifferentialInequalityCalculation =>
      [reportPage "6-7" "supply the differential-inequality calculation"
        .reconstructedStep]
  | .deriveDifferentialInequalityResult =>
      [reportPage "6-7" "apply the differential-inequality calculation"
        .reconstructedStep]
  | .supplyGreenFunctionCalculation =>
      [reportPage "7-8" "supply the Green-function comparison calculation"
        .reconstructedStep]
  | .deriveGreenFunctionResult =>
      [reportPage "7-8" "apply the Green-function calculation"
        .reconstructedStep]
  | .supplyContourEstimateCalculation =>
      [reportPage "8-9" "supply the Fourier-contour calculation"
        .reconstructedStep]
  | .deriveContourEstimateResult =>
      [reportPage "8-9" "apply the exterior-cone estimate"
        .reconstructedStep]
  | .assembleLocalConeBound =>
      [reportPage "5, 8-9" "assemble the local theorem"
        .reconstructedStep]
  | .statePhysicalInterpretationBridge =>
      [reportPage "1-2, 5" "state the finite-information interpretation"]
  | .deriveFiniteInformationVelocity =>
      [reportPage "1-2, 5" "apply the interpretation to the calculated cone"
        .reconstructedStep]
  | .recordExactZeroScope =>
      [reportPage "5" "retain asymptotic rather than exact locality"]
  | .deriveFiniteGroupVelocity =>
      [reportPage "1, 5" "state the scoped finite-velocity conclusion"]
  | .stateExponentialTailSetup =>
      [reportPage "9" "state the exponentially decreasing class"]
  | .deferExponentialTailRefinement =>
      [reportPage "9" "supply the omitted refinement"
        .reconstructedStep]
  | .deriveExponentialTailConeResult =>
      [reportPage "9" "apply the omitted refinement"
        .reconstructedStep]
  | .stateExponentialTailInterpretationBridge =>
      [reportPage "9" "state the extended finite-velocity interpretation"]
  | .deriveExponentialTailVelocity =>
      [reportPage "9" "apply the extended finite-velocity interpretation"
        .reconstructedStep]
  | .recordExponentialTailCalculationScope =>
      [reportPage "9" "record that the refinement calculation is omitted"]
  | .deriveExponentialTailResult =>
      [reportPage "9" "derive the exponential-tail conclusion"]
  | .stateSlowerTailSetup =>
      [reportPage "9" "state the slower-tail class"]
  | .deferSlowerTailRefinement =>
      [reportPage "9" "supply the omitted slower-tail refinement"
        .reconstructedStep]
  | .deriveSlowerTailDecreaseResult =>
      [reportPage "9" "apply the slower-tail refinement"
        .reconstructedStep]
  | .recordSlowerTailCalculationScope =>
      [reportPage "9" "record that the slower-tail calculation is omitted"]
  | .deriveSlowerTailAssessment =>
      [reportPage "9" "state the qualified slower-tail result"]
  | .supplyVelocityUpperBoundCalculation =>
      [reportPage "10" "supply the velocity-bound assessment calculation"
        .reconstructedStep]
  | .deriveVelocityUpperBoundAssessment =>
      [reportPage "10" "apply the velocity-bound assessment"]
  | .recordHierarchyConvergenceOpen =>
      [reportPage "10" "record the convergence question"]
  | .deriveQualifiedVelocityAssessment =>
      [reportPage "10" "assemble the qualified estimate assessment"]
  | .stateQuasiLocalSetup =>
      [reportPage "11" "state the norm-density extension setup"]
  | .supplyQuasiLocalExtensionCalculation =>
      [reportPage "11" "supply the norm-approximation calculation"
        .reconstructedStep]
  | .deriveQuasiLocalResult =>
      [reportPage "11" "derive quasi-local asymptotic abelianness"]
  | .stateInvariantRepresentationSetup =>
      [reportPage "11" "state the invariant representation setup"]
  | .supplyConeMeanCalculation =>
      [reportPage "11" "import the cone-mean lemma"
        .reconstructedStep]
  | .supplyGAbelianInference =>
      [reportPage "11" "supply the compressed-algebra inference"
        .reconstructedStep]
  | .deriveGAbelianResult =>
      [reportPage "11" "derive G-abelianness"]
  | .stateDecompositionSetup =>
      [reportPage "11-12" "state the G-abelian decomposition setup"]
  | .supplyDecompositionTheorem =>
      [reportPage "12" "import the invariant-state decomposition consequence"
        .reconstructedStep]
  | .deriveDecompositionResult =>
      [reportPage "12" "derive unique extremal decomposition"]
  | .assembleCompleteResult =>
      [reportPage "2-12" "assemble all routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def dynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiLocalDynamics,
    kind := .importedDynamicsConstruction,
    dependsOn := [],
    steps := [.stateDynamicsSetup, .supplyDynamicsConstruction,
      .deriveDynamicsResult],
    outputs := [.dynamicsResult] }

def localConeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localCommutatorCone,
    kind := .equationsOfMotionConeEstimate,
    dependsOn := [.quasiLocalDynamics],
    steps := [.stateLocalSetup, .supplyBasisReductionCalculation,
      .deriveBasisReductionResult,
      .supplyDifferentialInequalityCalculation,
      .deriveDifferentialInequalityResult,
      .supplyGreenFunctionCalculation, .deriveGreenFunctionResult,
      .supplyContourEstimateCalculation, .deriveContourEstimateResult,
      .assembleLocalConeBound, .statePhysicalInterpretationBridge,
      .deriveFiniteInformationVelocity, .recordExactZeroScope,
      .deriveFiniteGroupVelocity],
    outputs := [.localConeBound, .finiteInformationVelocity,
      .finiteGroupVelocity] }

def exponentialTailRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exponentialTailExtension,
    kind := .deferredExponentialTailRefinement,
    dependsOn := [],
    steps := [.stateExponentialTailSetup,
      .deferExponentialTailRefinement,
      .deriveExponentialTailConeResult,
      .stateExponentialTailInterpretationBridge,
      .deriveExponentialTailVelocity,
      .recordExponentialTailCalculationScope,
      .deriveExponentialTailResult],
    outputs := [.exponentialTailResult] }

def slowerTailRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .slowerTailAssessment,
    kind := .qualifiedSlowerTailRefinement,
    dependsOn := [],
    steps := [.stateSlowerTailSetup, .deferSlowerTailRefinement,
      .deriveSlowerTailDecreaseResult,
      .recordSlowerTailCalculationScope, .deriveSlowerTailAssessment],
    outputs := [.slowerTailAssessment] }

def velocityAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .velocityEstimateAssessment,
    kind := .crudeVelocityBoundAssessment,
    dependsOn := [.localCommutatorCone],
    steps := [.supplyVelocityUpperBoundCalculation,
      .deriveVelocityUpperBoundAssessment,
      .recordHierarchyConvergenceOpen,
      .deriveQualifiedVelocityAssessment],
    outputs := [.qualifiedVelocityAssessment] }

def quasiLocalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiLocalAsymptoticAbelianness,
    kind := .normDensityExtension,
    dependsOn := [.localCommutatorCone],
    steps := [.stateQuasiLocalSetup,
      .supplyQuasiLocalExtensionCalculation,
      .deriveQuasiLocalResult],
    outputs := [.quasiLocalResult] }

def gAbelianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gAbelianness,
    kind := .invariantMeanCompression,
    dependsOn := [.quasiLocalAsymptoticAbelianness],
    steps := [.stateInvariantRepresentationSetup,
      .supplyConeMeanCalculation, .supplyGAbelianInference,
      .deriveGAbelianResult],
    outputs := [.gAbelianResult] }

def decompositionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .invariantStateDecomposition,
    kind := .extremalStateDecomposition,
    dependsOn := [.gAbelianness],
    steps := [.stateDecompositionSetup,
      .supplyDecompositionTheorem, .deriveDecompositionResult],
    outputs := [.decompositionResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult,
    kind := .completePaperAssessment,
    dependsOn := [.quasiLocalDynamics, .localCommutatorCone,
      .exponentialTailExtension, .slowerTailAssessment,
      .velocityEstimateAssessment, .quasiLocalAsymptoticAbelianness,
      .gAbelianness, .invariantStateDecomposition],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dynamicsRoute, localConeRoute, exponentialTailRoute,
    slowerTailRoute, velocityAssessmentRoute, quasiLocalRoute,
    gAbelianRoute, decompositionRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Lieb-Robinson finite group velocity (1972)"
    sources :=
      [originalPaper "complete report 72/P.457"
        "authors' April 1972 primary-source report and published-paper version"]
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
      localConeRoute.dependsOn = [.quasiLocalDynamics] ∧
      exponentialTailRoute.dependsOn = [] ∧
      slowerTailRoute.dependsOn = [] ∧
      velocityAssessmentRoute.dependsOn = [.localCommutatorCone] ∧
      quasiLocalRoute.dependsOn = [.localCommutatorCone] ∧
      gAbelianRoute.dependsOn = [.quasiLocalAsymptoticAbelianness] ∧
      decompositionRoute.dependsOn = [.gAbelianness] ∧
      completeRoute.dependsOn = [.quasiLocalDynamics,
        .localCommutatorCone, .exponentialTailExtension,
        .slowerTailAssessment, .velocityEstimateAssessment,
        .quasiLocalAsymptoticAbelianness, .gAbelianness,
        .invariantStateDecomposition] := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDynamicsConstruction =
        some ([], .dynamicsConstruction) ∧
      argument.stepRule? .supplyBasisReductionCalculation =
        some ([], .basisReductionCalculation) ∧
      argument.stepRule? .supplyDifferentialInequalityCalculation =
        some ([], .differentialInequalityCalculation) ∧
      argument.stepRule? .supplyGreenFunctionCalculation =
        some ([], .greenFunctionCalculation) ∧
      argument.stepRule? .supplyContourEstimateCalculation =
        some ([], .contourEstimateCalculation) ∧
      argument.stepRule? .deferExponentialTailRefinement =
        some ([], .exponentialTailRefinement) ∧
      argument.stepRule? .deferSlowerTailRefinement =
        some ([], .slowerTailRefinement) ∧
      argument.stepRule? .supplyVelocityUpperBoundCalculation =
        some ([], .velocityUpperBoundCalculation) ∧
      argument.stepRule? .supplyQuasiLocalExtensionCalculation =
        some ([], .quasiLocalCalculation) ∧
      argument.stepRule? .supplyConeMeanCalculation =
        some ([], .coneMeanCalculation) ∧
      argument.stepRule? .supplyGAbelianInference =
        some ([], .gAbelianInference) ∧
      argument.stepRule? .supplyDecompositionTheorem =
        some ([], .decompositionTheorem) := by
  native_decide

theorem interpretation_scope_and_open_inputs_are_independent_hypotheses :
    argument.stepRule? .statePhysicalInterpretationBridge =
        some ([], .physicalInterpretationBridge) ∧
      argument.stepRule? .recordExactZeroScope =
        some ([], .exactZeroScope) ∧
      argument.stepRule? .stateExponentialTailInterpretationBridge =
        some ([], .exponentialTailInterpretationBridge) ∧
      argument.stepRule? .recordExponentialTailCalculationScope =
        some ([], .exponentialTailCalculationScope) ∧
      argument.stepRule? .recordSlowerTailCalculationScope =
        some ([], .slowerTailCalculationScope) ∧
      argument.stepRule? .recordHierarchyConvergenceOpen =
        some ([], .hierarchyConvergenceOpen) := by
  native_decide

theorem local_calculation_results_consume_selected_inputs :
    argument.stepRule? .deriveBasisReductionResult =
        some ([.localSetup, .basisReductionCalculation],
          .basisReductionResult) ∧
      argument.stepRule? .deriveDifferentialInequalityResult =
        some ([.localSetup, .basisReductionResult,
          .differentialInequalityCalculation],
            .differentialInequalityResult) ∧
      argument.stepRule? .deriveGreenFunctionResult =
        some ([.differentialInequalityResult,
          .greenFunctionCalculation], .greenFunctionResult) ∧
      argument.stepRule? .deriveContourEstimateResult =
        some ([.greenFunctionResult, .contourEstimateCalculation],
          .contourEstimateResult) ∧
      argument.stepRule? .assembleLocalConeBound =
        some ([.localSetup, .basisReductionResult,
          .differentialInequalityResult, .greenFunctionResult,
          .contourEstimateResult], .localConeBound) ∧
      argument.stepRule? .deriveFiniteInformationVelocity =
        some ([.contourEstimateResult, .physicalInterpretationBridge],
          .finiteInformationVelocity) ∧
      argument.stepRule? .deriveFiniteGroupVelocity =
        some ([.localConeBound, .finiteInformationVelocity,
          .exactZeroScope], .finiteGroupVelocity) := by
  native_decide

theorem tail_extensions_apply_qualified_independent_contracts :
    argument.stepRule? .deriveExponentialTailConeResult =
        some ([.exponentialTailSetup, .exponentialTailRefinement],
          .exponentialTailConeResult) ∧
      argument.stepRule? .deriveExponentialTailVelocity =
        some ([.exponentialTailConeResult,
          .exponentialTailInterpretationBridge],
            .exponentialTailVelocity) ∧
      argument.stepRule? .deriveExponentialTailResult =
        some ([.exponentialTailSetup, .exponentialTailConeResult,
          .exponentialTailVelocity, .exponentialTailCalculationScope],
            .exponentialTailResult) ∧
      argument.stepRule? .deriveSlowerTailDecreaseResult =
        some ([.slowerTailSetup, .slowerTailRefinement],
          .slowerTailDecreaseResult) ∧
      argument.stepRule? .deriveSlowerTailAssessment =
        some ([.slowerTailSetup, .slowerTailDecreaseResult,
          .slowerTailCalculationScope], .slowerTailAssessment) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .finiteGroupVelocity .deriveDynamicsResult ∧
      argument.ClaimReliesOnStep
        .qualifiedVelocityAssessment .deriveFiniteGroupVelocity ∧
        argument.ClaimReliesOnStep
          .quasiLocalResult .deriveFiniteGroupVelocity ∧
          argument.ClaimReliesOnStep
            .gAbelianResult .deriveQuasiLocalResult ∧
            argument.ClaimReliesOnStep
              .decompositionResult .deriveGAbelianResult ∧
              argument.ClaimReliesOnStep
                .completeResult .deriveDynamicsResult ∧
                argument.ClaimReliesOnStep
                  .completeResult .deriveFiniteGroupVelocity ∧
                  argument.ClaimReliesOnStep
                    .completeResult .deriveExponentialTailResult ∧
                    argument.ClaimReliesOnStep
                      .completeResult .deriveSlowerTailAssessment ∧
                      argument.ClaimReliesOnStep
                        .completeResult
                          .deriveQualifiedVelocityAssessment ∧
                        argument.ClaimReliesOnStep
                          .completeResult .deriveQuasiLocalResult ∧
                          argument.ClaimReliesOnStep
                            .completeResult .deriveGAbelianResult ∧
                            argument.ClaimReliesOnStep
                              .completeResult .deriveDecompositionResult := by
  native_decide

theorem dynamics_result_retains_imported_status :
    argument.ClaimReliesOnJustification
      .dynamicsResult .importedResult := by
  decide

theorem finite_velocity_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .finiteGroupVelocity .interpretiveInference := by
  decide

theorem exponential_tail_result_retains_deferred_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .exponentialTailResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .exponentialTailResult .interpretiveInference := by
  decide

theorem slower_tail_result_retains_deferred_status :
    argument.ClaimReliesOnJustification
      .slowerTailAssessment .deferredCalculation := by
  decide

theorem qualified_velocity_result_retains_open_status :
    argument.ClaimReliesOnJustification
      .qualifiedVelocityAssessment .openObligation := by
  decide

theorem g_abelian_result_retains_imported_mean_status :
    argument.ClaimReliesOnJustification
      .gAbelianResult .importedResult := by
  decide

theorem decomposition_result_retains_imported_status :
    argument.ClaimReliesOnJustification
      .decompositionResult .importedResult := by
  decide

theorem complete_result_retains_deferred_interpretive_and_open_scope :
    argument.ClaimReliesOnJustification
        .completeResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.LiebRobinson1972
