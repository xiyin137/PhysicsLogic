import PhysicsLogic.Logic.Route

/-!
# Kochen-Specker 1967 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in
`PhysicsLogic.Papers.KochenSpecker1967`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KochenSpecker1967

open PhysicsLogic.Logic

inductive Atom where
  | statisticalOnlyCalculation
  | statisticalAdequacy
  | statisticalInsufficiency
  | functionalEmbeddingBridge
  | embeddingProducesColoringBridge
  | finiteObstructionExcludesEmbedding
  | spinOneReinterpretationExcluded
  | referenceContextsAvailable
  | finite117DirectionCalculation
  | contextIndependentValuesExcluded
  | spinOneOperatorRealization
  | rhombicFieldMeasurementBridge
  | physicalPredictionNoGo
  | experimentalQualificationCalculation
  | experimentalQualification
  | homomorphicRelationReduction
  | homomorphicImageProducesColoringBridge
  | commutativeImageExcluded
  | observableSplittingExcluded
  | spinHalfModelCalculation
  | positiveSpinHalfModel
  | individualExperimentProbabilityBridge
  | freeSpinStationarityCalculation
  | stationarityProbabilityPropagationBridge
  | sequentialExperimentProbabilityAdequacy
  | vonNeumannNoGoCalculation
  | vonNeumannExtraPremise
  | quantumLogicBridge
  | quantumLogicSeparation
deriving DecidableEq, Repr

inductive ClaimId where
  | statisticalCalculation
  | statisticalAdequacy
  | statisticalInsufficiency
  | embeddingBridge
  | embeddingColoringBridge
  | noEmbedding
  | noSpinOneReinterpretation
  | referenceAvailability
  | finiteCalculation
  | noContextIndependentValues
  | spinRealization
  | measurementBridge
  | physicalNoGo
  | experimentalStatusCalculation
  | experimentalQualification
  | homomorphicReduction
  | homomorphicImageColoringBridge
  | noCommutativeImage
  | noObservableSplitting
  | spinHalfCalculation
  | positiveSpinHalfModel
  | individualProbabilityBridge
  | freeSpinStationarity
  | probabilityPropagationBridge
  | sequentialProbabilityAdequacy
  | vonNeumannCalculation
  | vonNeumannPremise
  | logicBridge
  | logicSeparation
deriving DecidableEq, Repr

inductive StepId where
  | supplyStatisticalCalculation
  | exposeStatisticalAdequacy
  | rejectStatisticalCriterion
  | stateEmbeddingBridge
  | stateEmbeddingColoringBridge
  | deriveEmbeddingObstruction
  | excludeSpinOneReinterpretation
  | stateReferenceAvailability
  | supplyFiniteCalculation
  | excludeContextIndependentValues
  | supplySpinRealization
  | stateMeasurementBridge
  | derivePhysicalNoGo
  | supplyExperimentalStatus
  | retainExperimentalQualification
  | supplyHomomorphicReduction
  | stateHomomorphicImageColoringBridge
  | deriveCommutativeImageObstruction
  | excludeObservableSplitting
  | supplySpinHalfCalculation
  | establishPositiveSpinHalfModel
  | stateIndividualProbabilityBridge
  | supplyFreeSpinStationarity
  | stateProbabilityPropagationBridge
  | establishSequentialProbabilityAdequacy
  | supplyVonNeumannCalculation
  | identifyVonNeumannPremise
  | supplyQuantumLogicBridge
  | deriveQuantumLogicSeparation
deriving DecidableEq, Repr

inductive RouteId where
  | statisticalCriterion
  | partialAlgebraEmbedding
  | finiteProjectorObstruction
  | spinOnePhysicalRealization
  | experimentalStatus
  | homomorphicRelationObjection
  | spinHalfClassicalModel
  | vonNeumannCritique
  | quantumLogic
deriving DecidableEq, Repr

inductive RouteKind where
  | rejectedStatisticalCriterion
  | partialAlgebraNoGo
  | finiteColoringNoGo
  | experimentallyRealizedNoGo
  | qualifiedExperimentalStatus
  | rejectedObservableSplittingEscape
  | positiveRestrictedClassicalModel
  | rejectedUnrestrictedAdditivity
  | classicalQuantumLogicSeparation
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. Kochen and E. P. Specker, The Problem of Hidden Variables in Quantum Mechanics, Journal of Mathematics and Mechanics 17 (1967) 59-87"
    locator :=
      "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .statisticalCalculation .statisticalOnlyCalculation
      .intermediate
      [originalPaper 63
        "the product phase space reproduces every observable distribution"
        .reconstructedStep],
    paperClaim .statisticalAdequacy .statisticalAdequacy
      .intermediate
      [originalPaper 63
        "the product construction satisfies the statistical condition"],
    paperClaim .statisticalInsufficiency .statisticalInsufficiency
      .mainConclusion
      [originalPaper 63
        "independent random variables expose the insufficiency of statistical reproduction alone",
       originalPaper 64
        "a classical reinterpretation must also preserve functions of observables"],

    paperClaim .embeddingBridge .functionalEmbeddingBridge
      .setupPremise
      [originalPaper 64
        "function preservation induces the partial operations for commeasurable observables"
        .reconstructedStep,
       originalPaper 66
        "a successful hidden-state representation embeds the partial algebra in a commutative algebra"],
    paperClaim .embeddingColoringBridge .embeddingProducesColoringBridge
      .setupPremise
      [originalPaper 67
        "restriction of a commutative embedding to propositions supplies binary homomorphisms"
        .reconstructedStep,
       originalPaper 67
        "Theorem 0 characterizes Boolean embedding through binary homomorphisms"
        .reconstructedStep],
    paperClaim .noEmbedding .finiteObstructionExcludesEmbedding
      .intermediate
      [originalPaper 67
        "a hidden-variable embedding would induce binary homomorphisms on propositions"
        .reconstructedStep,
       originalPaper 70
        "the finite proposition algebra admits no binary homomorphism"
        .reconstructedStep],
    paperClaim .noSpinOneReinterpretation
      .spinOneReinterpretationExcluded .mainConclusion
      [originalPaper 74
        "the finite obstruction rules out the required classical reinterpretation for the spin-one system"],

    paperClaim .referenceAvailability .referenceContextsAvailable
      .setupPremise
      [originalPaper 67
        "every selected projector proposition occurs in a complete compatible Boolean context"
        .normalizedStatement],
    paperClaim .finiteCalculation .finite117DirectionCalculation
      .intermediate
      [originalPaper 68
        "Lemma 1 constructs the propagation gadget"
        .reconstructedStep,
       originalPaper 69
        "Lemma 2 realizes the 117-direction graph"
        .reconstructedStep,
       originalPaper 69
        "the selected family consists of 117 distinct normalized real three-dimensional rays with orthogonal Euclidean frames"
        .normalizedStatement,
       originalPaper 70
        "Theorem 1 proves that no exactly-one coloring exists"
        .reconstructedStep],
    paperClaim .noContextIndependentValues
      .contextIndependentValuesExcluded .mainConclusion
      [originalPaper 70
        "the finite partial Boolean algebra has no global binary valuation"],

    paperClaim .spinRealization .spinOneOperatorRealization
      .intermediate
      [originalPaper 71
        "the spin-one squared components commute for orthogonal directions"
        .reconstructedStep,
       originalPaper 71
        "three-dimensional spin matrices satisfy the angular-momentum commutators and squared-spin Casimir J_x^2 + J_y^2 + J_z^2 = 2 I"
        .reconstructedStep,
       originalPaper 71
        "the printed 1/sqrt(2) prefactor on J_z conflicts with its own stated unit spin-one spectrum and is not adopted as a physical assumption"
        .normalizedStatement,
       originalPaper 72
        "the Euclidean proposition algebra is embedded into spin-one propositions"
        .reconstructedStep,
       originalPaper 72
        "the displayed source proposition says the spin component is not 0; the shared exactly-one coloring selects the complementary zero projector I - J_alpha^2"
        .normalizedStatement,
       originalPaper 72
        "metastable orthohelium realizes principal quantum number n = 2, orbital angular momentum l = 0, and total spin s = 1"
        .directStatement],
    paperClaim .measurementBridge .rhombicFieldMeasurementBridge
      .setupPremise
      [originalPaper 72
        "the rhombic spin Hamiltonian has the squared components as functions"
        .reconstructedStep,
       originalPaper 72
        "H_s = a S_x^2 + b S_y^2 + c S_z^2 uses three distinct real coefficients and equation (8) reconstructs all three squared-spin observables as explicit Hamiltonian polynomials"
        .reconstructedStep,
       originalPaper 73
        "spectroscopy simultaneously determines the three squared spin components"
        .reconstructedStep,
       originalPaper 73
        "three distinct energy lines a+b, b+c, and c+a identify exactly one zero squared-spin component for each externally applied switchable rotatable field orientation"
        .normalizedStatement],
    paperClaim .physicalNoGo .physicalPredictionNoGo
      .mainConclusion
      [originalPaper 73
        "any simultaneous assignment fails for some one of the 117 orthogonal arrangements",
       originalPaper 74
        "the failing arrangement is experimentally testable in the combined system and apparatus"],
    paperClaim .experimentalStatusCalculation
      .experimentalQualificationCalculation .intermediate
      [originalPaper 73
        "related nickel-salt resonance experiments agree with the analogous spin-Hamiltonian calculation",
       originalPaper 73
        "the nickel crystal has a fixed field that cannot be switched on or off and cannot be rotated freely"
        .directStatement],
    paperClaim .experimentalQualification .experimentalQualification
      .mainConclusion
      [originalPaper 73
        "the proposed orthohelium experiment had probably not been carried out, while related experiments supported the expectation",
       originalPaper 73
        "fixed nickel-crystal evidence is not the proposed switchable and rotatable external-field orthohelium experiment"
        .normalizedStatement],

    paperClaim .homomorphicReduction .homomorphicRelationReduction
      .intermediate
      [originalPaper 74
        "Theorem 2 reduces a nontrivial homomorphic relation to a commutative homomorphic image"
        .reconstructedStep],
    paperClaim .homomorphicImageColoringBridge
      .homomorphicImageProducesColoringBridge .setupPremise
      [originalPaper 75
        "a commutative homomorphic image would again supply a binary proposition homomorphism"
        .reconstructedStep],
    paperClaim .noCommutativeImage .commutativeImageExcluded
      .intermediate
      [originalPaper 75
        "the finite obstruction excludes the resulting commutative image"
        .reconstructedStep],
    paperClaim .noObservableSplitting .observableSplittingExcluded
      .mainConclusion
      [originalPaper 75
        "splitting one quantum observable into several classical observables does not evade the obstruction"],

    paperClaim .spinHalfCalculation .spinHalfModelCalculation
      .intermediate
      [originalPaper 75
        "section 6 states the positive two-dimensional reconstruction problem",
       originalPaper 80
        "the Abel-equation calculation fixes the hidden-state density"
        .reconstructedStep,
       originalPaper 81
        "the sphere-and-disk model reproduces free electron-spin probabilities"],
    paperClaim .positiveSpinHalfModel .positiveSpinHalfModel
      .mainConclusion
      [originalPaper 81
        "the complete sphere-and-disk system is deterministic and classical",
       originalPaper 82
        "the model is a successful restricted hidden-variable reconstruction"],
    paperClaim .individualProbabilityBridge
      .individualExperimentProbabilityBridge .setupPremise
      [originalPaper 81
        "the preceding construction reproduces the probabilities and expectations of each free electron-spin experiment"
        .reconstructedStep],
    paperClaim .freeSpinStationarity
      .freeSpinStationarityCalculation .intermediate
      [originalPaper 81
        "every free electron-spin state in the model is stationary"],
    paperClaim .probabilityPropagationBridge
      .stationarityProbabilityPropagationBridge .setupPremise
      [originalPaper 81
        "stationarity keeps the probabilities constant in the time between experiments"
        .reconstructedStep],
    paperClaim .sequentialProbabilityAdequacy
      .sequentialExperimentProbabilityAdequacy .mainConclusion
      [originalPaper 81
        "conditions I and II cover individual experiments but not temporal propagation",
       originalPaper 81
        "free-spin stationarity closes the between-experiment probability gap"],

    paperClaim .vonNeumannCalculation .vonNeumannNoGoCalculation
      .intermediate
      [originalPaper 81
        "the spectral and unrestricted linearity conditions imply the no-go result"
        .reconstructedStep,
       originalPaper 82
        "Theorem 3 applies even to the two-dimensional operator algebra"
        .reconstructedStep],
    paperClaim .vonNeumannPremise .vonNeumannExtraPremise
      .mainConclusion
      [originalPaper 82
        "the explicit classical model shows that unrestricted additivity for noncommuting observables is not necessary"],

    paperClaim .logicBridge .quantumLogicBridge
      .intermediate
      [originalPaper 84
        "Theorem 4 connects Boolean embedding properties with meaningful classical tautologies"
        .reconstructedStep],
    paperClaim .logicSeparation .quantumLogicSeparation
      .mainConclusion
      [originalPaper 86
        "the finite obstruction yields a classical tautology refutable by a meaningful quantum substitution"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .supplyStatisticalCalculation, premises := [],
      conclusion := .statisticalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .exposeStatisticalAdequacy,
      premises := [.statisticalCalculation],
      conclusion := .statisticalAdequacy,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .rejectStatisticalCriterion,
      premises := [.statisticalCalculation, .statisticalAdequacy],
      conclusion := .statisticalInsufficiency,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateEmbeddingBridge, premises := [],
      conclusion := .embeddingBridge, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateEmbeddingColoringBridge, premises := [],
      conclusion := .embeddingColoringBridge, inference := .introduce,
      justification := .importedResult },

    { id := .stateReferenceAvailability, premises := [],
      conclusion := .referenceAvailability, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFiniteCalculation, premises := [],
      conclusion := .finiteCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .excludeContextIndependentValues,
      premises := [.referenceAvailability, .finiteCalculation],
      conclusion := .noContextIndependentValues,
      inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveEmbeddingObstruction,
      premises := [.finiteCalculation, .embeddingColoringBridge],
      conclusion := .noEmbedding, inference := .computation,
      justification := .paperDerivation },
    { id := .excludeSpinOneReinterpretation,
      premises := [.embeddingBridge, .noEmbedding],
      conclusion := .noSpinOneReinterpretation,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .supplySpinRealization, premises := [],
      conclusion := .spinRealization, inference := .computation,
      justification := .paperDerivation },
    { id := .stateMeasurementBridge, premises := [],
      conclusion := .measurementBridge, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .derivePhysicalNoGo,
      premises := [.finiteCalculation, .spinRealization,
        .measurementBridge],
      conclusion := .physicalNoGo,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyExperimentalStatus, premises := [],
      conclusion := .experimentalStatusCalculation,
      inference := .computation,
      justification := .importedResult },
    { id := .retainExperimentalQualification,
      premises := [.experimentalStatusCalculation],
      conclusion := .experimentalQualification,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyHomomorphicReduction, premises := [],
      conclusion := .homomorphicReduction, inference := .computation,
      justification := .paperDerivation },
    { id := .stateHomomorphicImageColoringBridge, premises := [],
      conclusion := .homomorphicImageColoringBridge,
      inference := .introduce,
      justification := .importedResult },
    { id := .deriveCommutativeImageObstruction,
      premises := [.finiteCalculation, .homomorphicImageColoringBridge],
      conclusion := .noCommutativeImage, inference := .computation,
      justification := .paperDerivation },
    { id := .excludeObservableSplitting,
      premises := [.homomorphicReduction, .noCommutativeImage],
      conclusion := .noObservableSplitting,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .supplySpinHalfCalculation, premises := [],
      conclusion := .spinHalfCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishPositiveSpinHalfModel,
      premises := [.spinHalfCalculation],
      conclusion := .positiveSpinHalfModel,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateIndividualProbabilityBridge, premises := [],
      conclusion := .individualProbabilityBridge,
      inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyFreeSpinStationarity, premises := [],
      conclusion := .freeSpinStationarity,
      inference := .computation,
      justification := .paperDerivation },
    { id := .stateProbabilityPropagationBridge, premises := [],
      conclusion := .probabilityPropagationBridge,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .establishSequentialProbabilityAdequacy,
      premises := [.spinHalfCalculation, .individualProbabilityBridge,
        .freeSpinStationarity, .probabilityPropagationBridge],
      conclusion := .sequentialProbabilityAdequacy,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyVonNeumannCalculation,
      premises := [],
      conclusion := .vonNeumannCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .identifyVonNeumannPremise,
      premises := [.spinHalfCalculation, .vonNeumannCalculation],
      conclusion := .vonNeumannPremise,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .supplyQuantumLogicBridge, premises := [],
      conclusion := .logicBridge, inference := .introduce,
      justification := .importedResult },
    { id := .deriveQuantumLogicSeparation,
      premises := [.finiteCalculation, .logicBridge],
      conclusion := .logicSeparation,
      inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .supplyStatisticalCalculation =>
      [originalPaper 63 "construct the product hidden-state space"
        .reconstructedStep]
  | .exposeStatisticalAdequacy =>
      [originalPaper 63 "evaluate each marginal probability"
        .reconstructedStep]
  | .rejectStatisticalCriterion =>
      [originalPaper 64 "compare independent variables with functional relations"
        .reconstructedStep]
  | .stateEmbeddingBridge =>
      [originalPaper 66 "translate preserved partial operations into a commutative embedding"
        .reconstructedStep]
  | .stateEmbeddingColoringBridge =>
      [originalPaper 67 "restrict an embedding to binary proposition homomorphisms"
        .reconstructedStep]
  | .deriveEmbeddingObstruction =>
      [originalPaper 67 "restrict an embedding to binary proposition values"
        .reconstructedStep,
       originalPaper 70 "apply the finite coloring contradiction"
        .reconstructedStep]
  | .excludeSpinOneReinterpretation =>
      [originalPaper 74 "combine the necessary embedding criterion with its obstruction"
        .reconstructedStep]
  | .stateReferenceAvailability =>
      [originalPaper 67 "select one complete compatible context for every proposition"
        .reconstructedStep]
  | .supplyFiniteCalculation =>
      [originalPaper 68 "construct the finite orthogonality gadgets"
        .reconstructedStep,
       originalPaper 69 "retain 117 distinct normalized real rays and their orthogonal Euclidean frames"
        .normalizedStatement,
       originalPaper 70 "propagate values to contradiction"
        .reconstructedStep]
  | .excludeContextIndependentValues =>
      [originalPaper 70 "read Theorem 1 as a global valuation obstruction"
        .reconstructedStep]
  | .supplySpinRealization =>
      [originalPaper 71 "calculate the spin-one operator relations"
        .reconstructedStep,
       originalPaper 72 "embed the finite propositions in the physical system"
        .reconstructedStep,
       originalPaper 72 "retain n = 2, l = 0, s = 1, and translate the source nonzero-spin proposition to its complementary zero-spin coloring projector"
        .normalizedStatement]
  | .stateMeasurementBridge =>
      [originalPaper 72 "retain the distinct-coefficient rhombic Hamiltonian and all three equation (8) squared-spin reconstruction polynomials"
        .reconstructedStep,
       originalPaper 73 "use the rhombic field to jointly measure one orthogonal triple"
        .reconstructedStep,
       originalPaper 73 "read the three distinct energy lines and their exactly-one-zero squared-spin outcomes"
        .normalizedStatement]
  | .derivePhysicalNoGo =>
      [originalPaper 73 "select the failed triple for an arbitrary prediction"
        .reconstructedStep,
       originalPaper 74 "turn it into an apparatus-and-system test"
        .reconstructedStep]
  | .supplyExperimentalStatus =>
      [originalPaper 73 "compare the proposed orthohelium test with nickel-salt resonance evidence"
        .reconstructedStep,
       originalPaper 73 "distinguish the switchable rotatable external field from the fixed non-switchable non-rotatable nickel crystal field"
        .normalizedStatement]
  | .retainExperimentalQualification =>
      [originalPaper 73 "record that the direct test had probably not been performed"
        .normalizedStatement]
  | .supplyHomomorphicReduction =>
      [originalPaper 74 "quotient the generated commutative algebra by the relation ideal"
        .reconstructedStep]
  | .stateHomomorphicImageColoringBridge =>
      [originalPaper 75 "restrict the commutative image to a binary proposition homomorphism"
        .reconstructedStep]
  | .deriveCommutativeImageObstruction =>
      [originalPaper 75 "reuse the finite proposition obstruction"
        .reconstructedStep]
  | .excludeObservableSplitting =>
      [originalPaper 75 "apply Theorem 2 to the splitting objection"
        .reconstructedStep]
  | .supplySpinHalfCalculation =>
      [originalPaper 76 "construct hemisphere-valued observables"
        .reconstructedStep,
       originalPaper 80 "solve for the rotationally symmetric density"
        .reconstructedStep]
  | .establishPositiveSpinHalfModel =>
      [originalPaper 81 "interpret the sphere, disk, particle, and projection"
        .reconstructedStep]
  | .stateIndividualProbabilityBridge =>
      [originalPaper 81 "read conditions I and II as probabilities for each individual experiment"
        .reconstructedStep]
  | .supplyFreeSpinStationarity =>
      [originalPaper 81 "use stationarity of every free-spin state"
        .directStatement]
  | .stateProbabilityPropagationBridge =>
      [originalPaper 81 "infer constancy of probabilities between experiments from stationarity"
        .reconstructedStep]
  | .establishSequentialProbabilityAdequacy =>
      [originalPaper 81 "combine individual-experiment agreement with between-experiment constancy"
        .reconstructedStep]
  | .supplyVonNeumannCalculation =>
      [originalPaper 81 "derive multiplicativity from unrestricted linearity"
        .reconstructedStep,
       originalPaper 82 "apply the two-projection counterexample"
        .reconstructedStep]
  | .identifyVonNeumannPremise =>
      [originalPaper 82 "compare the no-go criterion with the explicit classical model"
        .reconstructedStep]
  | .supplyQuantumLogicBridge =>
      [originalPaper 84 "apply the embedding-validity correspondence"
        .reconstructedStep]
  | .deriveQuantumLogicSeparation =>
      [originalPaper 86 "construct the finite classical tautology"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def statisticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .statisticalCriterion,
    kind := .rejectedStatisticalCriterion,
    dependsOn := [],
    steps := [.supplyStatisticalCalculation, .exposeStatisticalAdequacy,
      .rejectStatisticalCriterion],
    outputs := [.statisticalAdequacy, .statisticalInsufficiency] }

def embeddingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .partialAlgebraEmbedding,
    kind := .partialAlgebraNoGo,
    dependsOn := [.finiteProjectorObstruction],
    steps := [.stateEmbeddingBridge, .stateEmbeddingColoringBridge,
      .deriveEmbeddingObstruction,
      .excludeSpinOneReinterpretation],
    outputs := [.noSpinOneReinterpretation] }

def finiteRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteProjectorObstruction,
    kind := .finiteColoringNoGo,
    dependsOn := [],
    steps := [.stateReferenceAvailability, .supplyFiniteCalculation,
      .excludeContextIndependentValues],
    outputs := [.referenceAvailability, .finiteCalculation,
      .noContextIndependentValues] }

def physicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinOnePhysicalRealization,
    kind := .experimentallyRealizedNoGo,
    dependsOn := [.finiteProjectorObstruction],
    steps := [.supplySpinRealization, .stateMeasurementBridge,
      .derivePhysicalNoGo],
    outputs := [.physicalNoGo] }

def experimentalStatusRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentalStatus,
    kind := .qualifiedExperimentalStatus,
    dependsOn := [],
    steps := [.supplyExperimentalStatus,
      .retainExperimentalQualification],
    outputs := [.experimentalQualification] }

def splittingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .homomorphicRelationObjection,
    kind := .rejectedObservableSplittingEscape,
    dependsOn := [.finiteProjectorObstruction],
    steps := [.supplyHomomorphicReduction,
      .stateHomomorphicImageColoringBridge,
      .deriveCommutativeImageObstruction, .excludeObservableSplitting],
    outputs := [.noObservableSplitting] }

def spinHalfRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinHalfClassicalModel,
    kind := .positiveRestrictedClassicalModel,
    dependsOn := [],
    steps := [.supplySpinHalfCalculation,
      .establishPositiveSpinHalfModel,
      .stateIndividualProbabilityBridge,
      .supplyFreeSpinStationarity,
      .stateProbabilityPropagationBridge,
      .establishSequentialProbabilityAdequacy],
    outputs := [.spinHalfCalculation, .positiveSpinHalfModel,
      .sequentialProbabilityAdequacy] }

def vonNeumannRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vonNeumannCritique,
    kind := .rejectedUnrestrictedAdditivity,
    dependsOn := [.spinHalfClassicalModel],
    steps := [.supplyVonNeumannCalculation,
      .identifyVonNeumannPremise],
    outputs := [.vonNeumannPremise] }

def logicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumLogic,
    kind := .classicalQuantumLogicSeparation,
    dependsOn := [.finiteProjectorObstruction],
    steps := [.supplyQuantumLogicBridge,
      .deriveQuantumLogicSeparation],
    outputs := [.logicSeparation] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [statisticalRoute, finiteRoute, embeddingRoute, physicalRoute,
    experimentalStatusRoute, splittingRoute, spinHalfRoute,
    vonNeumannRoute, logicRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Kochen and Specker's 1967 finite hidden-variable obstruction"
    sources :=
      [originalPaper 59 "complete original article, pp. 59-87"]
    claims := claims
    steps := steps
    mainConclusion := .physicalNoGo }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    statisticalRoute.dependsOn = [] ∧
      finiteRoute.dependsOn = [] ∧
      embeddingRoute.dependsOn = [.finiteProjectorObstruction] ∧
      physicalRoute.dependsOn = [.finiteProjectorObstruction] ∧
      experimentalStatusRoute.dependsOn = [] ∧
      splittingRoute.dependsOn = [.finiteProjectorObstruction] ∧
      spinHalfRoute.dependsOn = [] ∧
      vonNeumannRoute.dependsOn = [.spinHalfClassicalModel] ∧
      logicRoute.dependsOn = [.finiteProjectorObstruction] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds statisticalRoute = [] ∧
      routedArgument.routeDependencyIds finiteRoute = [] ∧
      routedArgument.routeDependencyIds embeddingRoute =
        [.finiteProjectorObstruction] ∧
      routedArgument.routeDependencyIds physicalRoute =
        [.finiteProjectorObstruction] ∧
      routedArgument.routeDependencyIds experimentalStatusRoute = [] ∧
      routedArgument.routeDependencyIds splittingRoute =
        [.finiteProjectorObstruction] ∧
      routedArgument.routeDependencyIds spinHalfRoute = [] ∧
      routedArgument.routeDependencyIds vonNeumannRoute =
        [.spinHalfClassicalModel] ∧
      routedArgument.routeDependencyIds logicRoute =
        [.finiteProjectorObstruction] := by
  decide

-- Implication-shaped calculations and physical bridges are source contracts.
-- The result steps below apply them to the selected predecessor claims.
theorem local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyStatisticalCalculation =
        some ([], .statisticalCalculation) ∧
      argument.stepRule? .stateEmbeddingBridge =
        some ([], .embeddingBridge) ∧
      argument.stepRule? .stateEmbeddingColoringBridge =
        some ([], .embeddingColoringBridge) ∧
      argument.stepRule? .stateReferenceAvailability =
        some ([], .referenceAvailability) ∧
      argument.stepRule? .supplyFiniteCalculation =
        some ([], .finiteCalculation) ∧
      argument.stepRule? .supplySpinRealization =
        some ([], .spinRealization) ∧
      argument.stepRule? .stateMeasurementBridge =
        some ([], .measurementBridge) ∧
      argument.stepRule? .supplyExperimentalStatus =
        some ([], .experimentalStatusCalculation) ∧
      argument.stepRule? .supplyHomomorphicReduction =
        some ([], .homomorphicReduction) ∧
      argument.stepRule? .stateHomomorphicImageColoringBridge =
        some ([], .homomorphicImageColoringBridge) ∧
      argument.stepRule? .supplySpinHalfCalculation =
        some ([], .spinHalfCalculation) ∧
      argument.stepRule? .stateIndividualProbabilityBridge =
        some ([], .individualProbabilityBridge) ∧
      argument.stepRule? .supplyFreeSpinStationarity =
        some ([], .freeSpinStationarity) ∧
      argument.stepRule? .stateProbabilityPropagationBridge =
        some ([], .probabilityPropagationBridge) ∧
      argument.stepRule? .supplyVonNeumannCalculation =
        some ([], .vonNeumannCalculation) ∧
      argument.stepRule? .supplyQuantumLogicBridge =
        some ([], .logicBridge) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .exposeStatisticalAdequacy =
        some ([.statisticalCalculation], .statisticalAdequacy) ∧
      argument.stepRule? .rejectStatisticalCriterion =
        some ([.statisticalCalculation, .statisticalAdequacy],
          .statisticalInsufficiency) ∧
      argument.stepRule? .excludeContextIndependentValues =
        some ([.referenceAvailability, .finiteCalculation],
          .noContextIndependentValues) ∧
      argument.stepRule? .deriveEmbeddingObstruction =
        some ([.finiteCalculation, .embeddingColoringBridge],
          .noEmbedding) ∧
      argument.stepRule? .excludeSpinOneReinterpretation =
        some ([.embeddingBridge, .noEmbedding],
          .noSpinOneReinterpretation) ∧
      argument.stepRule? .derivePhysicalNoGo =
        some ([.finiteCalculation, .spinRealization,
          .measurementBridge], .physicalNoGo) ∧
      argument.stepRule? .retainExperimentalQualification =
        some ([.experimentalStatusCalculation],
          .experimentalQualification) ∧
      argument.stepRule? .deriveCommutativeImageObstruction =
        some ([.finiteCalculation, .homomorphicImageColoringBridge],
          .noCommutativeImage) ∧
      argument.stepRule? .excludeObservableSplitting =
        some ([.homomorphicReduction, .noCommutativeImage],
          .noObservableSplitting) ∧
      argument.stepRule? .establishPositiveSpinHalfModel =
        some ([.spinHalfCalculation], .positiveSpinHalfModel) ∧
      argument.stepRule? .establishSequentialProbabilityAdequacy =
        some ([.spinHalfCalculation, .individualProbabilityBridge,
          .freeSpinStationarity, .probabilityPropagationBridge],
          .sequentialProbabilityAdequacy) ∧
      argument.stepRule? .identifyVonNeumannPremise =
        some ([.spinHalfCalculation, .vonNeumannCalculation],
          .vonNeumannPremise) ∧
      argument.stepRule? .deriveQuantumLogicSeparation =
        some ([.finiteCalculation, .logicBridge],
          .logicSeparation) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem finite_no_go_retains_paper_calculation :
    argument.ClaimReliesOnJustification
      .noContextIndependentValues .paperDerivation := by decide

theorem physical_no_go_retains_measurement_bridge :
    argument.ClaimReliesOnJustification
      .physicalNoGo .physicalPrinciple := by decide

theorem sequential_probability_route_retains_stationarity_bridge :
    argument.ClaimReliesOnJustification
      .sequentialProbabilityAdequacy .physicalPrinciple := by decide

theorem quantum_logic_route_retains_imported_model_theory :
    argument.ClaimReliesOnJustification
      .logicSeparation .importedResult := by decide

end PhysicsLogic.Papers.KochenSpecker1967
