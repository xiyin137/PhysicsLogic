import PhysicsLogic.Logic.Route

/-!
# Parker 1969 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local semantics in `PhysicsLogic.Papers.Parker1969`. This graph records
no physical premise by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Parker1969

open PhysicsLogic.Logic

inductive Atom where
  | canonicalSetup
  | canonicalCalculation
  | canonicalResult
  | statisticsSetup
  | statisticsCalculation
  | statisticsResult
  | bogoliubovSetup
  | bogoliubovCalculation
  | bogoliubovValueFormula
  | bogoliubovParticleInterpretation
  | bogoliubovResult
  | particleContentInterpretation
  | particleContentRelativity
  | infiniteVolumeSetup
  | infiniteVolumeCalculation
  | infiniteVolumeResult
  | adiabaticSetup
  | adiabaticCalculation
  | adiabaticResult
  | particleDefinitionSetup
  | minimizationPostulate
  | particleDefinitionCalculation
  | physicalParticleSelection
  | particleDefinitionResult
  | radiationSetup
  | radiationCalculation
  | radiationResult
  | dustSetup
  | dustCalculation
  | dustResult
  | conformalSetup
  | conformalCalculation
  | conformalBoundedResult
  | conformalArbitraryExpansionInterpretation
  | conformalResult
  | feedbackSetup
  | feedbackHypotheses
  | feedbackCalculation
  | feedbackResult
  | presentUniverseSetup
  | presentUniverseApproximation
  | presentUniverseResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | canonicalSetup
  | canonicalCalculation
  | canonicalResult
  | statisticsSetup
  | statisticsCalculation
  | statisticsResult
  | bogoliubovSetup
  | bogoliubovCalculation
  | bogoliubovValueFormula
  | bogoliubovInterpretation
  | bogoliubovResult
  | particleContentInterpretation
  | particleContentRelativity
  | infiniteSetup
  | infiniteCalculation
  | infiniteResult
  | adiabaticSetup
  | adiabaticCalculation
  | adiabaticResult
  | particleSetup
  | minimizationPostulate
  | particleCalculation
  | particleSelection
  | particleResult
  | radiationSetup
  | radiationCalculation
  | radiationResult
  | dustSetup
  | dustCalculation
  | dustResult
  | conformalSetup
  | conformalCalculation
  | conformalBoundedResult
  | conformalInterpretation
  | conformalResult
  | feedbackSetup
  | feedbackHypotheses
  | feedbackCalculation
  | feedbackResult
  | presentSetup
  | presentApproximation
  | presentResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateCanonicalSetup
  | supplyCanonicalCalculation
  | deriveCanonicalResult
  | stateStatisticsSetup
  | supplyStatisticsCalculation
  | deriveStatisticsResult
  | stateBogoliubovSetup
  | supplyBogoliubovCalculation
  | deriveBogoliubovValueFormula
  | stateBogoliubovInterpretation
  | deriveBogoliubovResult
  | stateParticleContentInterpretation
  | deriveParticleContentRelativity
  | stateInfiniteSetup
  | supplyInfiniteCalculation
  | deriveInfiniteResult
  | stateAdiabaticSetup
  | supplyAdiabaticCalculation
  | deriveAdiabaticResult
  | stateParticleSetup
  | stateMinimizationPostulate
  | supplyParticleCalculation
  | derivePhysicalParticleSelection
  | deriveParticleResult
  | stateRadiationSetup
  | supplyRadiationCalculation
  | deriveRadiationResult
  | stateDustSetup
  | supplyDustCalculation
  | deriveDustResult
  | stateConformalSetup
  | supplyConformalCalculation
  | deriveConformalBoundedResult
  | stateConformalInterpretation
  | deriveConformalResult
  | stateFeedbackSetup
  | stateFeedbackHypotheses
  | supplyFeedbackCalculation
  | deriveFeedbackResult
  | statePresentSetup
  | supplyPresentApproximation
  | derivePresentResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | canonicalQuantization
  | spinStatistics
  | bogoliubovCreation
  | infiniteVolume
  | adiabaticInvariance
  | physicalParticleDefinition
  | descriptionRelativeParticleContent
  | radiationNoCreation
  | dustNoCreation
  | conformalNoCreation
  | heuristicFeedback
  | presentUniverseApproximation
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | canonicalCommutatorPropagation
  | continuityBasedStatisticsSelection
  | bogoliubovPairCreation
  | infiniteVolumeRepresentationChange
  | oscillatorAdiabaticArgument
  | minimizationBasedParticleDefinition
  | physicallySelectedParticleContent
  | radiationFriedmannNoCreation
  | dustFriedmannNoCreation
  | conformalFrequencyPreservation
  | heuristicCreationBackreaction
  | roughPresentEpochEstimate
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "L. Parker, Quantized Fields and Particle Creation in Expanding Universes. I, Physical Review 183, 1057-1068 (1969)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def equation
    (label page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("equation " ++ label ++ ", journal page " ++ page) description relation

def sectionRef
    (sectionName pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("section " ++ sectionName ++ ", journal pages " ++ pages)
      description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .canonicalSetup .canonicalSetup .setupPremise
      [sectionRef "A" "1057-1058"
        "place a neutral spin-zero field on an expanding Euclidean three-space background treated as an external metric"],
    paperClaim .canonicalCalculation .canonicalCalculation .intermediate
      [sectionRef "A" "1058-1060"
        "propagate the equal-time commutators with the mode equation and construct the Hamiltonian and momentum operators"
        .reconstructedStep],
    paperClaim .canonicalResult .canonicalResult .mainConclusion
      [journalPage "1060"
        "the bosonic canonical relations remain consistent at all times and the mode momentum redshifts as k/R"],

    paperClaim .statisticsSetup .statisticsSetup .setupPremise
      [sectionRef "B" "1060-1061"
        "compare bosonic and fermionic relations in a genuinely time-dependent expansion and impose physical continuity"],
    paperClaim .statisticsCalculation .statisticsCalculation .intermediate
      [journalPage "1061"
        "the fermionic anticommutator acquires a nonzero Bogoliubov correction and is not generally propagated"
        .reconstructedStep],
    paperClaim .statisticsResult .statisticsResult .mainConclusion
      [journalPage "1061"
        "continuity from expanding to static backgrounds selects boson commutators for the scalar field"],

    paperClaim .bogoliubovSetup .bogoliubovSetup .setupPremise
      [sectionRef "C" "1061-1062"
        "select the initial vacuum and compare initial with time-dependent mode operators"],
    paperClaim .bogoliubovCalculation .bogoliubovCalculation .intermediate
      [equation "(13), (28), (39)-(55)" "1058-1062"
        "calculate the selected Bogoliubov operator relation and hyperbolic coefficient parameterization, show the creation coefficient is nonzero, identify the selected-mode occupation with its squared norm in equation (52), establish positive occupation, and calculate vacuum overlap, pair probabilities, stimulation, and density"
        .reconstructedStep],
    paperClaim .bogoliubovValueFormula .bogoliubovValueFormula .intermediate
      [equation "(13)" "1058"
        "retain the selected annihilator as alpha-star times the old annihilator plus beta times the opposite-mode creator",
       equation "(39)-(40)" "1061"
        "retain the phase-hyperbolic coefficient parameterization and unitary implementation U(t) A_k U(t)^(-1)",
       equation "(28)" "1059"
        "retain the selected Bogoliubov norm difference |alpha| squared minus |beta| squared as one",
       equation "(52), (55)" "1062"
        "retain the selected occupation as |beta| squared and the infinite-volume density as the radial k-squared creation-norm integral"],
    paperClaim .bogoliubovInterpretation
      .bogoliubovParticleInterpretation .intermediate
      [journalPage "1062"
        "interpret positive represented occupation as particles produced from the initial vacuum"
        .normalizedStatement],
    paperClaim .bogoliubovResult .bogoliubovResult .mainConclusion
      [equation "(50)-(55)" "1062"
        "the selected operator and coefficient formulas remain retained while the number expectation is represented by a positive mode occupation equal to the creation-coefficient norm; this is interpreted as produced particles, which occur in opposite-momentum pairs, and density is the mode integral"],

    paperClaim .infiniteSetup .infiniteVolumeSetup .setupPremise
      [journalPage "1063"
        "take the infinite-volume limit with a nonzero produced density"],
    paperClaim .infiniteCalculation .infiniteVolumeCalculation .intermediate
      [equation "(56)" "1063"
        "evaluate the limiting vacuum overlap and finite-pair amplitudes"
        .reconstructedStep],
    paperClaim .infiniteResult .infiniteVolumeResult .mainConclusion
      [journalPage "1063"
        "the vacua become orthogonal and the particle Hilbert space is nonseparable in the infinite-volume limit"],

    paperClaim .adiabaticSetup .adiabaticSetup .setupPremise
      [equation "(57)-(58)" "1063"
        "restrict to a statically bounded expansion with static asymptotic particle operators"],
    paperClaim .adiabaticCalculation .adiabaticCalculation .intermediate
      [equation "(59)-(60)" "1063-1064"
        "apply the imported oscillator adiabatic invariant to the mode equation"
        .reconstructedStep],
    paperClaim .adiabaticResult .adiabaticResult .mainConclusion
      [journalPage "1064"
        "mode occupation is adiabatically invariant in the infinitely slow limit but generally changes in a finite expansion"],

    paperClaim .particleSetup .particleDefinitionSetup .setupPremise
      [sectionRef "E" "1064"
        "require integer-valued Hermitian number operators, the static limit, and a static-like measuring apparatus"],
    paperClaim .minimizationPostulate .minimizationPostulate .setupPremise
      [journalPage "1064"
        "postulate successive minimization of time derivatives of the number operator to remove particle-definition ambiguity"],
    paperClaim .particleCalculation .particleDefinitionCalculation .intermediate
      [sectionRef "E" "1064-1065"
        "apply the minimization postulate and compare it with instantaneous Hamiltonian diagonalization"
        .reconstructedStep],
    paperClaim .particleSelection .physicalParticleSelection .intermediate
      [journalPage "1065"
        "retain the minimization-selected physical particle operator separately from the diagonalization warning"],
    paperClaim .particleResult .particleDefinitionResult .mainConclusion
      [journalPage "1065"
        "combine the physical particle selection with the warning that general instantaneous diagonalization yields divergent density"],

    paperClaim .particleContentInterpretation .particleContentInterpretation
      .intermediate
      [journalPage "1063-1065"
        "the initial vacuum with produced particles is not a vacuum for the physically selected observation-time particle description; the selection is tied to static-like apparatus and the minimization postulate rather than arbitrary relabelling"
        .reconstructedStep],
    paperClaim .particleContentRelativity .particleContentRelativity
      .mainConclusion
      [journalPage "1063-1065"
        "the same scalar field state is vacuum in the initial description and has positive nonvacuum content in the physically selected observation-time description"
        .reconstructedStep],

    paperClaim .radiationSetup .radiationSetup .setupPremise
      [equation "(63)-(67)" "1065-1066"
        "take massless spin-zero particles and the radiation no-mixing scale-factor equation"],
    paperClaim .radiationCalculation .radiationCalculation .intermediate
      [equation "(65), (67)" "1065-1066"
        "show that the mixing source vanishes and identify the scale-factor equation with the radiation Friedmann equation"
        .reconstructedStep],
    paperClaim .radiationResult .radiationResult .mainConclusion
      [journalPage "1066"
        "a flat radiation-filled Friedmann universe creates precisely no massless minimally coupled spin-zero particles"],

    paperClaim .dustSetup .dustSetup .setupPremise
      [equation "(63), (66), (68)" "1065-1066"
        "take spin-zero particles in the infinite-mass limit and the dust no-mixing scale-factor equation"],
    paperClaim .dustCalculation .dustCalculation .intermediate
      [equation "(66), (68)" "1065-1066"
        "show that the mixing source vanishes and identify the scale-factor equation with the dust Friedmann equation"
        .reconstructedStep],
    paperClaim .dustResult .dustResult .mainConclusion
      [journalPage "1066"
        "a flat dust-filled Friedmann universe creates precisely no spin-zero particles in the infinite-mass limit"],

    paperClaim .conformalSetup .conformalSetup .setupPremise
      [sectionRef "H" "1067-1068"
        "take a massless nonzero-spin field with a conformally invariant covariant equation on the metric of form (1) with a statically bounded scale factor"],
    paperClaim .conformalCalculation .conformalCalculation .intermediate
      [equation "(69)-(79)" "1067-1068"
        "map the field equation to its Minkowski form and preserve the positive-negative frequency split for the statically bounded expansion"
        .reconstructedStep],
    paperClaim .conformalBoundedResult .conformalBoundedResult .intermediate
      [journalPage "1068"
        "the detailed frequency-split argument yields no creation for any statically bounded expansion"],
    paperClaim .conformalInterpretation
      .conformalArbitraryExpansionInterpretation .intermediate
      [journalPage "1068"
        "reconstruct the under-explained extension from the statically bounded result to the paper's broader regardless-of-form conclusion"
        .reconstructedStep],
    paperClaim .conformalResult .conformalResult .mainConclusion
      [journalPage "1068"
        "massless nonzero-spin particles are not created for arbitrary scale-factor evolution through the stated extension"],

    paperClaim .feedbackSetup .feedbackSetup .setupPremise
      [journalPage "1066"
        "consider radiation- and dust-dominated universes whose predominant species can be created"],
    paperClaim .feedbackHypotheses .feedbackHypotheses .setupPremise
      [journalPage "1066"
        "introduce hypotheses (A) and (B): long-time expansion minimizes creation and creation backreaction opposes its cause"],
    paperClaim .feedbackCalculation .feedbackCalculation .intermediate
      [sectionRef "F" "1066"
        "apply the two hypotheses to the massless and infinite-mass no-creation conditions without assuming a gravitational field equation"
        .reconstructedStep],
    paperClaim .feedbackResult .feedbackResult .mainConclusion
      [journalPage "1066"
        "the heuristic feedback argument selects the radiation and dust Friedmann forms without deriving Einstein's equations"],

    paperClaim .presentSetup .presentUniverseSetup .setupPremise
      [sectionRef "G" "1067"
        "assume a spatially flat dust-filled present expansion and the Hubble-wavelength relevance estimate"],
    paperClaim .presentApproximation .presentUniverseApproximation .intermediate
      [journalPage "1067"
        "use the rough infinite-mass approximation and the massless nonzero-spin no-creation result"
        .reconstructedStep],
    paperClaim .presentResult .presentUniverseResult .mainConclusion
      [journalPage "1067"
        "known massive-particle creation is negligible and only massless spin-zero creation may be significant at the present epoch"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete journal article"
        "assemble canonical, statistics, Bogoliubov, infinite-volume, adiabatic, particle-definition, no-creation, feedback, approximation, and conformal routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateCanonicalSetup, premises := [],
      conclusion := .canonicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCanonicalCalculation, premises := [],
      conclusion := .canonicalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCanonicalResult,
      premises := [.canonicalSetup, .canonicalCalculation],
      conclusion := .canonicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStatisticsSetup, premises := [],
      conclusion := .statisticsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStatisticsCalculation,
      premises := [],
      conclusion := .statisticsCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveStatisticsResult,
      premises := [.canonicalResult, .statisticsSetup,
        .statisticsCalculation],
      conclusion := .statisticsResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateBogoliubovSetup, premises := [],
      conclusion := .bogoliubovSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyBogoliubovCalculation,
      premises := [],
      conclusion := .bogoliubovCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveBogoliubovValueFormula,
      premises := [.canonicalResult, .bogoliubovSetup,
        .bogoliubovCalculation],
      conclusion := .bogoliubovValueFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .stateBogoliubovInterpretation,
      premises := [], conclusion := .bogoliubovInterpretation,
      inference := .introduce, justification := .interpretiveInference },
    { id := .deriveBogoliubovResult,
      premises := [.canonicalResult, .bogoliubovSetup,
        .bogoliubovCalculation, .bogoliubovValueFormula,
        .bogoliubovInterpretation],
      conclusion := .bogoliubovResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateInfiniteSetup, premises := [],
      conclusion := .infiniteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyInfiniteCalculation,
      premises := [],
      conclusion := .infiniteCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveInfiniteResult,
      premises := [.bogoliubovResult, .infiniteSetup,
        .infiniteCalculation],
      conclusion := .infiniteResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAdiabaticSetup, premises := [],
      conclusion := .adiabaticSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyAdiabaticCalculation, premises := [],
      conclusion := .adiabaticCalculation, inference := .transport,
      justification := .importedResult },
    { id := .deriveAdiabaticResult,
      premises := [.adiabaticSetup, .adiabaticCalculation],
      conclusion := .adiabaticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateParticleSetup, premises := [],
      conclusion := .particleSetup, inference := .introduce,
      justification := .definition },
    { id := .stateMinimizationPostulate, premises := [],
      conclusion := .minimizationPostulate, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyParticleCalculation,
      premises := [],
      conclusion := .particleCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePhysicalParticleSelection,
      premises := [.particleSetup, .minimizationPostulate,
        .particleCalculation],
      conclusion := .particleSelection, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveParticleResult,
      premises := [.particleSetup, .minimizationPostulate,
        .particleSelection, .particleCalculation],
      conclusion := .particleResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateParticleContentInterpretation,
      premises := [],
      conclusion := .particleContentInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveParticleContentRelativity,
      premises := [.canonicalResult, .bogoliubovSetup,
        .bogoliubovResult, .particleSelection,
        .particleContentInterpretation],
      conclusion := .particleContentRelativity,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateRadiationSetup, premises := [],
      conclusion := .radiationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyRadiationCalculation,
      premises := [],
      conclusion := .radiationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRadiationResult,
      premises := [.particleSelection, .radiationSetup,
        .radiationCalculation],
      conclusion := .radiationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDustSetup, premises := [],
      conclusion := .dustSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyDustCalculation,
      premises := [],
      conclusion := .dustCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveDustResult,
      premises := [.particleSelection, .dustSetup, .dustCalculation],
      conclusion := .dustResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateConformalSetup, premises := [],
      conclusion := .conformalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConformalCalculation, premises := [],
      conclusion := .conformalCalculation, inference := .transport,
      justification := .deferredCalculation },
    { id := .deriveConformalBoundedResult,
      premises := [.conformalSetup, .conformalCalculation],
      conclusion := .conformalBoundedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateConformalInterpretation,
      premises := [],
      conclusion := .conformalInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveConformalResult,
      premises := [.conformalBoundedResult, .conformalInterpretation],
      conclusion := .conformalResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateFeedbackSetup,
      premises := [],
      conclusion := .feedbackSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateFeedbackHypotheses, premises := [],
      conclusion := .feedbackHypotheses, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFeedbackCalculation,
      premises := [],
      conclusion := .feedbackCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFeedbackResult,
      premises := [.radiationResult, .dustResult,
        .feedbackSetup, .feedbackHypotheses,
        .feedbackCalculation],
      conclusion := .feedbackResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .statePresentSetup,
      premises := [],
      conclusion := .presentSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyPresentApproximation,
      premises := [],
      conclusion := .presentApproximation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .derivePresentResult,
      premises := [.dustResult, .conformalResult,
        .presentSetup, .presentApproximation],
      conclusion := .presentResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .assembleCompleteResult,
      premises := [.canonicalResult, .statisticsResult,
        .bogoliubovResult, .particleContentRelativity,
        .infiniteResult, .adiabaticResult,
        .particleResult, .radiationResult, .dustResult,
        .conformalResult, .feedbackResult, .presentResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateCanonicalSetup =>
      [sectionRef "A" "1057-1058" "state field, metric, and canonical setup"]
  | .supplyCanonicalCalculation =>
      [sectionRef "A" "1058-1060" "perform commutator propagation"
        .reconstructedStep]
  | .deriveCanonicalResult =>
      [journalPage "1060" "retain canonical propagation and momentum redshift"]
  | .stateStatisticsSetup =>
      [sectionRef "B" "1060-1061" "introduce continuity across the static limit"]
  | .supplyStatisticsCalculation =>
      [journalPage "1061" "calculate failure of fermionic propagation"
        .reconstructedStep]
  | .deriveStatisticsResult =>
      [journalPage "1061" "select boson statistics by physical continuity"]
  | .stateBogoliubovSetup =>
      [sectionRef "C" "1061-1062" "select the initial vacuum"]
  | .supplyBogoliubovCalculation =>
      [equation "(39)-(55)" "1061-1062"
        "calculate selected mixing, occupation representation, norm relation, positivity, and the remaining observables"
        .reconstructedStep]
  | .deriveBogoliubovValueFormula =>
      [equation "(28), (52), (55)" "1059, 1062"
        "project the normalization, occupation, and density value formulas"
        .reconstructedStep]
  | .stateBogoliubovInterpretation =>
      [journalPage "1062"
        "interpret positive represented occupation as particles produced from vacuum"
        .normalizedStatement]
  | .deriveBogoliubovResult =>
      [equation "(50)-(55)" "1062"
        "interpret the positive represented occupation as particle production and retain pair creation and density"]
  | .stateParticleContentInterpretation =>
      [journalPage "1063-1065"
        "relate the initial vacuum to the physically selected observation-time particle description"
        .reconstructedStep]
  | .deriveParticleContentRelativity =>
      [journalPage "1063-1065"
        "derive distinct vacuum status for the same field state under the initial and observation-time descriptions"
        .reconstructedStep]
  | .stateInfiniteSetup =>
      [journalPage "1063" "take nonzero density and infinite volume"]
  | .supplyInfiniteCalculation =>
      [equation "(56)" "1063" "calculate the limiting overlap"
        .reconstructedStep]
  | .deriveInfiniteResult =>
      [journalPage "1063" "retain orthogonality and nonseparability"]
  | .stateAdiabaticSetup =>
      [equation "(57)-(58)" "1063" "state static asymptotic conditions"]
  | .supplyAdiabaticCalculation =>
      [equation "(59)-(60)" "1063-1064" "invoke oscillator adiabatic invariance"
        .reconstructedStep]
  | .deriveAdiabaticResult =>
      [journalPage "1064" "distinguish adiabatic invariance from strict constancy"]
  | .stateParticleSetup =>
      [sectionRef "E" "1064" "state particle-operator requirements"]
  | .stateMinimizationPostulate =>
      [journalPage "1064" "introduce the minimization postulate"]
  | .supplyParticleCalculation =>
      [sectionRef "E" "1064-1065" "compare minimization with diagonalization"
        .reconstructedStep]
  | .derivePhysicalParticleSelection =>
      [journalPage "1065" "retain the minimization-selected operator"]
  | .deriveParticleResult =>
      [journalPage "1065" "retain the paper-local physical particle operator"]
  | .stateRadiationSetup =>
      [equation "(63)-(67)" "1065-1066" "state the massless radiation case"]
  | .supplyRadiationCalculation =>
      [equation "(65), (67)" "1065-1066" "calculate zero mixing"
        .reconstructedStep]
  | .deriveRadiationResult =>
      [journalPage "1066" "identify exact radiation-era no creation"]
  | .stateDustSetup =>
      [equation "(63), (66), (68)" "1065-1066" "state the infinite-mass dust case"]
  | .supplyDustCalculation =>
      [equation "(66), (68)" "1065-1066" "calculate zero mixing"
        .reconstructedStep]
  | .deriveDustResult =>
      [journalPage "1066" "identify exact infinite-mass dust-era no creation"]
  | .stateConformalSetup =>
      [sectionRef "H" "1067-1068"
        "state conformal massless-field setup on metric (1) with a statically bounded scale factor"]
  | .supplyConformalCalculation =>
      [equation "(69)-(79)" "1067-1068"
        "preserve the frequency split in the statically bounded case"
        .reconstructedStep]
  | .deriveConformalBoundedResult =>
      [journalPage "1068" "retain statically bounded no creation"]
  | .stateConformalInterpretation =>
      [journalPage "1068"
        "reconstruct the broader regardless-of-form extension"
        .reconstructedStep]
  | .deriveConformalResult =>
      [journalPage "1068" "apply the arbitrary-expansion extension"]
  | .stateFeedbackSetup =>
      [journalPage "1066" "select predominant particle regimes"]
  | .stateFeedbackHypotheses =>
      [journalPage "1066" "state hypotheses (A) and (B)"]
  | .supplyFeedbackCalculation =>
      [sectionRef "F" "1066" "apply the heuristic feedback argument"
        .reconstructedStep]
  | .deriveFeedbackResult =>
      [journalPage "1066" "retain the result as a heuristic selection"]
  | .statePresentSetup =>
      [sectionRef "G" "1067" "state present-epoch assumptions"]
  | .supplyPresentApproximation =>
      [journalPage "1067" "apply the rough infinite-mass estimate"
        .reconstructedStep]
  | .derivePresentResult =>
      [journalPage "1067" "retain the qualified present-epoch conclusion"]
  | .assembleCompleteResult =>
      [originalPaper "complete journal article"
        "assemble all twelve scoped physical routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def canonicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalQuantization, kind := .canonicalCommutatorPropagation,
    dependsOn := [],
    steps := [.stateCanonicalSetup, .supplyCanonicalCalculation,
      .deriveCanonicalResult],
    outputs := [.canonicalResult] }

def statisticsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinStatistics, kind := .continuityBasedStatisticsSelection,
    dependsOn := [.canonicalQuantization],
    steps := [.stateStatisticsSetup, .supplyStatisticsCalculation,
      .deriveStatisticsResult],
    outputs := [.statisticsResult] }

def bogoliubovRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bogoliubovCreation, kind := .bogoliubovPairCreation,
    dependsOn := [.canonicalQuantization],
    steps := [.stateBogoliubovSetup, .supplyBogoliubovCalculation,
      .deriveBogoliubovValueFormula,
      .stateBogoliubovInterpretation,
      .deriveBogoliubovResult],
    outputs := [.bogoliubovSetup, .bogoliubovValueFormula,
      .bogoliubovResult] }

def infiniteVolumeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteVolume, kind := .infiniteVolumeRepresentationChange,
    dependsOn := [.bogoliubovCreation],
    steps := [.stateInfiniteSetup, .supplyInfiniteCalculation,
      .deriveInfiniteResult],
    outputs := [.infiniteResult] }

def adiabaticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adiabaticInvariance, kind := .oscillatorAdiabaticArgument,
    dependsOn := [],
    steps := [.stateAdiabaticSetup, .supplyAdiabaticCalculation,
      .deriveAdiabaticResult],
    outputs := [.adiabaticResult] }

def particleDefinitionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalParticleDefinition,
    kind := .minimizationBasedParticleDefinition,
    dependsOn := [],
    steps := [.stateParticleSetup, .stateMinimizationPostulate,
      .supplyParticleCalculation, .derivePhysicalParticleSelection,
      .deriveParticleResult],
    outputs := [.particleSelection, .particleResult] }

def particleContentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .descriptionRelativeParticleContent,
    kind := .physicallySelectedParticleContent,
    dependsOn := [.bogoliubovCreation, .physicalParticleDefinition],
    steps := [.stateParticleContentInterpretation,
      .deriveParticleContentRelativity],
    outputs := [.particleContentRelativity] }

def radiationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .radiationNoCreation, kind := .radiationFriedmannNoCreation,
    dependsOn := [.physicalParticleDefinition],
    steps := [.stateRadiationSetup, .supplyRadiationCalculation,
      .deriveRadiationResult],
    outputs := [.radiationResult] }

def dustRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dustNoCreation, kind := .dustFriedmannNoCreation,
    dependsOn := [.physicalParticleDefinition],
    steps := [.stateDustSetup, .supplyDustCalculation,
      .deriveDustResult],
    outputs := [.dustResult] }

def conformalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conformalNoCreation, kind := .conformalFrequencyPreservation,
    dependsOn := [],
    steps := [.stateConformalSetup, .supplyConformalCalculation,
      .deriveConformalBoundedResult, .stateConformalInterpretation,
      .deriveConformalResult],
    outputs := [.conformalResult] }

def feedbackRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heuristicFeedback, kind := .heuristicCreationBackreaction,
    dependsOn := [.radiationNoCreation, .dustNoCreation],
    steps := [.stateFeedbackSetup, .stateFeedbackHypotheses,
      .supplyFeedbackCalculation, .deriveFeedbackResult],
    outputs := [.feedbackResult] }

def presentUniverseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .presentUniverseApproximation, kind := .roughPresentEpochEstimate,
    dependsOn := [.dustNoCreation, .conformalNoCreation],
    steps := [.statePresentSetup, .supplyPresentApproximation,
      .derivePresentResult],
    outputs := [.presentResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.canonicalQuantization, .spinStatistics,
      .bogoliubovCreation, .infiniteVolume, .adiabaticInvariance,
      .physicalParticleDefinition, .descriptionRelativeParticleContent,
      .radiationNoCreation, .dustNoCreation, .conformalNoCreation,
      .heuristicFeedback,
      .presentUniverseApproximation],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [canonicalRoute, statisticsRoute, bogoliubovRoute, infiniteVolumeRoute,
    adiabaticRoute, particleDefinitionRoute, particleContentRoute,
    radiationRoute, dustRoute, conformalRoute, feedbackRoute,
    presentUniverseRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Parker particle creation in expanding universes"
    sources :=
      [originalPaper "complete APS journal PDF"
        "original 12-page article archived with stable journal pagination"]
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
    canonicalRoute.dependsOn = [] ∧
      statisticsRoute.dependsOn = [.canonicalQuantization] ∧
      bogoliubovRoute.dependsOn = [.canonicalQuantization] ∧
      infiniteVolumeRoute.dependsOn = [.bogoliubovCreation] ∧
      adiabaticRoute.dependsOn = [] ∧
      particleDefinitionRoute.dependsOn = [] ∧
      particleContentRoute.dependsOn =
        [.bogoliubovCreation, .physicalParticleDefinition] ∧
      radiationRoute.dependsOn = [.physicalParticleDefinition] ∧
      dustRoute.dependsOn = [.physicalParticleDefinition] ∧
      conformalRoute.dependsOn = [] ∧
      feedbackRoute.dependsOn =
        [.radiationNoCreation, .dustNoCreation] ∧
      presentUniverseRoute.dependsOn =
        [.dustNoCreation, .conformalNoCreation] ∧
      completeRoute.dependsOn =
        [.canonicalQuantization, .spinStatistics,
          .bogoliubovCreation, .infiniteVolume, .adiabaticInvariance,
          .physicalParticleDefinition, .descriptionRelativeParticleContent,
          .radiationNoCreation, .dustNoCreation, .conformalNoCreation,
          .heuristicFeedback, .presentUniverseApproximation] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateStatisticsSetup =
        some ([], .statisticsSetup) ∧
      argument.stepRule? .stateBogoliubovSetup =
        some ([], .bogoliubovSetup) ∧
      argument.stepRule? .stateInfiniteSetup =
        some ([], .infiniteSetup) ∧
      argument.stepRule? .stateParticleSetup =
        some ([], .particleSetup) ∧
      argument.stepRule? .stateParticleContentInterpretation =
        some ([], .particleContentInterpretation) ∧
      argument.stepRule? .stateRadiationSetup =
        some ([], .radiationSetup) ∧
      argument.stepRule? .stateDustSetup =
        some ([], .dustSetup) ∧
      argument.stepRule? .stateConformalSetup =
        some ([], .conformalSetup) ∧
      argument.stepRule? .stateFeedbackSetup =
        some ([], .feedbackSetup) ∧
      argument.stepRule? .statePresentSetup =
        some ([], .presentSetup) := by
  native_decide

theorem canonical_statistics_bogoliubov_and_infinite_inputs_are_independent_hypotheses :
    argument.stepRule? .supplyCanonicalCalculation =
        some ([], .canonicalCalculation) ∧
      argument.stepRule? .supplyStatisticsCalculation =
        some ([], .statisticsCalculation) ∧
      argument.stepRule? .supplyBogoliubovCalculation =
        some ([], .bogoliubovCalculation) ∧
      argument.stepRule? .stateBogoliubovInterpretation =
        some ([], .bogoliubovInterpretation) ∧
      argument.stepRule? .supplyInfiniteCalculation =
        some ([], .infiniteCalculation) := by
  native_decide

theorem adiabatic_particle_and_no_creation_inputs_are_independent_hypotheses :
    argument.stepRule? .supplyAdiabaticCalculation =
        some ([], .adiabaticCalculation) ∧
      argument.stepRule? .stateMinimizationPostulate =
        some ([], .minimizationPostulate) ∧
      argument.stepRule? .supplyParticleCalculation =
        some ([], .particleCalculation) ∧
      argument.stepRule? .stateParticleContentInterpretation =
        some ([], .particleContentInterpretation) ∧
      argument.stepRule? .supplyRadiationCalculation =
        some ([], .radiationCalculation) ∧
      argument.stepRule? .supplyDustCalculation =
        some ([], .dustCalculation) := by
  native_decide

theorem conformal_feedback_and_present_inputs_are_independent_hypotheses :
    argument.stepRule? .supplyConformalCalculation =
        some ([], .conformalCalculation) ∧
      argument.stepRule? .stateConformalInterpretation =
        some ([], .conformalInterpretation) ∧
      argument.stepRule? .stateFeedbackHypotheses =
        some ([], .feedbackHypotheses) ∧
      argument.stepRule? .supplyFeedbackCalculation =
        some ([], .feedbackCalculation) ∧
      argument.stepRule? .supplyPresentApproximation =
        some ([], .presentApproximation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCanonicalResult =
        some
          ([.canonicalSetup, .canonicalCalculation],
            .canonicalResult) ∧
      argument.stepRule? .deriveStatisticsResult =
        some
          ([.canonicalResult, .statisticsSetup,
            .statisticsCalculation],
            .statisticsResult) ∧
      argument.stepRule? .deriveBogoliubovValueFormula =
        some
          ([.canonicalResult, .bogoliubovSetup,
            .bogoliubovCalculation],
            .bogoliubovValueFormula) ∧
      argument.stepRule? .deriveBogoliubovResult =
        some
          ([.canonicalResult, .bogoliubovSetup,
            .bogoliubovCalculation, .bogoliubovValueFormula,
            .bogoliubovInterpretation],
            .bogoliubovResult) ∧
      argument.stepRule? .deriveInfiniteResult =
        some
          ([.bogoliubovResult, .infiniteSetup,
            .infiniteCalculation],
            .infiniteResult) ∧
      argument.stepRule? .deriveAdiabaticResult =
        some
          ([.adiabaticSetup, .adiabaticCalculation],
            .adiabaticResult) := by
  native_decide

theorem particle_and_no_creation_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePhysicalParticleSelection =
        some
          ([.particleSetup, .minimizationPostulate,
            .particleCalculation],
            .particleSelection) ∧
      argument.stepRule? .deriveParticleResult =
        some
          ([.particleSetup, .minimizationPostulate,
            .particleSelection, .particleCalculation],
            .particleResult) ∧
      argument.stepRule? .deriveParticleContentRelativity =
        some
          ([.canonicalResult, .bogoliubovSetup,
            .bogoliubovResult, .particleSelection,
            .particleContentInterpretation],
            .particleContentRelativity) ∧
      argument.stepRule? .deriveRadiationResult =
        some
          ([.particleSelection, .radiationSetup,
            .radiationCalculation],
            .radiationResult) ∧
      argument.stepRule? .deriveDustResult =
        some
          ([.particleSelection, .dustSetup, .dustCalculation],
            .dustResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveConformalBoundedResult =
        some
          ([.conformalSetup, .conformalCalculation],
            .conformalBoundedResult) ∧
      argument.stepRule? .deriveConformalResult =
        some
          ([.conformalBoundedResult, .conformalInterpretation],
            .conformalResult) ∧
      argument.stepRule? .deriveFeedbackResult =
        some
          ([.radiationResult, .dustResult,
            .feedbackSetup, .feedbackHypotheses,
            .feedbackCalculation],
            .feedbackResult) ∧
      argument.stepRule? .derivePresentResult =
        some
          ([.dustResult, .conformalResult,
            .presentSetup, .presentApproximation],
            .presentResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some
          ([.canonicalResult, .statisticsResult,
            .bogoliubovResult, .particleContentRelativity,
            .infiniteResult, .adiabaticResult,
            .particleResult, .radiationResult, .dustResult,
            .conformalResult, .feedbackResult, .presentResult],
            .completeResult) := by
  native_decide

def early_dependent_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .statisticsResult .deriveCanonicalResult ∧
    argument.ClaimReliesOnStep
        .bogoliubovResult .deriveCanonicalResult ∧
    argument.ClaimReliesOnStep
        .infiniteResult .deriveBogoliubovResult

def particle_and_no_creation_routes_consume_certified_outputs : Prop :=
    argument.ClaimReliesOnStep
        .particleContentRelativity .deriveBogoliubovResult ∧
    argument.ClaimReliesOnStep
        .particleContentRelativity .derivePhysicalParticleSelection ∧
    argument.ClaimReliesOnStep
        .radiationResult .derivePhysicalParticleSelection ∧
    argument.ClaimReliesOnStep
        .dustResult .derivePhysicalParticleSelection

def late_dependent_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .feedbackResult .deriveRadiationResult ∧
    argument.ClaimReliesOnStep
        .feedbackResult .deriveDustResult ∧
    argument.ClaimReliesOnStep
        .presentResult .deriveDustResult ∧
    argument.ClaimReliesOnStep
        .presentResult .deriveConformalResult

private theorem early_dependent_routes_consume_certified_outputs_hold :
    early_dependent_routes_consume_certified_outputs := by
  unfold early_dependent_routes_consume_certified_outputs
  native_decide

private theorem
    particle_and_no_creation_routes_consume_certified_outputs_hold :
    particle_and_no_creation_routes_consume_certified_outputs := by
  unfold particle_and_no_creation_routes_consume_certified_outputs
  native_decide

private theorem late_dependent_routes_consume_certified_outputs_hold :
    late_dependent_routes_consume_certified_outputs := by
  unfold late_dependent_routes_consume_certified_outputs
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    early_dependent_routes_consume_certified_outputs ∧
      particle_and_no_creation_routes_consume_certified_outputs ∧
      late_dependent_routes_consume_certified_outputs := by
  exact
    ⟨early_dependent_routes_consume_certified_outputs_hold,
      particle_and_no_creation_routes_consume_certified_outputs_hold,
      late_dependent_routes_consume_certified_outputs_hold⟩

theorem particle_content_route_requires_physical_selection_without_rewriting_bogoliubov :
    particleContentRoute.dependsOn =
        [.bogoliubovCreation, .physicalParticleDefinition] ∧
      .physicalParticleDefinition ∉ bogoliubovRoute.dependsOn := by
  decide

theorem statistics_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .statisticsResult .interpretiveInference := by
  native_decide

theorem bogoliubov_result_retains_deferred_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .bogoliubovResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .bogoliubovResult .interpretiveInference := by
  native_decide

theorem particle_content_relativity_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .particleContentRelativity .interpretiveInference := by
  native_decide

theorem adiabatic_result_retains_imported_status :
    argument.ClaimReliesOnJustification
      .adiabaticResult .importedResult := by
  native_decide

theorem particle_result_retains_physical_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .particleResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .particleResult .interpretiveInference := by
  native_decide

theorem dust_result_retains_infinite_mass_approximation_status :
    argument.ClaimReliesOnJustification
      .dustResult .controlledApproximation := by
  native_decide

theorem conformal_arbitrary_result_retains_interpretive_extension_status :
    argument.ClaimReliesOnJustification
      .conformalResult .interpretiveInference := by
  native_decide

theorem feedback_result_retains_expectation_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .feedbackResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .feedbackResult .interpretiveInference := by
  native_decide

theorem present_result_retains_approximate_and_expected_status :
    argument.ClaimReliesOnJustification
        .presentResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .presentResult .authorExpectation := by
  native_decide

end PhysicsLogic.Papers.Parker1969
