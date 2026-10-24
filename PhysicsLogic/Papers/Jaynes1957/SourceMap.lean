import PhysicsLogic.Logic.Route

/-!
# Jaynes 1957 Source Map

This auxiliary module records paper order, provenance, and epistemic status
for both parts of Jaynes's 1957 program. The proposition-valued physics is in
`PhysicsLogic.Papers.Jaynes1957`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace PhysicsLogic.Papers.Jaynes1957

open PhysicsLogic.Logic

inductive Atom where
  | maximumEntropySetup
  | maximumEntropyConstraintFormula
  | shannonUniquenessCalculation
  | shannonEntropyFormula
  | constrainedOptimizationCalculation
  | maximumEntropyResult
  | canonicalSetup
  | canonicalCalculation
  | canonicalFormula
  | canonicalScope
  | canonicalResult
  | macroscopicSetup
  | broadDistributionAssessment
  | macroscopicUniformityBridge
  | sharpFailureAssessment
  | macroscopicResult
  | conjugacySetup
  | conjugacyCalculation
  | thermometerSetup
  | thermometerFactorization
  | entropyDictionary
  | thermodynamicResult
  | polarizationSetup
  | polarizationCalculation
  | polarizationMechanismScope
  | polarizationResult
  | densityMatrixSetup
  | densityPredictionCalculation
  | candidateArrayProbabilityCalculation
  | orthogonalEntropyCalculation
  | densityMatrixResult
  | complementaritySetup
  | complementarityArgument
  | complementarityResult
  | quantumMaximumEntropySetup
  | quantumMaximumEntropyCalculation
  | quantumMaximumEntropyResult
  | unitarySetup
  | unitaryEntropyCalculation
  | informationDiscardingSetup
  | subjectiveHCalculation
  | informationLossInterpretation
  | informationLossResult
  | informationGameSetup
  | informationTransferOrder
  | informationGameResult
  | stepRelaxationSetup
  | stepRelaxationCalculation
  | stepThermalScope
  | stepRelaxationResult
  | exactHistoryDependence
  | stochasticMarkovSetup
  | markovCalculation
  | markovResult
  | dephasingSetup
  | exactDephasingCalculation
  | resetComparison
  | dephasingResult
  | perturbativeRateSetup
  | semiclassicalRateCalculation
  | quantumBathSetup
  | quantumBathCalculation
  | quantumBathScope
  | perturbativeRateResult
  | reducedPredictionSetup
  | reducedMeanCalculation
  | reducedReliabilityScope
  | reducedPredictionResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | maxSetup
  | maxConstraintFormula
  | shannonCalculation
  | shannonEntropyFormula
  | optimizationCalculation
  | maxResult
  | canonicalSetup
  | canonicalCalculation
  | canonicalFormula
  | canonicalScope
  | canonicalResult
  | macroSetup
  | broadAssessment
  | uniformityBridge
  | failureAssessment
  | macroResult
  | conjugacySetup
  | conjugacyCalculation
  | thermometerSetup
  | factorizationCalculation
  | entropyDictionary
  | thermodynamicResult
  | polarizationSetup
  | polarizationCalculation
  | polarizationScope
  | polarizationResult
  | densitySetup
  | densityPrediction
  | candidateArrayProbability
  | orthogonalEntropy
  | densityResult
  | complementaritySetup
  | complementarityArgument
  | complementarityResult
  | quantumSetup
  | quantumCalculation
  | quantumResult
  | unitarySetup
  | unitaryCalculation
  | discardingSetup
  | hCalculation
  | lossInterpretation
  | lossResult
  | gameSetup
  | transferOrder
  | gameResult
  | stepSetup
  | stepCalculation
  | stepScope
  | stepResult
  | historyDependence
  | markovSetup
  | markovCalculation
  | markovResult
  | dephasingSetup
  | dephasingCalculation
  | resetComparison
  | dephasingResult
  | rateSetup
  | semiclassicalCalculation
  | quantumBathSetup
  | quantumBathCalculation
  | quantumBathScope
  | rateResult
  | reducedSetup
  | reducedCalculation
  | reducedScope
  | reducedResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMaximumEntropySetup
  | stateMaximumEntropyConstraintFormula
  | supplyShannonCalculation
  | deriveShannonEntropyFormula
  | supplyOptimizationCalculation
  | deriveMaximumEntropyResult
  | stateCanonicalSetup
  | supplyCanonicalCalculation
  | deriveCanonicalFormula
  | retainCanonicalScope
  | deriveCanonicalResult
  | stateMacroscopicSetup
  | assessBroadDistribution
  | supplyUniformityBridge
  | assessSharpFailure
  | deriveMacroscopicResult
  | stateConjugacySetup
  | supplyConjugacyCalculation
  | stateThermometerSetup
  | supplyFactorizationCalculation
  | supplyEntropyDictionary
  | deriveThermodynamicResult
  | statePolarizationSetup
  | supplyPolarizationCalculation
  | retainPolarizationScope
  | derivePolarizationResult
  | stateDensitySetup
  | supplyDensityPrediction
  | calculateCandidateArrayProbability
  | supplyOrthogonalEntropy
  | deriveDensityResult
  | stateComplementaritySetup
  | supplyComplementarityArgument
  | deriveComplementarityResult
  | stateQuantumSetup
  | supplyQuantumCalculation
  | deriveQuantumResult
  | stateUnitarySetup
  | supplyUnitaryCalculation
  | stateDiscardingSetup
  | supplyHCalculation
  | retainLossInterpretation
  | deriveLossResult
  | stateGameSetup
  | retainTransferOrder
  | deriveGameResult
  | stateStepSetup
  | supplyStepCalculation
  | retainStepScope
  | deriveStepResult
  | supplyHistoryDependence
  | stateMarkovSetup
  | supplyMarkovCalculation
  | deriveMarkovResult
  | stateDephasingSetup
  | supplyDephasingCalculation
  | supplyResetComparison
  | deriveDephasingResult
  | stateRateSetup
  | supplySemiclassicalCalculation
  | stateQuantumBathSetup
  | supplyQuantumBathCalculation
  | retainQuantumBathScope
  | deriveRateResult
  | stateReducedSetup
  | supplyReducedCalculation
  | retainReducedScope
  | deriveReducedResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | maximumEntropyInference
  | canonicalInference
  | macroscopicPrediction
  | thermodynamicDictionary
  | rotationalPolarization
  | densityMatrixRepresentation
  | statisticalComplementarity
  | quantumMaximumEntropy
  | informationLoss
  | informationGame
  | stepRelaxation
  | markovApproximation
  | exactDephasing
  | perturbativeRates
  | reducedPrediction
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | constrainedStatisticalInference
  | equilibriumInference
  | macroscopicTypicalityAndDiagnosis
  | thermodynamicInterpretation
  | generalizedEnsemblePrediction
  | densityMatrixRepresentation
  | probabilityInterpretation
  | quantumStatisticalInference
  | informationLossBound
  | temporalCompletenessObstruction
  | spectralRelaxation
  | controlledMarkovApproximation
  | exactDephasingBenchmark
  | perturbativeRateApproximation
  | reducedObservablePrediction
  | qualifiedProgramAssembly
deriving DecidableEq, Repr

def originalPartI
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. T. Jaynes, Information Theory and Statistical Mechanics, Physical Review 106 (1957) 620-630"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def originalPartII
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. T. Jaynes, Information Theory and Statistical Mechanics. II, Physical Review 108 (1957) 171-190"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .maxSetup .maximumEntropySetup .setupPremise
      [originalPartI 621
        "section 2 specifies partial expectation information and Shannon's three consistency conditions"],
    paperClaim .maxConstraintFormula .maximumEntropyConstraintFormula
      .setupPremise
      [originalPartI 621
        "equations (2.1) and (2.2) state the finite expectation constraint and probability normalization"],
    paperClaim .shannonCalculation .shannonUniquenessCalculation .intermediate
      [originalPartI 630
        "Appendix A derives the Shannon form up to a positive scale from continuity, monotonicity, and composition"
        .reconstructedStep],
    paperClaim .shannonEntropyFormula .shannonEntropyFormula .intermediate
      [originalPartI 622
        "equation (2.3) gives S(p) = -K sum_i p_i log p_i with positive K"],
    paperClaim .optimizationCalculation .constrainedOptimizationCalculation
      .intermediate
      [originalPartI 622
        "equations (2.8)-(2.13) perform the constrained entropy maximization"
        .reconstructedStep],
    paperClaim .maxResult .maximumEntropyResult .mainConclusion
      [originalPartI 623
        "the maximizing assignment is the least biased representation and excludes no possibility absent contrary information"],

    paperClaim .canonicalSetup .canonicalSetup .setupPremise
      [originalPartI 623
        "section 3 selects enumerated energy levels and an observed mean energy"],
    paperClaim .canonicalCalculation .canonicalCalculation .intermediate
      [originalPartI 623
        "the one-constraint maximum-entropy calculation supplies the canonical exponential and partition relations"
        .reconstructedStep],
    paperClaim .canonicalFormula .canonicalFormula .intermediate
      [originalPartI 623
        "equations (2.4), (2.6), and (2.7) give the state weight, normalization multiplier, and finite partition sum"],
    paperClaim .canonicalScope .canonicalScope .intermediate
      [originalPartI 624
        "equilibrium inference uses observed constants, while equations of motion remain necessary for time-dependent prediction"],
    paperClaim .canonicalResult .canonicalResult .mainConclusion
      [originalPartI 624
        "canonical statistical mechanics is recovered as inference conditional on the physical state enumeration"],

    paperClaim .macroSetup .macroscopicSetup .setupPremise
      [originalPartI 625
        "section 4 considers sharp macroscopic predictions from broad microscopic assignments"],
    paperClaim .broadAssessment .broadDistributionAssessment .intermediate
      [originalPartI 626
        "a broad probability distribution means that no definite experimental conclusion is licensed"],
    paperClaim .uniformityBridge .macroscopicUniformityBridge .intermediate
      [originalPartI 627
        "macroscopic uniformity among overwhelmingly many weighted states supplies objective predictive content"
        .reconstructedStep],
    paperClaim .failureAssessment .sharpFailureAssessment .evidence
      [originalPartI 627
        "failure of a sharp prediction is evidence that the physical enumeration omitted states or constraints"],
    paperClaim .macroResult .macroscopicResult .mainConclusion
      [originalPartII 172
        "predictable and reproducible phenomena coincide only relative to the known physical state space and its macroscopic uniformity"],

    paperClaim .conjugacySetup .conjugacySetup .setupPremise
      [originalPartI 627
        "section 5 treats all constrained measurable quantities symmetrically"],
    paperClaim .conjugacyCalculation .conjugacyCalculation .intermediate
      [originalPartI 627
        "equations (5.1)-(5.3) identify Lagrange multipliers as statistical conjugates"
        .reconstructedStep],
    paperClaim .thermometerSetup .thermometerSetup .setupPremise
      [originalPartI 628
        "heat bath, thermal contact, and thermometer require macroscopically dense levels, no independently varying bath parameter, energy-only exchange, weak interaction, and calibration"],
    paperClaim .factorizationCalculation .thermometerFactorization .intermediate
      [originalPartI 628
        "equations (5.4)-(5.10) retain Z=Z1 Z2, p_ij=p_i p_j, S_joint=S1+S2, and lambda=dS2/d<E2>=1/T"
        .reconstructedStep],
    paperClaim .entropyDictionary .entropyDictionary .intermediate
      [originalPartI 624
        "equations (3.1)-(3.4) identify thermodynamic entropy with information-theory entropy only in the selected statistical-mechanical dictionary"],
    paperClaim .thermodynamicResult .thermodynamicResult .mainConclusion
      [originalPartI 628
        "the thermometer transfers a conjugate parameter while factorization removes the need to retain its detailed state"],

    paperClaim .polarizationSetup .polarizationSetup .setupPremise
      [originalPartI 629
        "a nuclear spin with degenerate energy levels exchanges angular momentum, but not energy, with a rotating environment in zero applied magnetic field"],
    paperClaim .polarizationCalculation .polarizationCalculation .intermediate
      [originalPartI 629
        "equations (5.12)-(5.17) retain beta=1/(kT), lambda=-hbar omega/(kT), Z_spin=sum_m exp(-lambda m), and <m>=-(1/2)tanh(lambda/2)"
        .reconstructedStep],
    paperClaim .polarizationScope .polarizationMechanismScope .intermediate
      [originalPartI 629
        "the prediction is made without reference to a mechanism causing the polarization"],
    paperClaim .polarizationResult .polarizationResult .mainConclusion
      [originalPartI 629
        "rotation predicts the stated nuclear polarization in the generalized ensemble"],

    paperClaim .densitySetup .densityMatrixSetup .setupPremise
      [originalPartII 172
        "section 7 represents knowledge by weighted arrays of possible pure states"],
    paperClaim .densityPrediction .densityPredictionCalculation .intermediate
      [originalPartII 173
        "equations (7.2)-(7.9) retain normalized pure-state arrays, rho_ab=sum_i w_i a_ia a_ib*, distinct decompositions, and density-matrix expectation and measurement probabilities"
        .reconstructedStep],
    paperClaim .candidateArrayProbability
      .candidateArrayProbabilityCalculation .intermediate
      [originalPartII 173
        "equations (7.12)-(7.13) calculate the candidate minimal-array weight and measurement probability"
        .reconstructedStep,
       originalPartII 174
        "the array weight is no smaller than the measurement probability, with equality exactly for a density-matrix eigenstate"
        .reconstructedStep],
    paperClaim .orthogonalEntropy .orthogonalEntropyCalculation .intermediate
      [originalPartII 174
        "the orthogonal array minimizes array entropy and yields minus the trace of rho log rho"
        .reconstructedStep],
    paperClaim .densityResult .densityMatrixResult .mainConclusion
      [originalPartII 174
        "many distinct arrays share one density matrix even though its orthogonal resolution is entropy-minimal"],

    paperClaim .complementaritySetup .complementaritySetup .setupPremise
      [originalPartII 174
        "section 8 defines experiment-relative sufficiency and system-relative completeness"],
    paperClaim .complementarityArgument .complementarityArgument .intermediate
      [originalPartII 175
        "section 9 compares complete correlated-system prediction with verifiable restricted repeated-trial probabilities"
        .reconstructedStep],
    paperClaim .complementarityResult .complementarityResult .mainConclusion
      [originalPartII 176
        "empirical verifiability and complete density-matrix prediction are declared incompatible"],

    paperClaim .quantumSetup .quantumMaximumEntropySetup .setupPremise
      [originalPartII 176
        "section 10 supplies expectation values of possibly noncommuting operators"],
    paperClaim .quantumCalculation .quantumMaximumEntropyCalculation .intermediate
      [originalPartII 176
        "equations (10.1)-(10.10) maximize von Neumann entropy under operator constraints"
        .reconstructedStep],
    paperClaim .quantumResult .quantumMaximumEntropyResult .mainConclusion
      [originalPartII 177
        "the exponential density matrix and direct-product factorization handle the selected noncommuting information together"],

    paperClaim .unitarySetup .unitarySetup .setupPremise
      [originalPartII 179
        "section 12 evolves each known Hamiltonian branch unitarily"],
    paperClaim .unitaryCalculation .unitaryEntropyCalculation .intermediate
      [originalPartII 179
        "unitary similarity leaves von Neumann entropy unchanged"
        .reconstructedStep],
    paperClaim .discardingSetup .informationDiscardingSetup .setupPremise
      [originalPartII 177
        "section 11 removes coherences or subsystem correlations when they are irrelevant to selected predictions"],
    paperClaim .hCalculation .subjectiveHCalculation .intermediate
      [originalPartII 178
        "equations (11.3)-(11.5) retain partial-trace marginals, their product replacement, preserved additive means, erased correlations, and additive increased entropy"
        .reconstructedStep,
       originalPartII 179
        "equation (12.6) and Appendix A bound entropy after averaging over unknown unitary perturbations"
        .reconstructedStep],
    paperClaim .lossInterpretation .informationLossInterpretation .intermediate
      [originalPartII 178
        "entropy increase is interpreted as lost predictive information, not as nonunitary microscopic dynamics"],
    paperClaim .lossResult .informationLossResult .mainConclusion
      [originalPartII 180
        "the subjective H theorem holds in both time directions and does not imply temporal monotonicity"],

    paperClaim .gameSetup .informationGameSetup .setupPremise
      [originalPartII 180
        "section 13 transfers only an instantaneous density matrix between successive observers"],
    paperClaim .transferOrder .informationTransferOrder .intermediate
      [originalPartII 181
        "the entropy ordering follows the order of information transfer rather than chronological time"],
    paperClaim .gameResult .informationGameResult .mainConclusion
      [originalPartII 181
        "lost correlations between perturbations and array components make one density matrix insufficient for temporal prediction"],

    paperClaim .stepSetup .stepRelaxationSetup .setupPremise
      [originalPartII 182
        "section 14 repeatedly interrupts and reselects perturbations, producing a sequence of mixing maps"],
    paperClaim .stepCalculation .stepRelaxationCalculation .intermediate
      [originalPartII 182
        "the spectral argument distinguishes a unique unit-modulus mode from additional persistent modes"
        .reconstructedStep],
    paperClaim .stepScope .stepThermalScope .intermediate
      [originalPartII 171
        "the semiclassical maximally mixed limit is distinguished from finite-temperature Boltzmann equilibrium"],
    paperClaim .stepResult .stepRelaxationResult .mainConclusion
      [originalPartII 183
        "entropy converges while the limiting retained information depends on the unit-modulus spectrum"],

    paperClaim .historyDependence .exactHistoryDependence .setupPremise
      [originalPartII 189
        "exact evolution depends on conditions throughout the previous interval and not only on the current density matrix"],
    paperClaim .markovSetup .stochasticMarkovSetup .setupPremise
      [originalPartII 184
        "section 15 assumes a weak stationary stochastic perturbation with short correlation time and an intermediate coarse step"],
    paperClaim .markovCalculation .markovCalculation .intermediate
      [originalPartII 184
        "equations (15.6)-(15.9) replace exact history dependence by an approximate composition law and rate equation"
        .reconstructedStep],
    paperClaim .markovResult .markovResult .mainConclusion
      [originalPartII 184
        "local relaxation equations are controlled approximations, not general exact dynamical laws"],

    paperClaim .dephasingSetup .dephasingSetup .setupPremise
      [originalPartII 184
        "section 16 selects a Gaussian perturbation commuting with the unperturbed Hamiltonian"],
    paperClaim .dephasingCalculation .exactDephasingCalculation .intermediate
      [originalPartII 185
        "equations (16.2)-(16.11) exactly preserve populations and damp coherences"
        .reconstructedStep],
    paperClaim .resetComparison .resetComparison .intermediate
      [originalPartII 186
        "the exact and repeated-reset solutions show that correlation removal can slow relaxation and inject false information"
        .reconstructedStep],
    paperClaim .dephasingResult .dephasingResult .mainConclusion
      [originalPartII 186
        "the solvable dephasing model exposes the direction of the reset-approximation error"],

    paperClaim .rateSetup .perturbativeRateSetup .setupPremise
      [originalPartII 186
        "section 17 adds second-order perturbation theory and secular or short-correlation conditions"],
    paperClaim .semiclassicalCalculation .semiclassicalRateCalculation
      .intermediate
      [originalPartII 188
        "equations (17.17)-(17.20) yield approximate symmetric rates only under the declared spectral conditions"
        .reconstructedStep],
    paperClaim .quantumBathSetup .quantumBathSetup .setupPremise
      [originalPartII 189
        "the surroundings are next treated as a quantum heat bath"],
    paperClaim .quantumBathCalculation .quantumBathCalculation .intermediate
      [originalPartII 189
        "a Boltzmann quantum bath gives unequal rates and a finite-temperature Boltzmann limit in the stated approximation"
        .reconstructedStep],
    paperClaim .quantumBathScope .quantumBathScope .intermediate
      [originalPartII 171
        "the more rigorous quantum-electrodynamic treatment is explicitly deferred to a later paper"],
    paperClaim .rateResult .perturbativeRateResult .mainConclusion
      [originalPartII 189
        "semiclassical symmetric rates and quantum-bath thermalization have different assumptions and scope"],

    paperClaim .reducedSetup .reducedPredictionSetup .setupPremise
      [originalPartII 189
        "the conclusion considers a globally sharp additive magnetic moment and a one-spin projection"],
    paperClaim .reducedCalculation .reducedMeanCalculation .intermediate
      [originalPartII 189
        "linearity of the trace makes the projected subsystem means sum exactly to the global mean even with correlations"
        .reconstructedStep],
    paperClaim .reducedScope .reducedReliabilityScope .intermediate
      [originalPartII 190
        "the reduced density matrix alone does not reveal the reliability established by the global sharp distribution"],
    paperClaim .reducedResult .reducedPredictionResult .mainConclusion
      [originalPartII 190
        "subsystem projection preserves the additive mean while discarding reliability information"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPartI 630
        "part I concludes that maximum entropy is a method of reasoning rather than a law of dynamics",
       originalPartII 189
        "part II concludes the first stage while retaining approximation and deferred quantum-bath scope"]
  ]

def rawStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus) :
    ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification }

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    rawStep .stateMaximumEntropySetup [] .maxSetup
      .introduce .physicalPrinciple,
    rawStep .stateMaximumEntropyConstraintFormula []
      .maxConstraintFormula .introduce .physicalPrinciple,
    rawStep .supplyShannonCalculation [] .shannonCalculation
      .computation .importedResult,
    rawStep .deriveShannonEntropyFormula
      [.maxSetup, .shannonCalculation]
      .shannonEntropyFormula .logicalComposition .paperDerivation,
    rawStep .supplyOptimizationCalculation []
      .optimizationCalculation .computation .importedResult,
    rawStep .deriveMaximumEntropyResult
      [.maxSetup, .maxConstraintFormula, .shannonCalculation,
        .shannonEntropyFormula, .optimizationCalculation]
      .maxResult .logicalComposition .paperDerivation,

    rawStep .stateCanonicalSetup [.maxResult] .canonicalSetup
      .introduce .physicalPrinciple,
    rawStep .supplyCanonicalCalculation []
      .canonicalCalculation .computation .paperDerivation,
    rawStep .deriveCanonicalFormula
      [.canonicalSetup, .canonicalCalculation]
      .canonicalFormula .logicalComposition .paperDerivation,
    rawStep .retainCanonicalScope [] .canonicalScope
      .transport .interpretiveInference,
    rawStep .deriveCanonicalResult
      [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
        .canonicalScope]
      .canonicalResult .logicalComposition .paperDerivation,

    rawStep .stateMacroscopicSetup [.maxResult] .macroSetup
      .introduce .physicalPrinciple,
    rawStep .assessBroadDistribution [] .broadAssessment
      .transport .interpretiveInference,
    rawStep .supplyUniformityBridge [] .uniformityBridge
      .transport .physicalPrinciple,
    rawStep .assessSharpFailure []
      .failureAssessment .evidentialSupport .interpretiveInference,
    rawStep .deriveMacroscopicResult
      [.macroSetup, .broadAssessment, .uniformityBridge, .failureAssessment]
      .macroResult .logicalComposition .paperDerivation,

    rawStep .stateConjugacySetup [.maxResult] .conjugacySetup
      .introduce .physicalPrinciple,
    rawStep .supplyConjugacyCalculation []
      .conjugacyCalculation .computation .paperDerivation,
    rawStep .stateThermometerSetup [.canonicalResult] .thermometerSetup
      .introduce .physicalPrinciple,
    rawStep .supplyFactorizationCalculation []
      .factorizationCalculation .computation .paperDerivation,
    rawStep .supplyEntropyDictionary []
      .entropyDictionary .transport .interpretiveInference,
    rawStep .deriveThermodynamicResult
      [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
        .factorizationCalculation, .entropyDictionary]
      .thermodynamicResult .logicalComposition .paperDerivation,

    rawStep .statePolarizationSetup [.thermodynamicResult]
      .polarizationSetup .introduce .physicalPrinciple,
    rawStep .supplyPolarizationCalculation []
      .polarizationCalculation .computation .paperDerivation,
    rawStep .retainPolarizationScope []
      .polarizationScope .transport .interpretiveInference,
    rawStep .derivePolarizationResult
      [.polarizationSetup, .polarizationCalculation, .polarizationScope]
      .polarizationResult .logicalComposition .paperDerivation,

    rawStep .stateDensitySetup [] .densitySetup
      .introduce .physicalPrinciple,
    rawStep .supplyDensityPrediction [] .densityPrediction
      .computation .paperDerivation,
    rawStep .calculateCandidateArrayProbability []
      .candidateArrayProbability .computation .paperDerivation,
    rawStep .supplyOrthogonalEntropy [] .orthogonalEntropy
      .computation .importedResult,
    rawStep .deriveDensityResult
      [.densitySetup, .densityPrediction, .candidateArrayProbability,
        .orthogonalEntropy]
      .densityResult .logicalComposition .paperDerivation,

    rawStep .stateComplementaritySetup [.densityResult]
      .complementaritySetup .introduce .physicalPrinciple,
    rawStep .supplyComplementarityArgument []
      .complementarityArgument .transport .interpretiveInference,
    rawStep .deriveComplementarityResult
      [.complementaritySetup, .complementarityArgument]
      .complementarityResult .logicalComposition .paperDerivation,

    rawStep .stateQuantumSetup [.densityResult] .quantumSetup
      .introduce .physicalPrinciple,
    rawStep .supplyQuantumCalculation [] .quantumCalculation
      .computation .paperDerivation,
    rawStep .deriveQuantumResult [.quantumSetup, .quantumCalculation]
      .quantumResult .logicalComposition .paperDerivation,

    rawStep .stateUnitarySetup [.densityResult] .unitarySetup
      .introduce .physicalPrinciple,
    rawStep .supplyUnitaryCalculation [] .unitaryCalculation
      .computation .importedResult,
    rawStep .stateDiscardingSetup [.densityResult] .discardingSetup
      .introduce .physicalPrinciple,
    rawStep .supplyHCalculation [] .hCalculation
      .computation .importedResult,
    rawStep .retainLossInterpretation []
      .lossInterpretation .transport .interpretiveInference,
    rawStep .deriveLossResult
      [.unitarySetup, .unitaryCalculation, .discardingSetup, .hCalculation,
        .lossInterpretation]
      .lossResult .logicalComposition .paperDerivation,

    rawStep .stateGameSetup [.lossResult] .gameSetup
      .introduce .paperDerivation,
    rawStep .retainTransferOrder [] .transferOrder
      .transport .interpretiveInference,
    rawStep .deriveGameResult [.gameSetup, .transferOrder]
      .gameResult .obstruction .paperDerivation,

    rawStep .stateStepSetup [.lossResult] .stepSetup
      .introduce .physicalPrinciple,
    rawStep .supplyStepCalculation [] .stepCalculation
      .computation .paperDerivation,
    rawStep .retainStepScope [] .stepScope
      .transport .interpretiveInference,
    rawStep .deriveStepResult [.stepSetup, .stepCalculation, .stepScope]
      .stepResult .logicalComposition .paperDerivation,

    rawStep .supplyHistoryDependence [.gameResult] .historyDependence
      .obstruction .paperDerivation,
    rawStep .stateMarkovSetup [] .markovSetup
      .introduce .physicalPrinciple,
    rawStep .supplyMarkovCalculation [] .markovCalculation
      .approximation .controlledApproximation,
    rawStep .deriveMarkovResult
      [.historyDependence, .markovSetup, .markovCalculation]
      .markovResult .logicalComposition .controlledApproximation,

    rawStep .stateDephasingSetup [.markovResult] .dephasingSetup
      .introduce .physicalPrinciple,
    rawStep .supplyDephasingCalculation []
      .dephasingCalculation .computation .paperDerivation,
    rawStep .supplyResetComparison []
      .resetComparison .approximation .controlledApproximation,
    rawStep .deriveDephasingResult
      [.dephasingSetup, .dephasingCalculation, .resetComparison]
      .dephasingResult .logicalComposition .paperDerivation,

    rawStep .stateRateSetup [.markovResult] .rateSetup
      .introduce .physicalPrinciple,
    rawStep .supplySemiclassicalCalculation []
      .semiclassicalCalculation .approximation .controlledApproximation,
    rawStep .stateQuantumBathSetup [.thermodynamicResult]
      .quantumBathSetup .introduce .physicalPrinciple,
    rawStep .supplyQuantumBathCalculation []
      .quantumBathCalculation .approximation .controlledApproximation,
    rawStep .retainQuantumBathScope []
      .quantumBathScope .obstruction .openObligation,
    rawStep .deriveRateResult
      [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
        .quantumBathCalculation, .quantumBathScope]
      .rateResult .logicalComposition .controlledApproximation,

    rawStep .stateReducedSetup [.complementarityResult] .reducedSetup
      .introduce .physicalPrinciple,
    rawStep .supplyReducedCalculation [] .reducedCalculation
      .computation .paperDerivation,
    rawStep .retainReducedScope [] .reducedScope
      .transport .interpretiveInference,
    rawStep .deriveReducedResult
      [.reducedSetup, .reducedCalculation, .reducedScope]
      .reducedResult .logicalComposition .paperDerivation,

    rawStep .assembleCompleteResult
      [.maxResult, .canonicalResult, .macroResult, .thermodynamicResult,
        .polarizationResult, .densityResult, .complementarityResult,
        .quantumResult, .lossResult, .gameResult, .stepResult, .markovResult,
        .dephasingResult, .rateResult, .reducedResult]
      .completeResult .logicalComposition .openObligation
  ]

def stepSources : StepId -> List SourceRef
  | .stateMaximumEntropySetup =>
      [originalPartI 621 "state partial-information inference problem"
        .reconstructedStep]
  | .stateMaximumEntropyConstraintFormula =>
      [originalPartI 621
        "retain equations (2.1) and (2.2) as explicit value constraints"
        .reconstructedStep]
  | .supplyShannonCalculation =>
      [originalPartI 630 "apply Appendix A uniqueness calculation"
        .reconstructedStep]
  | .deriveShannonEntropyFormula =>
      [originalPartI 622
        "retain equation (2.3) as the Shannon-uniqueness output"
        .reconstructedStep]
  | .supplyOptimizationCalculation =>
      [originalPartI 622 "apply constrained maximization"
        .reconstructedStep]
  | .deriveMaximumEntropyResult =>
      [originalPartI 623 "obtain the least-committal assignment"
        .reconstructedStep]
  | .stateCanonicalSetup =>
      [originalPartI 623 "select energy levels and mean energy"
        .reconstructedStep]
  | .supplyCanonicalCalculation =>
      [originalPartI 623 "derive the exponential and partition relations"
        .reconstructedStep]
  | .deriveCanonicalFormula =>
      [originalPartI 623
        "retain equations (2.4), (2.6), and (2.7) as explicit value equalities"
        .reconstructedStep]
  | .retainCanonicalScope =>
      [originalPartI 624 "separate equilibrium inference from dynamics"
        .reconstructedStep]
  | .deriveCanonicalResult =>
      [originalPartI 624 "retain the conditional canonical conclusion"
        .reconstructedStep]
  | .stateMacroscopicSetup =>
      [originalPartI 625 "select a sharp macroscopic prediction"
        .reconstructedStep]
  | .assessBroadDistribution =>
      [originalPartI 626 "interpret a broad distribution as inconclusive"
        .reconstructedStep]
  | .supplyUniformityBridge =>
      [originalPartI 627 "apply macroscopic uniformity"
        .reconstructedStep]
  | .assessSharpFailure =>
      [originalPartI 627 "diagnose failed sharp prediction"
        .reconstructedStep]
  | .deriveMacroscopicResult =>
      [originalPartII 172 "combine prediction and reproducibility scope"
        .reconstructedStep]
  | .stateConjugacySetup =>
      [originalPartI 627 "generalize the constrained quantity"
        .reconstructedStep]
  | .supplyConjugacyCalculation =>
      [originalPartI 627 "calculate statistical conjugacy"
        .reconstructedStep]
  | .stateThermometerSetup =>
      [originalPartI 628 "state heat-bath and thermometer conditions"
        .reconstructedStep]
  | .supplyFactorizationCalculation =>
      [originalPartI 628 "factor the joint assignment"
        .reconstructedStep]
  | .supplyEntropyDictionary =>
      [originalPartI 624 "supply the scoped thermodynamic entropy dictionary"
        .reconstructedStep]
  | .deriveThermodynamicResult =>
      [originalPartI 628 "identify the calibrated energy conjugate"
        .reconstructedStep]
  | .statePolarizationSetup =>
      [originalPartI 629 "state rotating angular-momentum bath"
        .reconstructedStep]
  | .supplyPolarizationCalculation =>
      [originalPartI 629 "apply equations (5.12)-(5.18)"
        .reconstructedStep]
  | .retainPolarizationScope =>
      [originalPartI 629 "retain mechanism nonclaim"
        .reconstructedStep]
  | .derivePolarizationResult =>
      [originalPartI 629 "obtain the rotation-polarization prediction"
        .reconstructedStep]
  | .stateDensitySetup =>
      [originalPartII 172 "state weighted-array representation"
        .reconstructedStep]
  | .supplyDensityPrediction =>
      [originalPartII 173 "derive density-matrix predictions"
        .reconstructedStep]
  | .calculateCandidateArrayProbability =>
      [originalPartII 173
        "calculate the minimal-array weight and measurement probability"
        .reconstructedStep,
       originalPartII 174
        "retain the inequality and exact eigenstate equality criterion"
        .reconstructedStep]
  | .supplyOrthogonalEntropy =>
      [originalPartII 174 "apply orthogonal entropy minimization"
        .reconstructedStep]
  | .deriveDensityResult =>
      [originalPartII 174 "retain nonunique array representation"
        .reconstructedStep]
  | .stateComplementaritySetup =>
      [originalPartII 174 "state sufficiency and completeness conditions"
        .reconstructedStep]
  | .supplyComplementarityArgument =>
      [originalPartII 175 "compare complete and verifiable assignments"
        .reconstructedStep]
  | .deriveComplementarityResult =>
      [originalPartII 176 "derive statistical complementarity"
        .reconstructedStep]
  | .stateQuantumSetup =>
      [originalPartII 176 "state operator expectation constraints"
        .reconstructedStep]
  | .supplyQuantumCalculation =>
      [originalPartII 176 "maximize density-matrix entropy"
        .reconstructedStep]
  | .deriveQuantumResult =>
      [originalPartII 177 "obtain exponential density matrix"
        .reconstructedStep]
  | .stateUnitarySetup =>
      [originalPartII 179 "state unitary branch evolution"
        .reconstructedStep]
  | .supplyUnitaryCalculation =>
      [originalPartII 179 "prove entropy preservation"
        .reconstructedStep]
  | .stateDiscardingSetup =>
      [originalPartII 177 "state coherence or correlation removal"
        .reconstructedStep]
  | .supplyHCalculation =>
      [originalPartII 179 "apply the subjective H inequality"
        .reconstructedStep]
  | .retainLossInterpretation =>
      [originalPartII 178 "interpret the entropy increase epistemically"
        .reconstructedStep]
  | .deriveLossResult =>
      [originalPartII 180 "retain two-sided time scope"
        .reconstructedStep]
  | .stateGameSetup =>
      [originalPartII 180 "construct successive-observer information game"
        .reconstructedStep]
  | .retainTransferOrder =>
      [originalPartII 181 "order entropy by information transfer"
        .reconstructedStep]
  | .deriveGameResult =>
      [originalPartII 181 "derive temporal incompleteness"
        .reconstructedStep]
  | .stateStepSetup =>
      [originalPartII 182 "reinterpret the game as active reselection"
        .reconstructedStep]
  | .supplyStepCalculation =>
      [originalPartII 182 "analyze the mixing-map spectrum"
        .reconstructedStep]
  | .retainStepScope =>
      [originalPartII 171 "separate maximal mixing from thermal equilibrium"
        .reconstructedStep]
  | .deriveStepResult =>
      [originalPartII 183 "derive the qualified long-time behavior"
        .reconstructedStep]
  | .supplyHistoryDependence =>
      [originalPartII 189 "exhibit exact history dependence"
        .reconstructedStep]
  | .stateMarkovSetup =>
      [originalPartII 184 "state short-memory weak-perturbation regime"
        .reconstructedStep]
  | .supplyMarkovCalculation =>
      [originalPartII 184 "replace exact memory by approximate composition"
        .reconstructedStep]
  | .deriveMarkovResult =>
      [originalPartII 184 "retain approximate rate-law status"
        .reconstructedStep]
  | .stateDephasingSetup =>
      [originalPartII 184 "state commuting Gaussian model"
        .reconstructedStep]
  | .supplyDephasingCalculation =>
      [originalPartII 185 "evaluate exact coherence decay"
        .reconstructedStep]
  | .supplyResetComparison =>
      [originalPartII 186 "compare exact and reset curves"
        .reconstructedStep]
  | .deriveDephasingResult =>
      [originalPartII 186 "identify false-information injection"
        .reconstructedStep]
  | .stateRateSetup =>
      [originalPartII 186 "state perturbative and secular regime"
        .reconstructedStep]
  | .supplySemiclassicalCalculation =>
      [originalPartII 188 "derive approximate symmetric rates"
        .reconstructedStep]
  | .stateQuantumBathSetup =>
      [originalPartII 189 "replace classical surroundings by quantum bath"
        .reconstructedStep]
  | .supplyQuantumBathCalculation =>
      [originalPartII 189 "derive unequal rates and Boltzmann limit"
        .reconstructedStep]
  | .retainQuantumBathScope =>
      [originalPartII 171 "retain deferred rigorous treatment"
        .reconstructedStep]
  | .deriveRateResult =>
      [originalPartII 189 "separate semiclassical and quantum conclusions"
        .reconstructedStep]
  | .stateReducedSetup =>
      [originalPartII 189 "state global additive-observable setup"
        .reconstructedStep]
  | .supplyReducedCalculation =>
      [originalPartII 189 "project and sum subsystem means"
        .reconstructedStep]
  | .retainReducedScope =>
      [originalPartII 190 "retain lost reliability information"
        .reconstructedStep]
  | .deriveReducedResult =>
      [originalPartII 190 "obtain scoped reduced prediction"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPartI 630 "assemble the equilibrium inference program"
        .reconstructedStep,
       originalPartII 189 "assemble the qualified dynamical program"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def maximumEntropyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maximumEntropyInference,
    kind := .constrainedStatisticalInference,
    dependsOn := [],
    steps := [.stateMaximumEntropySetup,
      .stateMaximumEntropyConstraintFormula, .supplyShannonCalculation,
      .deriveShannonEntropyFormula, .supplyOptimizationCalculation,
      .deriveMaximumEntropyResult],
    outputs := [.maxResult, .maxConstraintFormula, .shannonEntropyFormula] }

def canonicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalInference,
    kind := .equilibriumInference,
    dependsOn := [.maximumEntropyInference],
    steps := [.stateCanonicalSetup, .supplyCanonicalCalculation,
      .deriveCanonicalFormula, .retainCanonicalScope, .deriveCanonicalResult],
    outputs := [.canonicalResult, .canonicalFormula] }

def macroscopicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .macroscopicPrediction,
    kind := .macroscopicTypicalityAndDiagnosis,
    dependsOn := [.maximumEntropyInference],
    steps := [.stateMacroscopicSetup, .assessBroadDistribution,
      .supplyUniformityBridge, .assessSharpFailure,
      .deriveMacroscopicResult],
    outputs := [.macroResult] }

def thermodynamicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamicDictionary,
    kind := .thermodynamicInterpretation,
    dependsOn := [.maximumEntropyInference, .canonicalInference],
    steps := [.stateConjugacySetup, .supplyConjugacyCalculation,
      .stateThermometerSetup, .supplyFactorizationCalculation,
      .supplyEntropyDictionary, .deriveThermodynamicResult],
    outputs := [.thermodynamicResult] }

def polarizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rotationalPolarization,
    kind := .generalizedEnsemblePrediction,
    dependsOn := [.thermodynamicDictionary],
    steps := [.statePolarizationSetup, .supplyPolarizationCalculation,
      .retainPolarizationScope, .derivePolarizationResult],
    outputs := [.polarizationResult] }

def densityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityMatrixRepresentation,
    kind := .densityMatrixRepresentation,
    dependsOn := [],
    steps := [.stateDensitySetup, .supplyDensityPrediction,
      .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
      .deriveDensityResult],
    outputs := [.densityResult] }

def complementarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .statisticalComplementarity,
    kind := .probabilityInterpretation,
    dependsOn := [.densityMatrixRepresentation],
    steps := [.stateComplementaritySetup, .supplyComplementarityArgument,
      .deriveComplementarityResult],
    outputs := [.complementarityResult] }

def quantumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumMaximumEntropy,
    kind := .quantumStatisticalInference,
    dependsOn := [.densityMatrixRepresentation],
    steps := [.stateQuantumSetup, .supplyQuantumCalculation,
      .deriveQuantumResult],
    outputs := [.quantumResult] }

def informationLossRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .informationLoss,
    kind := .informationLossBound,
    dependsOn := [.densityMatrixRepresentation],
    steps := [.stateUnitarySetup, .supplyUnitaryCalculation,
      .stateDiscardingSetup, .supplyHCalculation,
      .retainLossInterpretation, .deriveLossResult],
    outputs := [.lossResult] }

def informationGameRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .informationGame,
    kind := .temporalCompletenessObstruction,
    dependsOn := [.informationLoss],
    steps := [.stateGameSetup, .retainTransferOrder,
      .deriveGameResult],
    outputs := [.gameResult] }

def stepRelaxationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stepRelaxation,
    kind := .spectralRelaxation,
    dependsOn := [.informationLoss],
    steps := [.stateStepSetup, .supplyStepCalculation,
      .retainStepScope, .deriveStepResult],
    outputs := [.stepResult] }

def markovRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .markovApproximation,
    kind := .controlledMarkovApproximation,
    dependsOn := [.informationGame],
    steps := [.supplyHistoryDependence, .stateMarkovSetup,
      .supplyMarkovCalculation, .deriveMarkovResult],
    outputs := [.markovResult] }

def dephasingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactDephasing,
    kind := .exactDephasingBenchmark,
    dependsOn := [.markovApproximation],
    steps := [.stateDephasingSetup, .supplyDephasingCalculation,
      .supplyResetComparison, .deriveDephasingResult],
    outputs := [.dephasingResult] }

def rateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeRates,
    kind := .perturbativeRateApproximation,
    dependsOn := [.markovApproximation, .thermodynamicDictionary],
    steps := [.stateRateSetup, .supplySemiclassicalCalculation,
      .stateQuantumBathSetup, .supplyQuantumBathCalculation,
      .retainQuantumBathScope, .deriveRateResult],
    outputs := [.rateResult] }

def reducedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reducedPrediction,
    kind := .reducedObservablePrediction,
    dependsOn := [.statisticalComplementarity],
    steps := [.stateReducedSetup, .supplyReducedCalculation,
      .retainReducedScope, .deriveReducedResult],
    outputs := [.reducedResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment,
    kind := .qualifiedProgramAssembly,
    dependsOn := [.maximumEntropyInference, .canonicalInference,
      .macroscopicPrediction, .thermodynamicDictionary,
      .rotationalPolarization, .densityMatrixRepresentation,
      .statisticalComplementarity, .quantumMaximumEntropy,
      .informationLoss, .informationGame, .stepRelaxation,
      .markovApproximation, .exactDephasing, .perturbativeRates,
      .reducedPrediction],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [maximumEntropyRoute, canonicalRoute, macroscopicRoute,
    thermodynamicRoute, polarizationRoute, densityRoute,
    complementarityRoute, quantumRoute, informationLossRoute,
    informationGameRoute, stepRelaxationRoute, markovRoute,
    dephasingRoute, rateRoute, reducedRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Jaynes's 1957 information-theoretic statistical-mechanics program"
    sources :=
      [originalPartI 620 "complete original article, pp. 620-630",
       originalPartII 171 "complete original article, pp. 171-190"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    maximumEntropyRoute.dependsOn = [] /\
      canonicalRoute.dependsOn = [.maximumEntropyInference] /\
      macroscopicRoute.dependsOn = [.maximumEntropyInference] /\
      thermodynamicRoute.dependsOn =
        [.maximumEntropyInference, .canonicalInference] /\
      polarizationRoute.dependsOn = [.thermodynamicDictionary] /\
      densityRoute.dependsOn = [] /\
      complementarityRoute.dependsOn = [.densityMatrixRepresentation] /\
      quantumRoute.dependsOn = [.densityMatrixRepresentation] /\
      informationLossRoute.dependsOn = [.densityMatrixRepresentation] /\
      informationGameRoute.dependsOn = [.informationLoss] /\
      stepRelaxationRoute.dependsOn = [.informationLoss] /\
      markovRoute.dependsOn = [.informationGame] /\
      dephasingRoute.dependsOn = [.markovApproximation] /\
      rateRoute.dependsOn =
        [.markovApproximation, .thermodynamicDictionary] /\
      reducedRoute.dependsOn = [.statisticalComplementarity] /\
      completeRoute.dependsOn =
        [.maximumEntropyInference, .canonicalInference,
          .macroscopicPrediction, .thermodynamicDictionary,
          .rotationalPolarization, .densityMatrixRepresentation,
          .statisticalComplementarity, .quantumMaximumEntropy,
          .informationLoss, .informationGame, .stepRelaxation,
          .markovApproximation, .exactDephasing, .perturbativeRates,
          .reducedPrediction] := by
  repeat' constructor

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds maximumEntropyRoute = [] /\
      routedArgument.routeDependencyIds canonicalRoute =
        [.maximumEntropyInference] /\
      routedArgument.routeDependencyIds macroscopicRoute =
        [.maximumEntropyInference] /\
      routedArgument.routeDependencyIds thermodynamicRoute =
        [.maximumEntropyInference, .canonicalInference] /\
      routedArgument.routeDependencyIds polarizationRoute =
        [.thermodynamicDictionary, .maximumEntropyInference,
          .canonicalInference] /\
      routedArgument.routeDependencyIds densityRoute = [] /\
      routedArgument.routeDependencyIds complementarityRoute =
        [.densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds quantumRoute =
        [.densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds informationLossRoute =
        [.densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds informationGameRoute =
        [.informationLoss, .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds stepRelaxationRoute =
        [.informationLoss, .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds markovRoute =
        [.informationGame, .informationLoss,
          .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds dephasingRoute =
        [.markovApproximation, .informationGame, .informationLoss,
          .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds rateRoute =
        [.markovApproximation, .thermodynamicDictionary,
          .maximumEntropyInference, .canonicalInference,
          .informationGame, .informationLoss,
          .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds reducedRoute =
        [.statisticalComplementarity, .densityMatrixRepresentation] /\
      routedArgument.routeDependencyIds completeRoute =
        [.maximumEntropyInference, .canonicalInference,
          .macroscopicPrediction, .thermodynamicDictionary,
          .rotationalPolarization, .densityMatrixRepresentation,
          .statisticalComplementarity, .quantumMaximumEntropy,
          .informationLoss, .informationGame, .stepRelaxation,
          .markovApproximation, .exactDephasing, .perturbativeRates,
          .reducedPrediction] := by
  repeat' constructor

theorem routes_expose_only_terminal_outputs :
    maximumEntropyRoute.outputs =
        [.maxResult, .maxConstraintFormula, .shannonEntropyFormula] /\
      canonicalRoute.outputs = [.canonicalResult, .canonicalFormula] /\
      macroscopicRoute.outputs = [.macroResult] /\
      thermodynamicRoute.outputs = [.thermodynamicResult] /\
      polarizationRoute.outputs = [.polarizationResult] /\
      densityRoute.outputs = [.densityResult] /\
      complementarityRoute.outputs = [.complementarityResult] /\
      quantumRoute.outputs = [.quantumResult] /\
      informationLossRoute.outputs = [.lossResult] /\
      informationGameRoute.outputs = [.gameResult] /\
      stepRelaxationRoute.outputs = [.stepResult] /\
      markovRoute.outputs = [.markovResult] /\
      dephasingRoute.outputs = [.dephasingResult] /\
      rateRoute.outputs = [.rateResult] /\
      reducedRoute.outputs = [.reducedResult] /\
      completeRoute.outputs = [.completeResult] := by
  repeat' constructor

theorem part_I_source_local_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMaximumEntropySetup =
        some ([], .maxSetup) /\
      argument.stepRule? .stateMaximumEntropyConstraintFormula =
        some ([], .maxConstraintFormula) /\
      argument.stepRule? .supplyShannonCalculation =
        some ([], .shannonCalculation) /\
      argument.stepRule? .supplyOptimizationCalculation =
        some ([], .optimizationCalculation) /\
      argument.stepRule? .supplyCanonicalCalculation =
        some ([], .canonicalCalculation) /\
      argument.stepRule? .retainCanonicalScope =
        some ([], .canonicalScope) /\
      argument.stepRule? .assessBroadDistribution =
        some ([], .broadAssessment) /\
      argument.stepRule? .supplyUniformityBridge =
        some ([], .uniformityBridge) /\
      argument.stepRule? .assessSharpFailure =
        some ([], .failureAssessment) /\
      argument.stepRule? .supplyConjugacyCalculation =
        some ([], .conjugacyCalculation) /\
      argument.stepRule? .supplyFactorizationCalculation =
        some ([], .factorizationCalculation) /\
      argument.stepRule? .supplyEntropyDictionary =
        some ([], .entropyDictionary) /\
      argument.stepRule? .supplyPolarizationCalculation =
        some ([], .polarizationCalculation) /\
      argument.stepRule? .retainPolarizationScope =
        some ([], .polarizationScope) := by
  repeat' constructor

theorem part_II_representation_contracts_are_independent_hypotheses :
    argument.stepRule? .stateDensitySetup =
        some ([], .densitySetup) /\
      argument.stepRule? .supplyDensityPrediction =
        some ([], .densityPrediction) /\
      argument.stepRule? .calculateCandidateArrayProbability =
        some ([], .candidateArrayProbability) /\
      argument.stepRule? .supplyOrthogonalEntropy =
        some ([], .orthogonalEntropy) /\
      argument.stepRule? .supplyComplementarityArgument =
        some ([], .complementarityArgument) /\
      argument.stepRule? .supplyQuantumCalculation =
        some ([], .quantumCalculation) /\
      argument.stepRule? .supplyUnitaryCalculation =
        some ([], .unitaryCalculation) /\
      argument.stepRule? .supplyHCalculation =
        some ([], .hCalculation) /\
      argument.stepRule? .retainLossInterpretation =
        some ([], .lossInterpretation) := by
  repeat' constructor

theorem part_II_dynamical_contracts_are_independent_hypotheses :
    argument.stepRule? .retainTransferOrder =
        some ([], .transferOrder) /\
      argument.stepRule? .supplyStepCalculation =
        some ([], .stepCalculation) /\
      argument.stepRule? .retainStepScope =
        some ([], .stepScope) /\
      argument.stepRule? .stateMarkovSetup =
        some ([], .markovSetup) /\
      argument.stepRule? .supplyMarkovCalculation =
        some ([], .markovCalculation) /\
      argument.stepRule? .supplyDephasingCalculation =
        some ([], .dephasingCalculation) /\
      argument.stepRule? .supplyResetComparison =
        some ([], .resetComparison) /\
      argument.stepRule? .supplySemiclassicalCalculation =
        some ([], .semiclassicalCalculation) /\
      argument.stepRule? .supplyQuantumBathCalculation =
        some ([], .quantumBathCalculation) /\
      argument.stepRule? .retainQuantumBathScope =
        some ([], .quantumBathScope) /\
      argument.stepRule? .supplyReducedCalculation =
        some ([], .reducedCalculation) /\
      argument.stepRule? .retainReducedScope =
        some ([], .reducedScope) := by
  repeat' constructor

theorem part_I_dependent_setups_use_only_selected_predecessor_results :
    argument.stepRule? .stateCanonicalSetup =
        some ([.maxResult], .canonicalSetup) /\
      argument.stepRule? .stateMacroscopicSetup =
        some ([.maxResult], .macroSetup) /\
      argument.stepRule? .stateConjugacySetup =
        some ([.maxResult], .conjugacySetup) /\
      argument.stepRule? .stateThermometerSetup =
        some ([.canonicalResult], .thermometerSetup) /\
      argument.stepRule? .statePolarizationSetup =
        some ([.thermodynamicResult], .polarizationSetup) := by
  repeat' constructor

theorem part_II_representation_setups_use_only_selected_predecessor_results :
    argument.stepRule? .stateComplementaritySetup =
        some ([.densityResult], .complementaritySetup) /\
      argument.stepRule? .stateQuantumSetup =
        some ([.densityResult], .quantumSetup) /\
      argument.stepRule? .stateUnitarySetup =
        some ([.densityResult], .unitarySetup) /\
      argument.stepRule? .stateDiscardingSetup =
        some ([.densityResult], .discardingSetup) /\
      argument.stepRule? .stateGameSetup =
        some ([.lossResult], .gameSetup) /\
      argument.stepRule? .stateStepSetup =
        some ([.lossResult], .stepSetup) := by
  repeat' constructor

theorem part_II_dynamical_setups_use_only_selected_predecessor_results :
    argument.stepRule? .supplyHistoryDependence =
        some ([.gameResult], .historyDependence) /\
      argument.stepRule? .stateDephasingSetup =
        some ([.markovResult], .dephasingSetup) /\
      argument.stepRule? .stateRateSetup =
        some ([.markovResult], .rateSetup) /\
      argument.stepRule? .stateQuantumBathSetup =
        some ([.thermodynamicResult], .quantumBathSetup) /\
      argument.stepRule? .stateReducedSetup =
        some ([.complementarityResult], .reducedSetup) := by
  repeat' constructor

theorem part_I_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveShannonEntropyFormula =
        some ([.maxSetup, .shannonCalculation], .shannonEntropyFormula) /\
      argument.stepRule? .deriveMaximumEntropyResult =
        some ([.maxSetup, .maxConstraintFormula, .shannonCalculation,
          .shannonEntropyFormula, .optimizationCalculation], .maxResult) /\
      argument.stepRule? .deriveCanonicalFormula =
        some ([.canonicalSetup, .canonicalCalculation],
          .canonicalFormula) /\
      argument.stepRule? .deriveCanonicalResult =
        some ([.canonicalSetup, .canonicalCalculation, .canonicalFormula,
          .canonicalScope],
          .canonicalResult) /\
      argument.stepRule? .deriveMacroscopicResult =
        some ([.macroSetup, .broadAssessment, .uniformityBridge,
          .failureAssessment], .macroResult) /\
      argument.stepRule? .deriveThermodynamicResult =
        some ([.conjugacySetup, .conjugacyCalculation,
          .thermometerSetup, .factorizationCalculation, .entropyDictionary],
          .thermodynamicResult) /\
      argument.stepRule? .derivePolarizationResult =
        some ([.polarizationSetup, .polarizationCalculation,
          .polarizationScope], .polarizationResult) := by
  repeat' constructor

theorem part_II_representation_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveDensityResult =
        some ([.densitySetup, .densityPrediction, .candidateArrayProbability,
          .orthogonalEntropy], .densityResult) /\
      argument.stepRule? .deriveComplementarityResult =
        some ([.complementaritySetup, .complementarityArgument],
          .complementarityResult) /\
      argument.stepRule? .deriveQuantumResult =
        some ([.quantumSetup, .quantumCalculation], .quantumResult) /\
      argument.stepRule? .deriveLossResult =
        some ([.unitarySetup, .unitaryCalculation, .discardingSetup,
          .hCalculation, .lossInterpretation], .lossResult) /\
      argument.stepRule? .deriveGameResult =
        some ([.gameSetup, .transferOrder], .gameResult) /\
      argument.stepRule? .deriveStepResult =
        some ([.stepSetup, .stepCalculation, .stepScope], .stepResult) := by
  repeat' constructor

theorem part_II_dynamical_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveMarkovResult =
        some ([.historyDependence, .markovSetup, .markovCalculation],
          .markovResult) /\
      argument.stepRule? .deriveDephasingResult =
        some ([.dephasingSetup, .dephasingCalculation, .resetComparison],
          .dephasingResult) /\
      argument.stepRule? .deriveRateResult =
        some ([.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
          .quantumBathCalculation, .quantumBathScope], .rateResult) /\
      argument.stepRule? .deriveReducedResult =
        some ([.reducedSetup, .reducedCalculation, .reducedScope],
          .reducedResult) /\
      argument.stepRule? .assembleCompleteResult =
        some ([.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult], .completeResult) := by
  repeat' constructor

theorem maximum_entropy_result_retains_imported_mathematics :
    argument.ClaimReliesOnJustification .maxResult .importedResult := by
  decide

theorem maximum_entropy_route_exposes_equations_two_one_two_and_three :
    argument.stepRule? .deriveShannonEntropyFormula =
        some ([.maxSetup, .shannonCalculation], .shannonEntropyFormula) /\
      maximumEntropyRoute.outputs.contains .maxConstraintFormula = true /\
      maximumEntropyRoute.outputs.contains .shannonEntropyFormula = true := by
  decide

theorem canonical_result_retains_interpretive_scope :
    argument.ClaimReliesOnJustification
      .canonicalResult .interpretiveInference := by
  decide

theorem canonical_route_exposes_equations_two_four_six_and_seven :
    argument.stepRule? .deriveCanonicalFormula =
        some ([.canonicalSetup, .canonicalCalculation],
          .canonicalFormula) /\
      canonicalRoute.outputs.contains .canonicalFormula = true := by
  decide

theorem macroscopic_result_retains_physical_and_interpretive_bridges :
    argument.ClaimReliesOnJustification .macroResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .macroResult .interpretiveInference := by
  decide

theorem thermodynamic_result_retains_physical_dictionary :
    argument.ClaimReliesOnJustification
      .thermodynamicResult .interpretiveInference := by
  decide

theorem information_loss_result_retains_H_calculation_and_interpretation :
    argument.ClaimReliesOnJustification .lossResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .lossResult .interpretiveInference := by
  decide

theorem markov_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .markovResult .controlledApproximation := by
  decide

theorem rate_result_retains_approximation_and_open_quantum_scope :
    argument.ClaimReliesOnJustification
        .rateResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .rateResult .openObligation := by
  decide

theorem complete_result_retains_imported_interpretive_approximate_and_open_inputs :
    argument.ClaimReliesOnJustification .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .completeResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Jaynes1957
