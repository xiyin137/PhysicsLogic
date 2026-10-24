import PhysicsLogic.Logic.Route

/-!
# Dieks 1982 Source Map

This auxiliary module records source provenance, paper order, route
dependencies, and epistemic status. Proposition-valued physics remains in
`PhysicsLogic.Papers.Dieks1982`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dieks1982

open PhysicsLogic.Logic

inductive Atom where
  | repeatedExperimentSetup
  | spacelikeCommutativityCalculation
  | repeatedReadoutObstruction
  | repeatedSignalReadoutBridge
  | repeatedExperimentNoSignal
  | herbertMultiplierLocalSetup
  | herbertMultiplierSetup
  | naiveXChoicePrediction
  | naiveZChoicePrediction
  | naivePatternDistinguishability
  | conditionalHerbertSignalling
  | conditionalHerbertPrediction
  | xBasisMultiplierSetup
  | unitaryOutputUniqueness
  | zStateLinearityCalculation
  | requiredZCloneCalculation
  | burstMismatchCalculation
  | arbitraryMultiplierExcluded
  | sharedLinearReplicationObstruction
  | linearBurstStatisticsCalculation
  | bornMultiplierOutcomeProbabilities
  | linearMultiplierOccupationSourceFormula
  | sameDistributionCalculation
  | sameChoiceDistribution
  | singleRunReadoutObstruction
  | singleRunSignalReadoutBridge
  | linearMultiplierNoSignal
  | causalAssessmentCalculation
  | causalRoleAssessment
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | repeatedSetup
  | commutativityCalculation
  | repeatedNoReadoutBridge
  | repeatedSignalReadoutBridge
  | repeatedNoSignal
  | multiplierLocalSetup
  | multiplierSetup
  | naiveXPrediction
  | naiveZPrediction
  | patternsDistinguishable
  | conditionalSignal
  | conditionalProposal
  | xBasisSetup
  | outputUniqueness
  | zLinearityCalculation
  | requiredZCalculation
  | burstMismatch
  | noArbitraryMultiplier
  | sharedObstruction
  | actualStatistics
  | bornOutcomeProbabilities
  | occupationSourceFormula
  | sameDistributionCalculation
  | sameDistribution
  | singleRunNoReadoutBridge
  | singleRunSignalReadoutBridge
  | singleRunNoSignal
  | causalAssessmentCalculation
  | causalAssessment
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateRepeatedSetup
  | supplyCommutativityCalculation
  | supplyRepeatedNoReadoutBridge
  | supplyRepeatedSignalReadoutBridge
  | deriveRepeatedNoSignal
  | stateMultiplierLocalSetup
  | deriveMultiplierSetup
  | supplyNaiveXPrediction
  | supplyNaiveZPrediction
  | supplyPatternDistinguishability
  | supplyConditionalSignal
  | assembleConditionalProposal
  | stateXBasisSetup
  | supplyOutputUniqueness
  | supplyZLinearityCalculation
  | supplyRequiredZCalculation
  | supplyBurstMismatch
  | deriveNoArbitraryMultiplier
  | realizeSharedObstruction
  | supplyActualStatistics
  | deriveBornOutcomeProbabilities
  | deriveOccupationSourceFormula
  | supplySameDistributionCalculation
  | deriveSameDistribution
  | supplySingleRunNoReadoutBridge
  | supplySingleRunSignalReadoutBridge
  | deriveSingleRunNoSignal
  | supplyCausalAssessmentCalculation
  | interpretCausalRole
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | repeatedExperimentCommutativity
  | conditionalHerbertProposal
  | linearityReplicationObstruction
  | actualMultiplierStatistics
  | causalInterpretation
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | commutingSpacelikeMeasurements
  | naiveSingleRunDistinguishability
  | linearSuperpositionMismatch
  | branchOccupationStatistics
  | linearityAndCausality
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Dieks, Communication by EPR Devices, Physics Letters A 92 (1982) 271-272"
    locator := "Physics Letters A p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .repeatedSetup .repeatedExperimentSetup .setupPremise
      [originalPaper 271
        "select spacelike EPR measurements and repeated remote observations"],
    paperClaim .commutativityCalculation .spacelikeCommutativityCalculation
      .setupPremise
      [originalPaper 271
        "quote the commuting-operator proof that all remote expectation values are independent of the first experimenter's choice"],
    paperClaim .repeatedNoReadoutBridge .repeatedReadoutObstruction
      .setupPremise
      [originalPaper 271
        "independence of the remote expectation values blocks repeated readout"
        .normalizedStatement],
    paperClaim .repeatedSignalReadoutBridge .repeatedSignalReadoutBridge
      .setupPremise
      [originalPaper 271
        "a repeated-experiment superluminal signal would require remote choice readout"
        .normalizedStatement],
    paperClaim .repeatedNoSignal .repeatedExperimentNoSignal
      .mainConclusion
      [originalPaper 271
        "conclude for the selected spacelike EPR pair that repeated experiments do not reveal the remote choice and cannot transmit a faster-than-light signal"],

    paperClaim .multiplierLocalSetup .herbertMultiplierLocalSetup
      .setupPremise
      [originalPaper 271
        "introduce Herbert's one-run multiplier after a spin-zero pair decay and before the remote Stern-Gerlach measurement"],
    paperClaim .multiplierSetup .herbertMultiplierSetup .intermediate
      [originalPaper 271
        "combine the repeated EPR setup with Herbert's local multiplier data"
        .normalizedStatement],
    paperClaim .naiveXPrediction .naiveXChoicePrediction .intermediate
      [originalPaper 271
        "an x measurement followed by ideal multiplication predicts all N electrons in one x channel"],
    paperClaim .naiveZPrediction .naiveZChoicePrediction .intermediate
      [originalPaper 271
        "an assumed z-copy burst predicts approximately equal populations in the two x channels"],
    paperClaim .patternsDistinguishable .naivePatternDistinguishability
      .intermediate
      [originalPaper 272
        "the all-equal and half-split patterns would reveal the distant measurement choice even with noise"],
    paperClaim .conditionalSignal .conditionalHerbertSignalling .intermediate
      [originalPaper 272
        "the assumed multiplier would restore superluminal communication"],
    paperClaim .conditionalProposal .conditionalHerbertPrediction .intermediate
      [originalPaper 271
        "retain the complete conditional prediction before testing multiplier consistency"
        .normalizedStatement],

    paperClaim .xBasisSetup .xBasisMultiplierSetup .setupPremise
      [originalPaper 272
        "select the distinct orthogonal x-spin eigenstates and a nontrivial z-state superposition, then assume the multiplier copies both x-spin states into N-particle bursts"],
    paperClaim .outputUniqueness .unitaryOutputUniqueness .setupPremise
      [originalPaper 272
        "retain unitary output uniqueness for the selected multiplier"
        .normalizedStatement],
    paperClaim .zLinearityCalculation .zStateLinearityCalculation
      .setupPremise
      [originalPaper 272
        "use the z-to-x superposition and linear evolution to obtain the two-branch state phi"],
    paperClaim .requiredZCalculation .requiredZCloneCalculation .intermediate
      [originalPaper 272
        "the multiplier definition instead requires N electrons all in the selected z state"],
    paperClaim .burstMismatch .burstMismatchCalculation .intermediate
      [originalPaper 272
        "state phi is not identical to the required z-copy burst"],
    paperClaim .noArbitraryMultiplier .arbitraryMultiplierExcluded
      .mainConclusion
      [originalPaper 272
        "conclude that the proposed multiplier is inconsistent with quantum mechanics"],
    paperClaim .sharedObstruction .sharedLinearReplicationObstruction
      .mainConclusion
      [originalPaper 272
        "realize the selected basis-copying, superposition, linear-output, and mismatch inference"
        .normalizedStatement],

    paperClaim .actualStatistics .linearBurstStatisticsCalculation
      .setupPremise
      [originalPaper 272
        "supply the orthogonal half-split sector, Born-rule assignment, and operational pattern-statistics bridges for the coherent multiplier branches"],
    paperClaim .bornOutcomeProbabilities .bornMultiplierOutcomeProbabilities
      .intermediate
      [originalPaper 272
        "derive probabilities 1/2, 1/2, and 0 from the signed sqrt(2)/2 input amplitudes, coherent linear branches, half-split orthogonality, and Born rule"
        .reconstructedStep],
    paperClaim .occupationSourceFormula .linearMultiplierOccupationSourceFormula
      .intermediate
      [originalPaper 272
        "retain the sqrt(2)/2 z-to-x amplitudes, their relative sign, the N and N/2 occupation sectors, orthogonality, and exact probabilities 1/2, 1/2, and 0"],
    paperClaim .sameDistributionCalculation .sameDistributionCalculation
      .setupPremise
      [originalPaper 272
        "the linear burst statistics identify the remote distributions for the two choices"
        .normalizedStatement],
    paperClaim .sameDistribution .sameChoiceDistribution .intermediate
      [originalPaper 272
        "the remote outcomes are the same for the x-choice and z-choice cases"],
    paperClaim .singleRunNoReadoutBridge .singleRunReadoutObstruction
      .setupPremise
      [originalPaper 272
        "equal remote distributions block one-run choice readout"
        .normalizedStatement],
    paperClaim .singleRunSignalReadoutBridge .singleRunSignalReadoutBridge
      .setupPremise
      [originalPaper 272
        "a one-run superluminal signal would require remote choice readout"
        .normalizedStatement],
    paperClaim .singleRunNoSignal .linearMultiplierNoSignal
      .mainConclusion
      [originalPaper 272
        "the linear burst statistics give no remote readout and hence exclude superluminal communication for the selected spacelike EPR pair"],

    paperClaim .causalAssessmentCalculation .causalAssessmentCalculation
      .setupPremise
      [originalPaper 272
        "retain the causal-role assessment rule as an explicit source contract"
        .normalizedStatement],
    paperClaim .causalAssessment .causalRoleAssessment .interpretation
      [originalPaper 272
        "commutativity alone is not a complete causal account; linear quantum evolution is essential"],
    paperClaim .completeResult .completePaperResult .interpretation
      [originalPaper 271
        "combine the repeated, conditional proposal, linearity, actual-statistics, and causal-assessment routes"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateRepeatedSetup, premises := [], conclusion := .repeatedSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyCommutativityCalculation, premises := [],
      conclusion := .commutativityCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplyRepeatedNoReadoutBridge, premises := [],
      conclusion := .repeatedNoReadoutBridge, inference := .obstruction,
      justification := .paperDerivation },
    { id := .supplyRepeatedSignalReadoutBridge, premises := [],
      conclusion := .repeatedSignalReadoutBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveRepeatedNoSignal,
      premises := [.repeatedSetup, .commutativityCalculation,
        .repeatedNoReadoutBridge, .repeatedSignalReadoutBridge],
      conclusion := .repeatedNoSignal, inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateMultiplierLocalSetup, premises := [],
      conclusion := .multiplierLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveMultiplierSetup,
      premises := [.repeatedSetup, .multiplierLocalSetup],
      conclusion := .multiplierSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyNaiveXPrediction, premises := [],
      conclusion := .naiveXPrediction, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyNaiveZPrediction, premises := [],
      conclusion := .naiveZPrediction, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPatternDistinguishability, premises := [],
      conclusion := .patternsDistinguishable, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyConditionalSignal, premises := [],
      conclusion := .conditionalSignal, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .assembleConditionalProposal,
      premises := [.multiplierSetup, .naiveXPrediction, .naiveZPrediction,
        .patternsDistinguishable, .conditionalSignal],
      conclusion := .conditionalProposal,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateXBasisSetup, premises := [], conclusion := .xBasisSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyOutputUniqueness, premises := [],
      conclusion := .outputUniqueness, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyZLinearityCalculation, premises := [],
      conclusion := .zLinearityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyRequiredZCalculation, premises := [],
      conclusion := .requiredZCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyBurstMismatch, premises := [],
      conclusion := .burstMismatch, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNoArbitraryMultiplier,
      premises := [.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
        .requiredZCalculation, .burstMismatch],
      conclusion := .noArbitraryMultiplier, inference := .obstruction,
      justification := .paperDerivation },
    { id := .realizeSharedObstruction,
      premises := [.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
        .requiredZCalculation, .burstMismatch],
      conclusion := .sharedObstruction, inference := .transport,
      justification := .logicalRule },

    { id := .supplyActualStatistics, premises := [],
      conclusion := .actualStatistics, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBornOutcomeProbabilities,
      premises := [.multiplierSetup, .zLinearityCalculation, .actualStatistics],
      conclusion := .bornOutcomeProbabilities,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveOccupationSourceFormula,
      premises := [.multiplierSetup, .zLinearityCalculation,
        .actualStatistics, .bornOutcomeProbabilities],
      conclusion := .occupationSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySameDistributionCalculation, premises := [],
      conclusion := .sameDistributionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveSameDistribution,
      premises := [.multiplierSetup, .actualStatistics,
        .occupationSourceFormula, .sameDistributionCalculation],
      conclusion := .sameDistribution, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySingleRunNoReadoutBridge, premises := [],
      conclusion := .singleRunNoReadoutBridge, inference := .obstruction,
      justification := .paperDerivation },
    { id := .supplySingleRunSignalReadoutBridge, premises := [],
      conclusion := .singleRunSignalReadoutBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveSingleRunNoSignal,
      premises := [.multiplierSetup, .zLinearityCalculation,
        .actualStatistics, .occupationSourceFormula, .sameDistribution,
        .singleRunNoReadoutBridge, .singleRunSignalReadoutBridge],
      conclusion := .singleRunNoSignal, inference := .obstruction,
      justification := .paperDerivation },

    { id := .supplyCausalAssessmentCalculation, premises := [],
      conclusion := .causalAssessmentCalculation,
      inference := .introduce, justification := .interpretiveInference },
    { id := .interpretCausalRole,
      premises := [.repeatedNoSignal, .singleRunNoSignal,
        .causalAssessmentCalculation],
      conclusion := .causalAssessment, inference := .interpretation,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.repeatedNoSignal, .conditionalProposal,
        .sharedObstruction, .singleRunNoSignal, .causalAssessment],
      conclusion := .completeResult, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateRepeatedSetup =>
      [originalPaper 271 "state the repeated spacelike EPR setup"]
  | .supplyCommutativityCalculation =>
      [originalPaper 271 "invoke the commuting-observable result"]
  | .supplyRepeatedNoReadoutBridge =>
      [originalPaper 271 "state that independent expectations block readout"]
  | .supplyRepeatedSignalReadoutBridge =>
      [originalPaper 271 "state that repeated signalling requires readout"]
  | .deriveRepeatedNoSignal =>
      [originalPaper 271 "exclude readout by repeated experiments"]
  | .stateMultiplierLocalSetup =>
      [originalPaper 271 "state Herbert's local one-run multiplier data"]
  | .deriveMultiplierSetup =>
      [originalPaper 271
        "combine repeated EPR data with Herbert's multiplier data"]
  | .supplyNaiveXPrediction =>
      [originalPaper 271 "predict the all-equal x-choice output"]
  | .supplyNaiveZPrediction =>
      [originalPaper 271 "predict the naive half-split z-choice output"]
  | .supplyPatternDistinguishability =>
      [originalPaper 272 "compare all-equal and half-split patterns"]
  | .supplyConditionalSignal =>
      [originalPaper 272 "supply the conditional superluminal signal rule"]
  | .assembleConditionalProposal =>
      [originalPaper 271 "retain the complete conditional proposal"]
  | .stateXBasisSetup =>
      [originalPaper 272
        "state the distinct x-basis states, nontrivial z-state superposition, and x-basis multiplier transformations"]
  | .supplyOutputUniqueness =>
      [originalPaper 272 "retain unitary output uniqueness"]
  | .supplyZLinearityCalculation =>
      [originalPaper 272 "apply linearity to the z-state superposition"]
  | .supplyRequiredZCalculation =>
      [originalPaper 272 "state the required all-z-copy output"]
  | .supplyBurstMismatch =>
      [originalPaper 272 "compare phi with the required z-copy burst"]
  | .deriveNoArbitraryMultiplier =>
      [originalPaper 272 "exclude the multiplier from quantum mechanics"]
  | .realizeSharedObstruction =>
      [originalPaper 272 "normalize the linear state-replication route"]
  | .supplyActualStatistics =>
      [originalPaper 272 "supply half-split orthogonality, Born-rule assignment, and operational pattern bridges"]
  | .deriveBornOutcomeProbabilities =>
      [originalPaper 272 "derive exact 1/2, 1/2, and 0 probabilities from signed amplitudes, linearity, orthogonality, and the Born rule"]
  | .deriveOccupationSourceFormula =>
      [originalPaper 272
        "derive the signed sqrt(2)/2 amplitudes, coherent N-particle branches, orthogonal N/2 sector, and exact Born probabilities"]
  | .supplySameDistributionCalculation =>
      [originalPaper 272 "supply the equal-distribution calculation"]
  | .deriveSameDistribution =>
      [originalPaper 272 "identify the two remote distributions"]
  | .supplySingleRunNoReadoutBridge =>
      [originalPaper 272 "state that equal distributions block readout"]
  | .supplySingleRunSignalReadoutBridge =>
      [originalPaper 272 "state that one-run signalling requires readout"]
  | .deriveSingleRunNoSignal =>
      [originalPaper 272 "exclude one-run readout and signalling"]
  | .supplyCausalAssessmentCalculation =>
      [originalPaper 272 "supply the causal-role assessment rule"]
  | .interpretCausalRole =>
      [originalPaper 272 "identify linearity as an essential causal protection"]
  | .assembleCompleteResult =>
      [originalPaper 271 "assemble the complete scoped argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def repeatedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .repeatedExperimentCommutativity,
    kind := .commutingSpacelikeMeasurements,
    dependsOn := [],
    steps := [.stateRepeatedSetup, .supplyCommutativityCalculation,
      .supplyRepeatedNoReadoutBridge, .supplyRepeatedSignalReadoutBridge,
      .deriveRepeatedNoSignal],
    outputs := [.repeatedSetup, .repeatedNoSignal] }

def proposalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conditionalHerbertProposal,
    kind := .naiveSingleRunDistinguishability,
    dependsOn := [.repeatedExperimentCommutativity],
    steps := [.stateMultiplierLocalSetup, .deriveMultiplierSetup,
      .supplyNaiveXPrediction,
      .supplyNaiveZPrediction, .supplyPatternDistinguishability,
      .supplyConditionalSignal, .assembleConditionalProposal],
    outputs := [.multiplierSetup, .naiveXPrediction, .conditionalProposal] }

def linearityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearityReplicationObstruction,
    kind := .linearSuperpositionMismatch,
    dependsOn := [],
    steps := [.stateXBasisSetup, .supplyOutputUniqueness,
      .supplyZLinearityCalculation,
      .supplyRequiredZCalculation, .supplyBurstMismatch,
      .deriveNoArbitraryMultiplier, .realizeSharedObstruction],
    outputs := [.zLinearityCalculation, .noArbitraryMultiplier,
      .sharedObstruction] }

def statisticsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .actualMultiplierStatistics,
    kind := .branchOccupationStatistics,
    dependsOn := [.conditionalHerbertProposal,
      .linearityReplicationObstruction],
    steps := [.supplyActualStatistics, .deriveBornOutcomeProbabilities,
      .deriveOccupationSourceFormula,
      .supplySameDistributionCalculation, .deriveSameDistribution,
      .supplySingleRunNoReadoutBridge,
      .supplySingleRunSignalReadoutBridge, .deriveSingleRunNoSignal],
    outputs := [.actualStatistics, .bornOutcomeProbabilities,
      .occupationSourceFormula, .sameDistribution, .singleRunNoSignal] }

def causalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .causalInterpretation,
    kind := .linearityAndCausality,
    dependsOn := [.repeatedExperimentCommutativity,
      .actualMultiplierStatistics],
    steps := [.supplyCausalAssessmentCalculation, .interpretCausalRole],
    outputs := [.causalAssessment] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.repeatedExperimentCommutativity,
      .conditionalHerbertProposal, .linearityReplicationObstruction,
      .actualMultiplierStatistics, .causalInterpretation],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [repeatedRoute, proposalRoute, linearityRoute, statisticsRoute,
    causalRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Dieks EPR multiplier argument (1982)"
    sources := [originalPaper 271 "complete original article, pp. 271-272"]
    claims := claims
    steps := steps
    mainConclusion := .noArbitraryMultiplier }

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
    repeatedRoute.dependsOn = [] ∧
      proposalRoute.dependsOn = [.repeatedExperimentCommutativity] ∧
      linearityRoute.dependsOn = [] ∧
      statisticsRoute.dependsOn =
        [.conditionalHerbertProposal, .linearityReplicationObstruction] ∧
      causalRoute.dependsOn =
        [.repeatedExperimentCommutativity, .actualMultiplierStatistics] ∧
      completeRoute.dependsOn =
        [.repeatedExperimentCommutativity, .conditionalHerbertProposal,
          .linearityReplicationObstruction, .actualMultiplierStatistics,
          .causalInterpretation] := by
  native_decide

theorem repeated_and_proposal_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateRepeatedSetup =
        some ([], .repeatedSetup) ∧
      argument.stepRule? .supplyCommutativityCalculation =
        some ([], .commutativityCalculation) ∧
      argument.stepRule? .supplyRepeatedNoReadoutBridge =
        some ([], .repeatedNoReadoutBridge) ∧
      argument.stepRule? .supplyRepeatedSignalReadoutBridge =
        some ([], .repeatedSignalReadoutBridge) ∧
      argument.stepRule? .stateMultiplierLocalSetup =
        some ([], .multiplierLocalSetup) ∧
      argument.stepRule? .supplyNaiveXPrediction =
        some ([], .naiveXPrediction) ∧
      argument.stepRule? .supplyNaiveZPrediction =
        some ([], .naiveZPrediction) ∧
      argument.stepRule? .supplyPatternDistinguishability =
        some ([], .patternsDistinguishable) ∧
      argument.stepRule? .supplyConditionalSignal =
        some ([], .conditionalSignal) := by
  native_decide

theorem linearity_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateXBasisSetup =
        some ([], .xBasisSetup) ∧
      argument.stepRule? .supplyOutputUniqueness =
        some ([], .outputUniqueness) ∧
      argument.stepRule? .supplyZLinearityCalculation =
        some ([], .zLinearityCalculation) ∧
      argument.stepRule? .supplyRequiredZCalculation =
        some ([], .requiredZCalculation) ∧
      argument.stepRule? .supplyBurstMismatch =
        some ([], .burstMismatch) := by
  native_decide

theorem statistics_and_causal_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyActualStatistics =
        some ([], .actualStatistics) ∧
      argument.stepRule? .supplySameDistributionCalculation =
        some ([], .sameDistributionCalculation) ∧
      argument.stepRule? .supplySingleRunNoReadoutBridge =
        some ([], .singleRunNoReadoutBridge) ∧
      argument.stepRule? .supplySingleRunSignalReadoutBridge =
        some ([], .singleRunSignalReadoutBridge) ∧
      argument.stepRule? .supplyCausalAssessmentCalculation =
        some ([], .causalAssessmentCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveRepeatedNoSignal =
        some ([.repeatedSetup, .commutativityCalculation,
          .repeatedNoReadoutBridge, .repeatedSignalReadoutBridge],
          .repeatedNoSignal) ∧
      argument.stepRule? .deriveMultiplierSetup =
        some ([.repeatedSetup, .multiplierLocalSetup], .multiplierSetup) ∧
      argument.stepRule? .assembleConditionalProposal =
        some ([.multiplierSetup, .naiveXPrediction, .naiveZPrediction,
          .patternsDistinguishable, .conditionalSignal],
          .conditionalProposal) ∧
      argument.stepRule? .deriveNoArbitraryMultiplier =
        some ([.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
          .requiredZCalculation, .burstMismatch],
          .noArbitraryMultiplier) ∧
      argument.stepRule? .realizeSharedObstruction =
        some ([.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
          .requiredZCalculation, .burstMismatch],
          .sharedObstruction) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveBornOutcomeProbabilities =
        some ([.multiplierSetup, .zLinearityCalculation, .actualStatistics],
          .bornOutcomeProbabilities) ∧
      argument.stepRule? .deriveOccupationSourceFormula =
        some ([.multiplierSetup, .zLinearityCalculation, .actualStatistics,
          .bornOutcomeProbabilities],
          .occupationSourceFormula) ∧
      argument.stepRule? .deriveSameDistribution =
        some ([.multiplierSetup, .actualStatistics,
          .occupationSourceFormula, .sameDistributionCalculation],
          .sameDistribution) ∧
      argument.stepRule? .deriveSingleRunNoSignal =
        some ([.multiplierSetup, .zLinearityCalculation,
          .actualStatistics, .occupationSourceFormula, .sameDistribution,
          .singleRunNoReadoutBridge, .singleRunSignalReadoutBridge],
          .singleRunNoSignal) ∧
      argument.stepRule? .interpretCausalRole =
        some ([.repeatedNoSignal, .singleRunNoSignal,
          .causalAssessmentCalculation], .causalAssessment) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.repeatedNoSignal, .conditionalProposal,
          .sharedObstruction, .singleRunNoSignal, .causalAssessment],
          .completeResult) := by
  native_decide

theorem actual_signal_exclusion_depends_on_printed_occupation_formula :
    argument.ClaimReliesOnStep
        .singleRunNoSignal .deriveBornOutcomeProbabilities ∧
      argument.ClaimReliesOnStep
        .singleRunNoSignal .deriveOccupationSourceFormula ∧
      argument.ClaimReliesOnJustification
        .singleRunNoSignal .paperDerivation := by
  decide

theorem repeated_result_retains_imported_commutativity_input :
    argument.ClaimReliesOnJustification
      .repeatedNoSignal .importedResult := by
  decide

theorem causal_assessment_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .causalAssessment .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Dieks1982
