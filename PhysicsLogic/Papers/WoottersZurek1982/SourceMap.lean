import PhysicsLogic.Logic.Route

/-!
# Wootters-Zurek 1982 Source Map

This auxiliary module records source provenance, paper order, route
dependencies, and epistemic status. Proposition-valued physics remains in
`PhysicsLogic.Papers.WoottersZurek1982`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WoottersZurek1982

open PhysicsLogic.Logic

inductive Atom where
  | stokesReadoutCalculation
  | amplificationReadoutConsequence
  | eprProtocolSetup
  | cloningConditionalReadout
  | readoutConditionalSignal
  | conditionalEprThreat
  | protocolReadoutRequirement
  | protocolSignallingRequirement
  | polarizationAmplifierSetup
  | unitaryOutputUniqueness
  | linearSuperpositionCalculation
  | apparatusRecordCaseCalculation
  | requiredCloneOutputCalculation
  | outputMismatchCalculation
  | arbitraryAmplifierExcluded
  | sharedLinearReplicationObstruction
  | eprCloningSchemeFailure
  | specialStateScope
  | allQuantumSystemsGeneralization
  | scopeAssessment
  | stimulatedEmissionSetup
  | stimulatedEmissionNoiseCalculation
  | randomEmissionPreclusion
  | randomCompanionCalculation
  | stimulatedEmissionNotPerfectAmplifier
  | randomCompanionPrediction
  | replicationExperimentStatus
  | stimulatedEmissionAssessment
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | stokesCalculation
  | readoutConsequence
  | eprSetup
  | conditionalReadout
  | conditionalSignal
  | eprThreat
  | readoutRequirement
  | signallingRequirement
  | amplifierSetup
  | unitaryUniqueness
  | linearCalculation
  | apparatusCases
  | requiredCloneCalculation
  | mismatchCalculation
  | noArbitraryAmplifier
  | sharedObstruction
  | eprFailure
  | specialScope
  | allSystemsGeneralization
  | scopeResult
  | emissionSetup
  | emissionNoise
  | emissionPreclusion
  | companionCalculation
  | emissionNotAmplifier
  | companionPrediction
  | experimentStatus
  | emissionResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | supplyStokesCalculation
  | deriveReadoutConsequence
  | stateEprSetup
  | supplyConditionalReadout
  | supplyConditionalSignal
  | deriveConditionalEprThreat
  | stateReadoutRequirement
  | stateSignallingRequirement
  | stateAmplifierSetup
  | stateUnitaryOutputUniqueness
  | supplyLinearCalculation
  | supplyApparatusCases
  | supplyRequiredCloneCalculation
  | supplyMismatchCalculation
  | deriveNoArbitraryAmplifier
  | realizeSharedObstruction
  | deriveEprFailure
  | stateSpecialScope
  | supplyAllSystemsGeneralization
  | deriveScopeResult
  | stateEmissionSetup
  | supplyEmissionNoise
  | stateEmissionPreclusion
  | stateCompanionCalculation
  | deriveEmissionNotAmplifier
  | deriveCompanionPrediction
  | recordExperimentStatus
  | deriveEmissionResult
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | amplificationReadout
  | conditionalEprSignallingThreat
  | linearityReplicationObstruction
  | eprSchemeFailure
  | replicationScope
  | stimulatedEmissionAssessment
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | amplificationEnablesStateDetermination
  | conditionalEprCommunication
  | linearSuperpositionMismatch
  | noCloningBlocksSelectedProtocol
  | specialStateAndAllSystemScope
  | stimulatedAndSpontaneousEmission
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "W. K. Wootters and W. H. Zurek, A Single Quantum Cannot Be Cloned, Nature 299 (1982) 802-803"
    locator := "Nature p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .stokesCalculation .stokesReadoutCalculation .intermediate
      [originalPaper 802
        "argue that a beam of identical copies would permit Stokes-parameter determination of the original polarization"],
    paperClaim .readoutConsequence .amplificationReadoutConsequence
      .interpretation
      [originalPaper 802
        "state that perfect amplification would make the exact state ascertainable"],

    paperClaim .eprSetup .eprProtocolSetup .setupPremise
      [originalPaper 802
        "select a nonseparably correlated photon pair and remote linear-versus-circular measurement choices"],
    paperClaim .conditionalReadout .cloningConditionalReadout .intermediate
      [originalPaper 802
        "if the distant photon could be replicated, its precise polarization could reveal the first observer's measurement basis"],
    paperClaim .conditionalSignal .readoutConditionalSignal .intermediate
      [originalPaper 802
        "encode a message in the first observer's measurement choice once that choice is remotely readable"],
    paperClaim .eprThreat .conditionalEprThreat .intermediate
      [originalPaper 802
        "present faster-than-light communication as a conditional consequence of photon cloning"],
    paperClaim .readoutRequirement .protocolReadoutRequirement
      .setupPremise
      [originalPaper 802
        "the selected remote-basis readout is available only through the hypothetical replicated photon"],
    paperClaim .signallingRequirement .protocolSignallingRequirement
      .setupPremise
      [originalPaper 802
        "the selected communication scheme requires remote readout of the first observer's basis choice"],

    paperClaim .amplifierSetup .polarizationAmplifierSetup .setupPremise
      [originalPaper 802
        "equations (1)-(4) select distinct vertical and horizontal polarizations, a nontrivial 45-degree superposition, a ready apparatus, and exact amplification of the two basis polarizations"],
    paperClaim .unitaryUniqueness .unitaryOutputUniqueness .setupPremise
      [originalPaper 802
        "the selected quantum evolution has a unique complete output for the prepared input"],
    paperClaim .linearCalculation .linearSuperpositionCalculation .intermediate
      [originalPaper 802
        "linearity gives equation (4): the equal-record branch has alpha and beta same-polarization coefficients and zero mixed coefficients"],
    paperClaim .apparatusCases .apparatusRecordCaseCalculation .intermediate
      [originalPaper 802
        "physically distinguishable apparatus record rays give a mixed photon pair, while identical representatives give the pure branch superposition (5)",
       originalPaper 802
        "equation (4) retains alpha |A_vert>|vv> + beta |A_hor>|hh>"
        .normalizedStatement,
       originalPaper 802
        "normalized apparatus record rays determine the actual inner product <A_hor|A_vert>"
        .reconstructedStep,
       originalPaper 802
        "partial trace gives the two-by-two reduced photon density matrix with off-diagonal coherence alpha beta <A_hor|A_vert>"
        .reconstructedStep,
       originalPaper 802
        "actual reduced-state purity is Tr(rho^2), with physical mixing exactly when squared record overlap is below one"
        .reconstructedStep,
       originalPaper 802
        "unequal phase-equivalent record vectors describe the same ray and retain a pure photon state"
        .reconstructedStep,
       originalPaper 802
        "the missing mixed-polarization population in equation (4) excludes the tensor-square clone also for unequal phase-equivalent record representatives"
        .reconstructedStep,
       originalPaper 802
        "orthogonal records erase coherence but nonorthogonal distinguishable records retain partial coherence"
        .reconstructedStep],
    paperClaim .requiredCloneCalculation .requiredCloneOutputCalculation
      .intermediate
      [originalPaper 802
        "expand the required tensor square into alpha^2, alpha beta, alpha beta, and beta^2 ordered two-copy coefficients"],
    paperClaim .mismatchCalculation .outputMismatchCalculation .intermediate
      [originalPaper 802
        "the required clone output is identified with its normalized tensor-square density; the mixed-reduced-output versus pure-clone exclusion is then derived"],
    paperClaim .noArbitraryAmplifier .arbitraryAmplifierExcluded
      .mainConclusion
      [originalPaper 802
        "conclude that no apparatus can amplify an arbitrary polarization"],
    paperClaim .sharedObstruction .sharedLinearReplicationObstruction
      .mainConclusion
      [originalPaper 802
        "realize the selected basis-copying, superposition, linear-output, and mismatch inference"
        .normalizedStatement],

    paperClaim .eprFailure .eprCloningSchemeFailure .mainConclusion
      [originalPaper 802
        "the impossibility of cloning prohibits superluminal communication by the selected scheme"],

    paperClaim .specialScope .specialStateScope .intermediate
      [originalPaper 802
        "the argument does not rule out amplification of two special polarizations, and a distinguishing measurement can trigger it"],
    paperClaim .allSystemsGeneralization .allQuantumSystemsGeneralization
      .intermediate
      [originalPaper 802
        "the same linearity argument applies to any other quantum system"],
    paperClaim .scopeResult .scopeAssessment .mainConclusion
      [originalPaper 802
        "retain both the selected-state exception and the arbitrary-state generalization"],

    paperClaim .emissionSetup .stimulatedEmissionSetup .setupPremise
      [originalPaper 802
        "stimulated emission can emit a second photon with the incoming polarization"],
    paperClaim .emissionNoise .stimulatedEmissionNoiseCalculation
      .intermediate
      [originalPaper 803
        "quote Milonni's unpublished one-incoming-photon calculation: actual nonzero stimulated and spontaneous emission probabilities are equal and spontaneous polarization is independent of the input polarization"],
    paperClaim .emissionPreclusion .randomEmissionPreclusion
      .intermediate
      [originalPaper 803
        "interpret equal-probability random spontaneous emission as excluding perfect amplification"],
    paperClaim .companionCalculation .randomCompanionCalculation
      .intermediate
      [originalPaper 803
        "use a separate companion calculation to infer equal nonzero actual perfect-clone and randomly polarized spontaneous-photon counts"],
    paperClaim .emissionNotAmplifier .stimulatedEmissionNotPerfectAmplifier
      .mainConclusion
      [originalPaper 803
        "infer that stimulated emission is not perfect quantum amplification"],
    paperClaim .companionPrediction .randomCompanionPrediction
      .intermediate
      [originalPaper 803
        "predict one randomly polarized spontaneous photon for each actual perfect clone, with positive equal photon counts"],
    paperClaim .experimentStatus .replicationExperimentStatus .evidence
      [originalPaper 803
        "report that a photon-replication experiment is under way"],
    paperClaim .emissionResult .stimulatedEmissionAssessment .mainConclusion
      [originalPaper 803
        "retain one incoming photon, equal nonzero emission probabilities, input-independent spontaneous polarization, non-amplification, one-for-one actual photon counts, and deferred experiment status"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper 802
        "combine the linearity obstruction, EPR consequence, scope, and stimulated-emission assessment"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .supplyStokesCalculation, premises := [],
      conclusion := .stokesCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveReadoutConsequence, premises := [.stokesCalculation],
      conclusion := .readoutConsequence, inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateEprSetup, premises := [], conclusion := .eprSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyConditionalReadout, premises := [],
      conclusion := .conditionalReadout, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyConditionalSignal,
      premises := [],
      conclusion := .conditionalSignal, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveConditionalEprThreat,
      premises := [.eprSetup, .conditionalReadout, .conditionalSignal],
      conclusion := .eprThreat, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateReadoutRequirement, premises := [],
      conclusion := .readoutRequirement, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSignallingRequirement, premises := [],
      conclusion := .signallingRequirement, inference := .introduce,
      justification := .physicalPrinciple },

    { id := .stateAmplifierSetup, premises := [],
      conclusion := .amplifierSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateUnitaryOutputUniqueness, premises := [],
      conclusion := .unitaryUniqueness, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLinearCalculation, premises := [],
      conclusion := .linearCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyApparatusCases,
      premises := [],
      conclusion := .apparatusCases, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyRequiredCloneCalculation,
      premises := [],
      conclusion := .requiredCloneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyMismatchCalculation,
      premises := [],
      conclusion := .mismatchCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNoArbitraryAmplifier,
      premises := [.amplifierSetup, .unitaryUniqueness,
        .linearCalculation, .apparatusCases, .requiredCloneCalculation,
        .mismatchCalculation],
      conclusion := .noArbitraryAmplifier, inference := .obstruction,
      justification := .paperDerivation },
    { id := .realizeSharedObstruction,
      premises := [.amplifierSetup, .unitaryUniqueness,
        .linearCalculation, .apparatusCases, .requiredCloneCalculation,
        .mismatchCalculation],
      conclusion := .sharedObstruction,
      inference := .transport, justification := .logicalRule },

    { id := .deriveEprFailure,
      premises := [.eprThreat, .noArbitraryAmplifier,
        .readoutRequirement, .signallingRequirement],
      conclusion := .eprFailure, inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateSpecialScope, premises := [],
      conclusion := .specialScope, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyAllSystemsGeneralization,
      premises := [],
      conclusion := .allSystemsGeneralization,
      inference := .transport, justification := .paperDerivation },
    { id := .deriveScopeResult,
      premises := [.noArbitraryAmplifier, .specialScope,
        .allSystemsGeneralization],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEmissionSetup, premises := [],
      conclusion := .emissionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEmissionNoise, premises := [],
      conclusion := .emissionNoise, inference := .computation,
      justification := .importedResult },
    { id := .stateEmissionPreclusion, premises := [],
      conclusion := .emissionPreclusion, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateCompanionCalculation, premises := [],
      conclusion := .companionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEmissionNotAmplifier,
      premises := [.emissionSetup, .emissionNoise, .emissionPreclusion],
      conclusion := .emissionNotAmplifier, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveCompanionPrediction,
      premises := [.emissionSetup, .emissionNoise, .companionCalculation],
      conclusion := .companionPrediction, inference := .computation,
      justification := .paperDerivation },
    { id := .recordExperimentStatus, premises := [],
      conclusion := .experimentStatus, inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .deriveEmissionResult,
      premises := [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
        .companionPrediction, .experimentStatus],
      conclusion := .emissionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveCompleteResult,
      premises := [.sharedObstruction, .eprFailure, .scopeResult,
        .emissionResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .supplyStokesCalculation =>
      [originalPaper 802 "copies enable Stokes-parameter state determination"]
  | .deriveReadoutConsequence =>
      [originalPaper 802 "interpret amplification as exact-state readout"]
  | .stateEprSetup =>
      [originalPaper 802 "state the correlated-photon measurement-choice setup"]
  | .supplyConditionalReadout =>
      [originalPaper 802 "use hypothetical copies to identify the remote basis"]
  | .supplyConditionalSignal =>
      [originalPaper 802 "encode a message in the remote basis choice"]
  | .deriveConditionalEprThreat =>
      [originalPaper 802 "state the conditional faster-than-light consequence"]
  | .stateReadoutRequirement =>
      [originalPaper 802
        "retain cloning as the selected protocol's only remote-readout mechanism"]
  | .stateSignallingRequirement =>
      [originalPaper 802
        "retain remote basis readout as the selected protocol's signalling bridge"]
  | .stateAmplifierSetup =>
      [originalPaper 802
        "equations (1)-(4): distinct basis polarizations, nontrivial superposition, and exact basis amplification"]
  | .stateUnitaryOutputUniqueness =>
      [originalPaper 802 "retain unique output for the selected quantum evolution"]
  | .supplyLinearCalculation =>
      [originalPaper 802 "equation (4)"]
  | .supplyApparatusCases =>
      [originalPaper 802 "mixed-state versus equation (5) case split",
       originalPaper 802
        "reconstruct apparatus-record inner product, reduced two-photon density matrix, and Tr(rho^2) purity"
        .reconstructedStep,
       originalPaper 802
        "distinguish physically distinct record rays from unequal phase-equivalent vector representatives"
        .reconstructedStep]
  | .supplyRequiredCloneCalculation =>
      [originalPaper 802 "expand the required two-copy state"]
  | .supplyMismatchCalculation =>
      [originalPaper 802 "compare the linear and perfect-copy outputs"]
  | .deriveNoArbitraryAmplifier =>
      [originalPaper 802 "exclude an arbitrary-polarization amplifier"]
  | .realizeSharedObstruction =>
      [originalPaper 802 "normalize the linear state-replication route"]
  | .deriveEprFailure =>
      [originalPaper 802 "use no cloning to block the selected EPR scheme"]
  | .stateSpecialScope =>
      [originalPaper 802 "retain amplification of selected special states"]
  | .supplyAllSystemsGeneralization =>
      [originalPaper 802 "extend the same argument to all quantum systems"]
  | .deriveScopeResult =>
      [originalPaper 802 "combine special-state and arbitrary-state scope"]
  | .stateEmissionSetup =>
      [originalPaper 802 "introduce stimulated emission"]
  | .supplyEmissionNoise =>
      [originalPaper 803 "quote Milonni's spontaneous-emission calculation"]
  | .stateEmissionPreclusion =>
      [originalPaper 803 "retain random spontaneous emission as a perfect-amplifier obstruction"]
  | .stateCompanionCalculation =>
      [originalPaper 803 "retain the random-companion inference from the noise calculation"]
  | .deriveEmissionNotAmplifier =>
      [originalPaper 803 "exclude stimulated emission as perfect amplification"]
  | .deriveCompanionPrediction =>
      [originalPaper 803 "predict one random companion photon per clone"]
  | .recordExperimentStatus =>
      [originalPaper 803 "report the experiment as under way"]
  | .deriveEmissionResult =>
      [originalPaper 803 "assemble the stimulated-emission assessment"]
  | .deriveCompleteResult =>
      [originalPaper 802 "assemble the complete scoped argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def readoutRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .amplificationReadout,
    kind := .amplificationEnablesStateDetermination,
    dependsOn := [],
    steps := [.supplyStokesCalculation, .deriveReadoutConsequence],
    outputs := [.readoutConsequence] }

def eprThreatRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conditionalEprSignallingThreat,
    kind := .conditionalEprCommunication,
    dependsOn := [],
    steps := [.stateEprSetup, .supplyConditionalReadout,
      .supplyConditionalSignal, .deriveConditionalEprThreat],
    outputs := [.eprThreat] }

def linearityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearityReplicationObstruction,
    kind := .linearSuperpositionMismatch,
    dependsOn := [],
    steps := [.stateAmplifierSetup, .stateUnitaryOutputUniqueness,
      .supplyLinearCalculation, .supplyApparatusCases,
      .supplyRequiredCloneCalculation, .supplyMismatchCalculation,
      .deriveNoArbitraryAmplifier, .realizeSharedObstruction],
    outputs := [.noArbitraryAmplifier, .sharedObstruction] }

def eprFailureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .eprSchemeFailure,
    kind := .noCloningBlocksSelectedProtocol,
    dependsOn := [.conditionalEprSignallingThreat,
      .linearityReplicationObstruction],
    steps := [.stateReadoutRequirement, .stateSignallingRequirement,
      .deriveEprFailure],
    outputs := [.eprFailure] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .replicationScope,
    kind := .specialStateAndAllSystemScope,
    dependsOn := [.linearityReplicationObstruction],
    steps := [.stateSpecialScope, .supplyAllSystemsGeneralization,
      .deriveScopeResult],
    outputs := [.scopeResult] }

def emissionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stimulatedEmissionAssessment,
    kind := .stimulatedAndSpontaneousEmission,
    dependsOn := [],
    steps := [.stateEmissionSetup, .supplyEmissionNoise,
      .stateEmissionPreclusion, .stateCompanionCalculation,
      .deriveEmissionNotAmplifier, .deriveCompanionPrediction,
      .recordExperimentStatus, .deriveEmissionResult],
    outputs := [.emissionResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.linearityReplicationObstruction, .eprSchemeFailure,
      .replicationScope, .stimulatedEmissionAssessment],
    steps := [.deriveCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [readoutRoute, eprThreatRoute, linearityRoute, eprFailureRoute,
    scopeRoute, emissionRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Wootters-Zurek no-cloning argument (1982)"
    sources := [originalPaper 802 "complete original article, pp. 802-803"]
    claims := claims
    steps := steps
    mainConclusion := .noArbitraryAmplifier }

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
    readoutRoute.dependsOn = [] ∧
      eprThreatRoute.dependsOn = [] ∧
      linearityRoute.dependsOn = [] ∧
      eprFailureRoute.dependsOn =
        [.conditionalEprSignallingThreat,
          .linearityReplicationObstruction] ∧
      scopeRoute.dependsOn = [.linearityReplicationObstruction] ∧
      emissionRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.linearityReplicationObstruction, .eprSchemeFailure,
          .replicationScope, .stimulatedEmissionAssessment] := by
  native_decide

theorem readout_epr_and_linearity_source_contracts_are_premise_free :
    argument.stepRule? .supplyStokesCalculation =
        some ([], .stokesCalculation) ∧
      argument.stepRule? .stateEprSetup =
        some ([], .eprSetup) ∧
      argument.stepRule? .supplyConditionalReadout =
        some ([], .conditionalReadout) ∧
      argument.stepRule? .supplyConditionalSignal =
        some ([], .conditionalSignal) ∧
      argument.stepRule? .stateReadoutRequirement =
        some ([], .readoutRequirement) ∧
      argument.stepRule? .stateSignallingRequirement =
        some ([], .signallingRequirement) ∧
      argument.stepRule? .stateAmplifierSetup =
        some ([], .amplifierSetup) ∧
      argument.stepRule? .stateUnitaryOutputUniqueness =
        some ([], .unitaryUniqueness) ∧
      argument.stepRule? .supplyLinearCalculation =
        some ([], .linearCalculation) ∧
      argument.stepRule? .supplyApparatusCases =
        some ([], .apparatusCases) ∧
      argument.stepRule? .supplyRequiredCloneCalculation =
        some ([], .requiredCloneCalculation) ∧
      argument.stepRule? .supplyMismatchCalculation =
        some ([], .mismatchCalculation) := by
  native_decide

theorem scope_and_emission_source_contracts_are_premise_free :
    argument.stepRule? .stateSpecialScope =
        some ([], .specialScope) ∧
      argument.stepRule? .supplyAllSystemsGeneralization =
        some ([], .allSystemsGeneralization) ∧
      argument.stepRule? .stateEmissionSetup =
        some ([], .emissionSetup) ∧
      argument.stepRule? .supplyEmissionNoise =
        some ([], .emissionNoise) ∧
      argument.stepRule? .stateEmissionPreclusion =
        some ([], .emissionPreclusion) ∧
      argument.stepRule? .stateCompanionCalculation =
        some ([], .companionCalculation) ∧
      argument.stepRule? .recordExperimentStatus =
        some ([], .experimentStatus) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveReadoutConsequence =
        some ([.stokesCalculation], .readoutConsequence) ∧
      argument.stepRule? .deriveConditionalEprThreat =
        some ([.eprSetup, .conditionalReadout, .conditionalSignal],
          .eprThreat) ∧
      argument.stepRule? .deriveNoArbitraryAmplifier =
        some ([.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation,
          .mismatchCalculation], .noArbitraryAmplifier) ∧
      argument.stepRule? .realizeSharedObstruction =
        some ([.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation,
          .mismatchCalculation], .sharedObstruction) ∧
      argument.stepRule? .deriveEprFailure =
        some ([.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement], .eprFailure) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.noArbitraryAmplifier, .specialScope,
          .allSystemsGeneralization], .scopeResult) ∧
      argument.stepRule? .deriveEmissionNotAmplifier =
        some ([.emissionSetup, .emissionNoise, .emissionPreclusion],
          .emissionNotAmplifier) ∧
      argument.stepRule? .deriveCompanionPrediction =
        some ([.emissionSetup, .emissionNoise, .companionCalculation],
          .companionPrediction) ∧
      argument.stepRule? .deriveEmissionResult =
        some ([.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus], .emissionResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.sharedObstruction, .eprFailure, .scopeResult,
          .emissionResult], .completeResult) := by
  native_decide

theorem emission_result_retains_imported_noise_calculation :
    argument.ClaimReliesOnJustification
      .emissionResult .importedResult := by
  decide

theorem complete_result_retains_deferred_experiment_status :
    argument.ClaimReliesOnJustification
      .completeResult .deferredCalculation := by
  decide

end PhysicsLogic.Papers.WoottersZurek1982
