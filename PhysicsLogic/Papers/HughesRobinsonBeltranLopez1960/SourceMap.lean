import PhysicsLogic.Logic.Route

/-! # Hughes-Robinson-Beltran-Lopez 1960 Source Map -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Logic

inductive Atom where
  | selectedP2ModelSetup
  | atomicP2EnergyFormula
  | atomicScanSetup
  | atomicNullObservation
  | atomicBoundCalculation
  | establishedAtomicBound
  | printedAtomicReadout
  | oxygenComparisonAssessment
  | printedOxygenReadout
  | nuclearScanSetup
  | nuclearLineObservation
  | nuclearLineSignatureCalculation
  | excludedTripletOrBroadening
  | nuclearBoundCalculation
  | establishedNuclearBound
  | printedNuclearReadout
  | nuclearBoundStronger
  | selectedModelExclusionBridge
  | boundedSelectedModelRelation
  | scopeQualifications
  | scopedAnisotropyAssessment
  | assessmentSupportBridge
  | boundedModelSupport
deriving DecidableEq, Repr

inductive ClaimId where
  | modelSetup
  | atomicEnergyFormula
  | atomicSetup
  | atomicNull
  | atomicCalculation
  | atomicBound
  | atomicReadout
  | oxygenAssessment
  | oxygenReadout
  | nuclearSetup
  | nuclearObservation
  | nuclearSignatureCalculation
  | signatureExclusion
  | nuclearCalculation
  | nuclearBound
  | nuclearReadout
  | strongerBound
  | exclusionBridge
  | boundedModelRelation
  | scope
  | scopedAssessment
  | supportBridge
  | modelSupport
deriving DecidableEq, Repr

inductive StepId where
  | stateModelSetup
  | stateAtomicP2EnergyFormula
  | stateAtomicSetup
  | recordAtomicNull
  | supplyAtomicCalculation
  | deriveAtomicBound
  | retainPrintedAtomicReadout
  | recordOxygenComparison
  | retainPrintedOxygenReadout
  | stateNuclearSetup
  | recordNuclearLine
  | supplyNuclearSignatureCalculation
  | deriveSignatureExclusion
  | supplyNuclearCalculation
  | deriveNuclearBound
  | retainPrintedNuclearReadout
  | compareBounds
  | stateExclusionBridge
  | identifyBoundedModel
  | retainScope
  | deriveScopedAssessment
  | stateSupportBridge
  | deriveModelSupport
deriving DecidableEq, Repr

inductive RouteId where
  | selectedModel
  | atomicBound
  | oxygenComparison
  | nuclearBound
  | scopedAssessment
  | evidenceSupport
deriving DecidableEq, Repr

inductive RouteKind where
  | modelSignature
  | atomicNullConstraint
  | existingDataConstraint
  | nuclearLineConstraint
  | qualifiedCombination
  | epistemicSupport
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "V. W. Hughes, H. G. Robinson, and V. Beltran-Lopez, Upper Limit for the Anisotropy of Inertial Mass from Nuclear Resonance Experiments, Physical Review Letters 4 (1960) 342-344"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review Letters p. " ++ toString page ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .modelSetup .selectedP2ModelSetup .setupPremise
      [journalPage 342
        "galactic P2 anisotropic-mass model, distinct near/far galactic orientations, and its orientation-dependent atomic and nuclear signatures"],
    paperClaim .atomicEnergyFormula .atomicP2EnergyFormula .setupPremise
      [journalPage 342
        "equation (2): the anisotropic binding-energy contribution is the mass-anisotropy ratio times average kinetic energy times P2 of the galactic angle"],
    paperClaim .atomicSetup .atomicScanSetup .setupPremise
      [journalPage 343
        "chlorine Zeeman transition, distinct sidereal orientation change, Atomichron standard, and proton field stabilization"],
    paperClaim .atomicNull .atomicNullObservation .evidence
      [journalPage 343
        "no twelve-hour chlorine frequency variation within the reported experimental error"],
    paperClaim .atomicCalculation .atomicBoundCalculation .intermediate
      [journalPage 343
        "treat chlorine as an outer-shell hole moving in a Coulomb potential, then convert the finite frequency error into an anisotropy bound"
        .reconstructedStep],
    paperClaim .atomicBound .establishedAtomicBound .intermediate
      [journalPage 343 "reported chlorine atomic upper bound"],
    paperClaim .atomicReadout .printedAtomicReadout .intermediate
      [journalPage 343
        "retain 22 and 104 degrees, twelve hours, 9190 Mc/sec, 4730 gauss, 30 kc/sec, and the reported atomic and oxygen 10^-10 ratios"],
    paperClaim .oxygenAssessment .oxygenComparisonAssessment .evidence
      [journalPage 343
        "existing oxygen transition comparison supplies a separate, weaker bound"],
    paperClaim .oxygenReadout .printedOxygenReadout .intermediate
      [journalPage 343
        "retain the independent oxygen comparison's reported 10^-10 ratio"],
    paperClaim .nuclearSetup .nuclearScanSetup .setupPremise
      [journalPage 343
        "lithium-7 spin-three-halves ground-state resonance, distinct sidereal orientation change, and proton-stabilized field"],
    paperClaim .nuclearObservation .nuclearLineObservation .evidence
      [journalPage 343
        "single lithium line, measured width, expected instrumental width, and excess-width limit"],
    paperClaim .nuclearSignatureCalculation
      .nuclearLineSignatureCalculation .intermediate
      [journalPage 343
        "compare the single lithium line and excess-width allowance with the predicted resolved triplet or unresolved broadening"
        .reconstructedStep],
    paperClaim .signatureExclusion .excludedTripletOrBroadening
      .intermediate
      [journalPage 343
        "no broadening greater than the reported residual width can be attributed to the selected anisotropy signature"
        .reconstructedStep],
    paperClaim .nuclearCalculation .nuclearBoundCalculation .intermediate
      [journalPage 343
        "treat lithium-7 as a single p-three-halves proton in a central nuclear potential, then convert unresolved broadening into an anisotropy bound"
        .reconstructedStep],
    paperClaim .nuclearBound .establishedNuclearBound .mainConclusion
      [journalPage 343 "nuclear-resonance upper bound on the selected anisotropy"],
    paperClaim .nuclearReadout .printedNuclearReadout .intermediate
      [journalPage 343
        "retain 4700 gauss, 4.3 ppm, expected 5.0 plus-or-minus 1 ppm, at most 8 cycles/sec broadening, the 10^-20 ratio, and the quoted 3 x 10^-10 estimate"],
    paperClaim .strongerBound .nuclearBoundStronger .intermediate
      [journalPage 343
        "nuclear ground-state line gives a distinct and substantially greater sensitivity"],
    paperClaim .exclusionBridge .selectedModelExclusionBridge .intermediate
      [journalPage 343
        "within the stated Mach model, the calculated bound excludes the proposed galactic effect"
        .reconstructedStep],
    paperClaim .boundedModelRelation .boundedSelectedModelRelation .intermediate
      [journalPage 343
        "identify the bounded conclusion as a finite restriction of the tested P2 model"
        .reconstructedStep],
    paperClaim .scope .scopeQualifications .intermediate
      [journalPage 344
        "future narrower-line run, other angular dependences, and arbitrary directions remain to be studied"],
    paperClaim .scopedAssessment .scopedAnisotropyAssessment .mainConclusion
      [journalPage 343
        "model-scoped no-anisotropy conclusion at finite sensitivity, not exact universal isotropy"],
    paperClaim .supportBridge .assessmentSupportBridge .intermediate
      [journalPage 343
        "interpret the combined null bounds as support for the bounded selected model"
        .reconstructedStep],
    paperClaim .modelSupport .boundedModelSupport .evidence
      [journalPage 343
        "the reported observations support a finite bound on the selected P2 model"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelSetup, premises := [], conclusion := .modelSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateAtomicP2EnergyFormula, premises := [],
      conclusion := .atomicEnergyFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .stateAtomicSetup, premises := [],
      conclusion := .atomicSetup, inference := .introduce,
      justification := .importedResult },
    { id := .recordAtomicNull, premises := [],
      conclusion := .atomicNull, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .supplyAtomicCalculation,
      premises := [],
      conclusion := .atomicCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveAtomicBound,
      premises := [.modelSetup, .atomicEnergyFormula, .atomicSetup,
        .atomicNull, .atomicCalculation],
      conclusion := .atomicBound, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedAtomicReadout,
      premises := [.atomicBound], conclusion := .atomicReadout,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .recordOxygenComparison, premises := [],
      conclusion := .oxygenAssessment, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .retainPrintedOxygenReadout,
      premises := [.oxygenAssessment], conclusion := .oxygenReadout,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .stateNuclearSetup, premises := [],
      conclusion := .nuclearSetup, inference := .introduce,
      justification := .importedResult },
    { id := .recordNuclearLine, premises := [],
      conclusion := .nuclearObservation, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .supplyNuclearSignatureCalculation,
      premises := [],
      conclusion := .nuclearSignatureCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSignatureExclusion,
      premises := [.modelSetup, .nuclearSetup, .nuclearObservation,
        .nuclearSignatureCalculation],
      conclusion := .signatureExclusion, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyNuclearCalculation,
      premises := [],
      conclusion := .nuclearCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveNuclearBound,
      premises := [.modelSetup, .nuclearSetup, .nuclearObservation,
        .signatureExclusion, .nuclearCalculation],
      conclusion := .nuclearBound, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedNuclearReadout,
      premises := [.nuclearBound], conclusion := .nuclearReadout,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .compareBounds, premises := [],
      conclusion := .strongerBound, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateExclusionBridge,
      premises := [], conclusion := .exclusionBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .identifyBoundedModel,
      premises := [],
      conclusion := .boundedModelRelation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainScope, premises := [], conclusion := .scope,
      inference := .obstruction, justification := .openObligation },
    { id := .deriveScopedAssessment,
      premises := [.atomicBound, .oxygenAssessment, .nuclearBound,
        .strongerBound, .exclusionBridge, .boundedModelRelation, .scope],
      conclusion := .scopedAssessment, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSupportBridge, premises := [],
      conclusion := .supportBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveModelSupport,
      premises := [.scopedAssessment, .supportBridge],
      conclusion := .modelSupport, inference := .evidentialSupport,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .stateModelSetup => [journalPage 342 "state the selected anisotropy model"]
  | .stateAtomicP2EnergyFormula =>
      [journalPage 342
        "retain equation (2)'s P2 anisotropic binding-energy formula"]
  | .stateAtomicSetup => [journalPage 343 "assemble the atomic scan"]
  | .recordAtomicNull => [journalPage 343 "record the chlorine null result"]
  | .supplyAtomicCalculation =>
      [journalPage 343
        "apply the chlorine outer-shell-hole Coulomb model"
        .reconstructedStep]
  | .deriveAtomicBound =>
      [journalPage 343 "derive the atomic upper bound" .reconstructedStep]
  | .retainPrintedAtomicReadout =>
      [journalPage 343
        "retain the printed finite chlorine and oxygen readout from the established atomic bound"
        .reconstructedStep]
  | .recordOxygenComparison => [journalPage 343 "retain oxygen comparison"]
  | .retainPrintedOxygenReadout =>
      [journalPage 343
        "retain the printed finite oxygen readout from the independent comparison"
        .reconstructedStep]
  | .stateNuclearSetup => [journalPage 343 "assemble the lithium experiment"]
  | .recordNuclearLine => [journalPage 343 "record the single-line result"]
  | .supplyNuclearSignatureCalculation =>
      [journalPage 343
        "compare the line shape with the triplet-or-broadening prediction"
        .reconstructedStep]
  | .deriveSignatureExclusion =>
      [journalPage 343
        "retain the finite residual-width exclusion of the predicted signature"
        .reconstructedStep]
  | .supplyNuclearCalculation =>
      [journalPage 343
        "apply the lithium single-p-three-halves-proton central-potential model"
        .reconstructedStep]
  | .deriveNuclearBound =>
      [journalPage 343 "derive the nuclear bound" .reconstructedStep]
  | .retainPrintedNuclearReadout =>
      [journalPage 343
        "retain the printed finite lithium readout from the established nuclear bound"
        .reconstructedStep]
  | .compareBounds => [journalPage 343 "compare sensitivities"]
  | .stateExclusionBridge =>
      [journalPage 343 "interpret the model-scoped bound" .reconstructedStep]
  | .identifyBoundedModel =>
      [journalPage 343 "bind the finite bound to the tested P2 model"
        .reconstructedStep]
  | .retainScope => [journalPage 344 "retain future tests"]
  | .deriveScopedAssessment =>
      [journalPage 343 "combine the selected bounds" .reconstructedStep]
  | .stateSupportBridge =>
      [journalPage 343 "interpret as finite model support" .reconstructedStep]
  | .deriveModelSupport =>
      [journalPage 343 "derive bounded-model support" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def selectedModelRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selectedModel, kind := .modelSignature, dependsOn := [],
    steps := [.stateModelSetup, .stateAtomicP2EnergyFormula],
    outputs := [.modelSetup, .atomicEnergyFormula] }

def atomicBoundRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .atomicBound, kind := .atomicNullConstraint,
    dependsOn := [.selectedModel],
    steps := [.stateAtomicSetup, .recordAtomicNull,
      .supplyAtomicCalculation, .deriveAtomicBound,
      .retainPrintedAtomicReadout],
    outputs := [.atomicBound, .atomicReadout] }

def oxygenComparisonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oxygenComparison, kind := .existingDataConstraint,
    dependsOn := [.selectedModel],
    steps := [.recordOxygenComparison, .retainPrintedOxygenReadout],
    outputs := [.oxygenAssessment, .oxygenReadout] }

def nuclearBoundRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nuclearBound, kind := .nuclearLineConstraint,
    dependsOn := [.selectedModel],
    steps := [.stateNuclearSetup, .recordNuclearLine,
      .supplyNuclearSignatureCalculation, .deriveSignatureExclusion,
      .supplyNuclearCalculation, .deriveNuclearBound,
      .retainPrintedNuclearReadout],
    outputs := [.nuclearBound, .nuclearReadout] }

def scopedAssessmentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopedAssessment, kind := .qualifiedCombination,
    dependsOn := [.atomicBound, .oxygenComparison, .nuclearBound],
    steps := [.compareBounds, .stateExclusionBridge, .identifyBoundedModel,
      .retainScope,
      .deriveScopedAssessment], outputs := [.scope, .scopedAssessment] }

def evidenceSupportRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evidenceSupport, kind := .epistemicSupport,
    dependsOn := [.scopedAssessment],
    steps := [.stateSupportBridge, .deriveModelSupport],
    outputs := [.modelSupport] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [selectedModelRoute, atomicBoundRoute, oxygenComparisonRoute,
    nuclearBoundRoute, scopedAssessmentRoute, evidenceSupportRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hughes, Robinson, and Beltran-Lopez 1960 anisotropy bounds"
    sources := [originalPaper "complete original article, pp. 342-344"
      .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedAssessment }

def routedArgument : RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    selectedModelRoute.dependsOn = [] /\
      atomicBoundRoute.dependsOn = [.selectedModel] /\
      oxygenComparisonRoute.dependsOn = [.selectedModel] /\
      nuclearBoundRoute.dependsOn = [.selectedModel] /\
      scopedAssessmentRoute.dependsOn =
        [.atomicBound, .oxygenComparison, .nuclearBound] /\
      evidenceSupportRoute.dependsOn = [.scopedAssessment] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateModelSetup = some ([], .modelSetup) /\
      argument.stepRule? .stateAtomicP2EnergyFormula =
        some ([], .atomicEnergyFormula) /\
      argument.stepRule? .stateAtomicSetup = some ([], .atomicSetup) /\
      argument.stepRule? .recordAtomicNull = some ([], .atomicNull) /\
      argument.stepRule? .supplyAtomicCalculation =
        some ([], .atomicCalculation) /\
      argument.stepRule? .recordOxygenComparison =
        some ([], .oxygenAssessment) /\
      argument.stepRule? .stateNuclearSetup = some ([], .nuclearSetup) /\
      argument.stepRule? .recordNuclearLine =
        some ([], .nuclearObservation) /\
      argument.stepRule? .supplyNuclearSignatureCalculation =
        some ([], .nuclearSignatureCalculation) := by
  native_decide

theorem interpretive_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyNuclearCalculation =
        some ([], .nuclearCalculation) /\
      argument.stepRule? .compareBounds = some ([], .strongerBound) /\
      argument.stepRule? .stateExclusionBridge =
        some ([], .exclusionBridge) /\
      argument.stepRule? .identifyBoundedModel =
        some ([], .boundedModelRelation) /\
      argument.stepRule? .retainScope = some ([], .scope) /\
      argument.stepRule? .stateSupportBridge =
        some ([], .supportBridge) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveAtomicBound =
        some ([.modelSetup, .atomicEnergyFormula, .atomicSetup, .atomicNull,
          .atomicCalculation], .atomicBound) /\
      argument.stepRule? .retainPrintedAtomicReadout =
        some ([.atomicBound], .atomicReadout) /\
      argument.stepRule? .retainPrintedOxygenReadout =
        some ([.oxygenAssessment], .oxygenReadout) /\
      argument.stepRule? .deriveSignatureExclusion =
        some ([.modelSetup, .nuclearSetup, .nuclearObservation,
          .nuclearSignatureCalculation], .signatureExclusion) /\
      argument.stepRule? .deriveNuclearBound =
        some ([.modelSetup, .nuclearSetup, .nuclearObservation,
          .signatureExclusion, .nuclearCalculation], .nuclearBound) /\
      argument.stepRule? .retainPrintedNuclearReadout =
        some ([.nuclearBound], .nuclearReadout) /\
      argument.stepRule? .deriveScopedAssessment =
        some ([.atomicBound, .oxygenAssessment, .nuclearBound,
          .strongerBound, .exclusionBridge, .boundedModelRelation,
          .scope], .scopedAssessment) /\
      argument.stepRule? .deriveModelSupport =
        some ([.scopedAssessment, .supportBridge], .modelSupport) := by
  native_decide

theorem printed_readouts_are_retained_from_reported_bounds :
    argument.stepRule? .retainPrintedAtomicReadout =
        some ([.atomicBound], .atomicReadout) /\
      argument.stepRule? .retainPrintedOxygenReadout =
        some ([.oxygenAssessment], .oxygenReadout) /\
      argument.stepRule? .retainPrintedNuclearReadout =
        some ([.nuclearBound], .nuclearReadout) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .atomicBound .stateModelSetup /\
      argument.ClaimReliesOnStep
        .atomicBound .stateAtomicP2EnergyFormula /\
      argument.ClaimReliesOnStep .nuclearBound .stateModelSetup /\
      argument.ClaimReliesOnStep .scopedAssessment .deriveAtomicBound /\
      argument.ClaimReliesOnStep
        .scopedAssessment .deriveNuclearBound /\
      argument.ClaimReliesOnStep
        .modelSupport .deriveScopedAssessment := by
  native_decide

theorem model_calculations_retain_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .atomicBound .controlledApproximation /\
    argument.ClaimReliesOnJustification
      .nuclearBound .controlledApproximation := by
  decide

theorem scope_retains_open_obligation_status :
    argument.ClaimReliesOnJustification .scope .openObligation := by
  decide

end PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960
