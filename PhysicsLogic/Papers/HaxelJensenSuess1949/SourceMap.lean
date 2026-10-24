import PhysicsLogic.Logic.Route

/-!
# Haxel-Jensen-Suess 1949 Source Map

Auxiliary provenance and paper order for the original magic-number letter.
Physical semantics are defined in
`PhysicsLogic.Papers.HaxelJensenSuess1949`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HaxelJensenSuess1949

open PhysicsLogic.Logic

inductive Atom where
  | levelClassificationSetup
  | oscillatorTableCalculation
  | oscillatorSpinOrbitCalculation
  | classifiedSplitLevels
  | magicClosureCalculation
  | successiveGroupHighJEnergyPlacement
  | displayedMagicClosures
  | empiricalScopeAssessment
  | qualifiedMagicNumberExplanation
deriving DecidableEq, Repr

inductive ClaimId where
  | classificationSetup
  | oscillatorTable
  | classificationCalculation
  | classificationResult
  | closureCalculation
  | highJEnergyPlacement
  | closureResult
  | assessment
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateClassificationSetup
  | supplyOscillatorTableCalculation
  | supplyClassificationCalculation
  | deriveClassificationResult
  | supplyClosureCalculation
  | deriveHighJEnergyPlacement
  | deriveClosureResult
  | stateAssessment
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | levelClassification
  | magicClosures
  | qualifiedAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | oscillatorAnharmonicSpinOrbitClassification
  | markedHighestJClosureCounting
  | empiricalAndModelScopeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "O. Haxel, J. H. D. Jensen, and H. E. Suess, On the Magic Numbers in Nuclear Structure, Physical Review 75 (1949), 1766"
    locator := locator ++ ": " ++ description
    relation := relation }

def page
    (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper "journal page 1766" description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .classificationSetup .levelClassificationSetup
      .setupPremise
      [page
        "describe the field of the existing nucleons acting on the last one by an isotropic oscillator as a first approximation"],
    paperClaim .oscillatorTable .oscillatorTableCalculation
      .intermediate
      [page
        "define each isotropic-oscillator level label by r = r1 + r2 + r3 for three orthogonal oscillator quantum numbers, then Table I columns 1 through 3 print r = 1 through 7 and the complete oscillator multiplicities and cumulative sums through r = 6",
       page
        "reconstruct the zero-based oscillator excitation N = r - 1, spatial degeneracies (N + 1)(N + 2)/2 = 1, 3, 6, 10, 15, 21; multiply by two nucleon spin states to obtain group occupancies 2, 6, 12, 20, 30, 42; add each actual predecessor occupancy to obtain cumulative totals 2, 8, 20, 40, 70, 112 with 3C = (N + 1)(N + 2)(N + 3)"
        .reconstructedStep,
       page
        "Table I starts the l = 0 ground shell at r = 1 even though the text writes r = r1 + r2 + r3; actual zero-based Cartesian occupations instead satisfy N = nx + ny + nz and r = nx + ny + nz + 1"
        .reconstructedStep,
       page
        "the unique physical ground occupation triple is (0,0,0), not any of the three one-quantum states; the r = 4 shell has N = 3 and exactly ten complete Cartesian occupation triples, distinct from the printed source-coordinate convention"
        .reconstructedStep],
    paperClaim .classificationCalculation .oscillatorSpinOrbitCalculation
      .intermediate
      [page
        "use the printed oscillator table, split groups by orbital angular momentum with the explicit opposite-parity relation between l and r, reconstruct matching parity between l and zero-based N = r - 1, retain l=2 through 6 and doubled-j values 5 through 13 for the marked high-j terms, then split each l term into j=l plus or minus one half"
        .reconstructedStep,
       page
        "realize partner energies with one effective E0 plus c L.S interaction per parent orbital; the angular-Casimir formula makes the assumed splitting explicit without claiming that the letter calculates a microscopic Yukawa force or radial matrix element"
        .reconstructedStep],
    paperClaim .classificationResult .classifiedSplitLevels
      .mainConclusion
      [page
        "Table I gives the resulting j terms and multiplicities",
       page
        "retain the actual 2j + 1 capacities 6, 8, 10, 12, 14 for the marked d5/2, f7/2, g9/2, h11/2, and i13/2 terms"
        .reconstructedStep],

    paperClaim .closureCalculation .magicClosureCalculation .intermediate
      [page
        "move the highest-j term of the next oscillator group into the completed preceding group: the r=4 f7/2 term contributes eight states to the completed r=3 total of 20, yielding 20+8=28 before the five counts are assembled"
        .reconstructedStep],
    paperClaim .highJEnergyPlacement .successiveGroupHighJEnergyPlacement
      .mainConclusion
      [page
        "particularly marked splitting places each next-group highest-j term above the completed preceding group and below the remaining parent-group levels; the residual lower bound must also bound the actual lower-j partner from the same interaction, with quantified bounds on every completed-prefix orbital and every remaining parent-group branch"
        .reconstructedStep],
    paperClaim .closureResult .displayedMagicClosures .mainConclusion
      [page
        "a simple explanation of the displayed magic numbers 14, 28, 50, 82, and 126 follows from the oscillator model and particularly marked high-j splitting",
       page
        "project the displayed five-number result to the higher subset 28, 50, 82, and 126 used only by the shared Mayer/HJS adapter"
        .reconstructedStep],

    paperClaim .assessment .empiricalScopeAssessment .evidence
      [page
        "state qualified agreement with known odd-mass spins and magnetic moments, prefer the anharmonic oscillator because the force range is not notably smaller than the nuclear radius, and defer a more detailed account to three communications",
       page
        "retain the common-higher-pattern empirical match and spin-orbit account as a reconstructed bridge from the displayed magic-number calculation to the shared shell-closure interface"
        .reconstructedStep],
    paperClaim .completeResult .qualifiedMagicNumberExplanation
      .mainConclusion
      [page
        "combine the anharmonic pre-spin-orbit classification, closure count, empirical agreement, qualified explanation, model preference, and deferred detailed account; do not turn that deferral into an assertion about an exact many-body derivation"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateClassificationSetup, premises := [],
      conclusion := .classificationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyOscillatorTableCalculation,
      premises := [],
      conclusion := .oscillatorTable,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyClassificationCalculation,
      premises := [],
      conclusion := .classificationCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveClassificationResult,
      premises :=
        [.classificationSetup, .oscillatorTable, .classificationCalculation],
      conclusion := .classificationResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyClosureCalculation,
      premises := [],
      conclusion := .closureCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveHighJEnergyPlacement,
      premises := [.classificationResult, .closureCalculation],
      conclusion := .highJEnergyPlacement,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveClosureResult,
      premises :=
        [.classificationResult, .highJEnergyPlacement, .closureCalculation],
      conclusion := .closureResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateAssessment, premises := [],
      conclusion := .assessment, inference := .evidentialSupport,
      justification := .openObligation },
    { id := .deriveCompleteResult,
      premises := [.closureResult, .assessment],
      conclusion := .completeResult,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateClassificationSetup =>
      [page "state the isotropic-oscillator first approximation"]
  | .supplyOscillatorTableCalculation =>
      [page
        "record the nonvacuous r = r1 + r2 + r3 oscillator-state characterization together with the r labels, oscillator multiplicities, and cumulative sums from Table I",
       page
        "distinguish the literal printed source-coordinate equation from physical zero-based Cartesian occupations: N = nx + ny + nz, r = nx + ny + nz + 1, the unique (0,0,0) ground state, and all ten r = 4 occupation states"
        .reconstructedStep]
  | .supplyClassificationCalculation =>
      [page "apply the printed table, explicit opposite-parity orbital rule, marked l and doubled-j values, and spin-orbit classification using a reconstructed common effective interaction for both partners"
        .reconstructedStep]
  | .deriveClassificationResult =>
      [page "record the j-term multiplicities in Table I"]
  | .supplyClosureCalculation =>
      [page "sum completed groups with the next highest-j term and retain the assembly bridge to the displayed pattern"
        .reconstructedStep]
  | .deriveHighJEnergyPlacement =>
      [page
        "combine successive oscillator-group labels with strict predecessor-edge, shifted-high-j, and residual-parent-group energy inequalities, retaining the actual lower-j partner above the residual lower bound"
        .reconstructedStep]
  | .deriveClosureResult =>
      [page
        "derive the displayed magic-number sequence from the completed-group plus next-highest-j filling rule, then project the common higher subset only for the shared adapter"
        .reconstructedStep]
  | .stateAssessment =>
      [page "retain stated odd-mass agreement, reconstructed common-higher empirical comparison, potential preference, and deferred detail"
        .reconstructedStep]
  | .deriveCompleteResult =>
      [page "assemble the qualified explanation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def classificationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .levelClassification,
    kind := .oscillatorAnharmonicSpinOrbitClassification,
    dependsOn := [],
    steps := [.stateClassificationSetup,
      .supplyOscillatorTableCalculation, .supplyClassificationCalculation,
      .deriveClassificationResult],
    outputs := [.classificationSetup, .oscillatorTable,
      .classificationCalculation, .classificationResult] }

def closureRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magicClosures, kind := .markedHighestJClosureCounting,
    dependsOn := [.levelClassification],
    steps := [.supplyClosureCalculation, .deriveHighJEnergyPlacement,
      .deriveClosureResult],
    outputs := [.closureCalculation, .highJEnergyPlacement, .closureResult] }

def assessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedAssessment,
    kind := .empiricalAndModelScopeAssessment,
    dependsOn := [.magicClosures],
    steps := [.stateAssessment, .deriveCompleteResult],
    outputs := [.assessment, .completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [classificationRoute, closureRoute, assessmentRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Haxel-Jensen-Suess spin-orbit magic numbers (1949)"
    sources :=
      [originalPaper "complete original letter, journal page 1766"
        "primary source"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    classificationRoute.dependsOn = [] ∧
      closureRoute.dependsOn = [.levelClassification] ∧
      assessmentRoute.dependsOn = [.magicClosures] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds classificationRoute = [] ∧
      routedArgument.routeDependencyIds closureRoute =
        [.levelClassification] ∧
      routedArgument.routeDependencyIds assessmentRoute =
        [.magicClosures, .levelClassification] := by
  decide

theorem local_setup_step_does_not_claim_unearned_predecessors :
    argument.stepRule? .stateClassificationSetup =
      some ([], .classificationSetup) := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyOscillatorTableCalculation =
        some ([], .oscillatorTable) ∧
      argument.stepRule? .supplyClassificationCalculation =
        some ([], .classificationCalculation) ∧
      argument.stepRule? .supplyClosureCalculation =
        some ([], .closureCalculation) ∧
      argument.stepRule? .stateAssessment =
        some ([], .assessment) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveClassificationResult =
        some
          ([.classificationSetup, .oscillatorTable,
            .classificationCalculation],
            .classificationResult) ∧
      argument.stepRule? .deriveClosureResult =
        some
          ([.classificationResult, .highJEnergyPlacement,
            .closureCalculation],
            .closureResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some
          ([.closureResult, .assessment],
            .completeResult) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveClassificationResult =
        some
          ([.classificationSetup, .oscillatorTable,
            .classificationCalculation],
            .classificationResult) ∧
      argument.stepRule? .deriveClosureResult =
        some
          ([.classificationResult, .highJEnergyPlacement,
            .closureCalculation],
            .closureResult) ∧
      argument.stepRule? .deriveHighJEnergyPlacement =
        some ([.classificationResult, .closureCalculation],
          .highJEnergyPlacement) ∧
      argument.stepRule? .deriveCompleteResult =
        some
          ([.closureResult, .assessment],
            .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .closureResult .deriveClassificationResult ∧
      argument.ClaimReliesOnStep
        .closureResult .deriveHighJEnergyPlacement ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveClosureResult := by
  native_decide

theorem closure_result_retains_controlled_model_status :
    argument.ClaimReliesOnJustification
      .closureResult .controlledApproximation := by
  decide

theorem complete_result_retains_deferred_detail_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.HaxelJensenSuess1949
