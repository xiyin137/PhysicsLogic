import PhysicsLogic.Logic.Route

/-!
# Callan-Maldacena 1996 Source Map

Provenance and paper order for the original arXiv v1 author TeX. Physical
semantics and checked deductions remain in
`PhysicsLogic.Papers.CallanMaldacena1996`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallanMaldacena1996

open PhysicsLogic.Logic

inductive Atom where
  | extremalGravityInput
  | extremalGravityFormula
  | extremalGravityResult
  | extremalDbraneInput
  | extremalDbraneFormula
  | extremalDbraneResult
  | extremalMatchInput
  | extremalMatchResult
  | nearGravityInput
  | nearGravityFormula
  | nearGravityResult
  | nearDbraneInput
  | nearDbraneFormula
  | nearDbraneResult
  | nearMatchInput
  | nearMatchResult
  | radiationInput
  | radiationResult
  | scopeInput
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | extremalGravityPremises
  | extremalGravitySourceFormula
  | extremalGravityEntropy
  | extremalDbranePremises
  | extremalDbraneSourceFormula
  | extremalDbraneEntropy
  | extremalComparisonPremises
  | extremalEntropyMatch
  | nearGravityPremises
  | nearGravitySourceFormula
  | nearGravityEntropy
  | nearDbranePremises
  | nearDbraneSourceFormula
  | nearDbraneEntropy
  | nearComparisonPremises
  | nearEntropyMatch
  | radiationPremises
  | thermalRadiation
  | qualifications
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateExtremalGravity
  | retainExtremalGravitySourceFormula
  | deriveExtremalGravity
  | stateExtremalDbrane
  | retainExtremalDbraneSourceFormula
  | deriveExtremalDbrane
  | stateExtremalComparison
  | deriveExtremalMatch
  | stateNearGravity
  | retainNearGravitySourceFormula
  | deriveNearGravity
  | stateNearDbrane
  | retainNearDbraneSourceFormula
  | deriveNearDbrane
  | stateNearComparison
  | deriveNearMatch
  | stateRadiation
  | deriveRadiation
  | stateScope
  | deriveScopedConclusion
deriving DecidableEq, Repr

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. Callan and J. Maldacena, D-brane Approach to Black Hole Quantum Mechanics (1996)"
    locator :=
      "original arXiv hep-th/9602043v1 author TeX lines " ++ lines ++
        ": " ++ description
    relation := relation }

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .extremalGravityPremises,
      formula := .atom .extremalGravityInput, role := .setupPremise,
      sources :=
        [source "291-324, 329-492"
          "five-dimensional charged solution, horizon area, and controlled extremal setup"
          .directStatement] },
    { id := .extremalGravitySourceFormula,
      formula := .atom .extremalGravityFormula, role := .intermediate,
      sources :=
        [source "309-324, 441-443"
          "area-law entropy and S_e = 2 pi sqrt(N Q1 Q5) formula"
          .directStatement] },
    { id := .extremalGravityEntropy,
      formula := .atom .extremalGravityResult, role := .mainConclusion,
      sources :=
        [source "434-448"
          "area-law entropy S_e = 2 pi sqrt(N Q1 Q5)"
          .directStatement] },
    { id := .extremalDbranePremises,
      formula := .atom .extremalDbraneInput, role := .setupPremise,
      sources :=
        [source "495-600"
          "D1-D5 bound state, left-moving massless one-five strings, species count, and partition function"
          .directStatement] },
    { id := .extremalDbraneSourceFormula,
      formula := .atom .extremalDbraneFormula, role := .intermediate,
      sources :=
        [source "594-605"
          "d(N) asymptotic and microscopic entropy formula"
          .directStatement] },
    { id := .extremalDbraneEntropy,
      formula := .atom .extremalDbraneResult, role := .mainConclusion,
      sources :=
        [source "594-605"
          "large-N asymptotic degeneracy and microscopic entropy"
          .directStatement] },
    { id := .extremalComparisonPremises,
      formula := .atom .extremalMatchInput, role := .setupPremise,
      sources :=
        [source "497-505, 601-605"
          "the D-brane count and black-hole calculation refer to the same D1-D5-momentum sector"
          .directStatement] },
    { id := .extremalEntropyMatch,
      formula := .atom .extremalMatchResult, role := .mainConclusion,
      sources :=
        [source "601-605, 988-993"
          "extremal microscopic and horizon entropies agree"
          .directStatement] },
    { id := .nearGravityPremises,
      formula := .atom .nearGravityInput, role := .setupPremise,
      sources :=
        [source "291-324, 684-696"
          "balanced near-extremal Reissner-Nordstrom setup"
          .directStatement] },
    { id := .nearGravitySourceFormula,
      formula := .atom .nearGravityFormula, role := .intermediate,
      sources :=
        [source "315-324"
          "near-extremal horizon entropy increment formula"
          .directStatement] },
    { id := .nearGravityEntropy,
      formula := .atom .nearGravityResult, role := .mainConclusion,
      sources :=
        [source "313-324"
          "near-extremal area entropy and Hawking-temperature expansion"
          .directStatement] },
    { id := .nearDbranePremises,
      formula := .atom .nearDbraneInput, role := .setupPremise,
      sources :=
        [source "684-766"
          "uniform weak coupling, controlled non-BPS excitations, leading modes, balanced antibranes, and T-duality count"
          .directStatement] },
    { id := .nearDbraneSourceFormula,
      formula := .atom .nearDbraneFormula, role := .intermediate,
      sources :=
        [source "720-787"
          "balanced excitation ratios, three entropy increments, and excess-mass conversion"
          .directStatement] },
    { id := .nearDbraneEntropy,
      formula := .atom .nearDbraneResult, role := .mainConclusion,
      sources :=
        [source "720-787"
          "sum of oscillator and antibrane entropy increases"
          .directStatement] },
    { id := .nearComparisonPremises,
      formula := .atom .nearMatchInput, role := .setupPremise,
      sources :=
        [source "684-696, 733-787"
          "special balanced setup controls comparison with the nonextremal black hole"
          .reconstructedStep] },
    { id := .nearEntropyMatch,
      formula := .atom .nearMatchResult, role := .mainConclusion,
      sources :=
        [source "779-787, 993-1005"
          "near-extremal entropy has the same coefficient and mass dependence"
          .directStatement] },
    { id := .radiationPremises,
      formula := .atom .radiationInput, role := .setupPremise,
      sources :=
        [source "792-919"
          "opposite-moving open-string annihilation and thermal ensemble calculation"
          .directStatement] },
    { id := .thermalRadiation,
      formula := .atom .radiationResult, role := .mainConclusion,
      sources :=
        [source "920-928"
          "thermal spectrum and Hawking-temperature agreement"
          .directStatement] },
    { id := .qualifications,
      formula := .atom .scopeInput, role := .setupPremise,
      sources :=
        [source "929-950, 1010-1039"
          "normalization and very-near-extremal limitations, plus qualified information-loss interpretation"
          .directStatement] },
    { id := .scopedConclusion,
      formula := .atom .completeScopedResult, role := .mainConclusion,
      sources :=
        [source "958-1039"
          "entropy and temperature results retained with their stated limitations and interpretation"
          .reconstructedStep] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExtremalGravity, premises := [],
      conclusion := .extremalGravityPremises, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainExtremalGravitySourceFormula,
      premises := [.extremalGravityPremises],
      conclusion := .extremalGravitySourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExtremalGravity,
      premises := [.extremalGravityPremises, .extremalGravitySourceFormula],
      conclusion := .extremalGravityEntropy, inference := .computation,
      justification := .paperDerivation },
    { id := .stateExtremalDbrane, premises := [],
      conclusion := .extremalDbranePremises, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainExtremalDbraneSourceFormula,
      premises := [.extremalDbranePremises],
      conclusion := .extremalDbraneSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExtremalDbrane,
      premises := [.extremalDbranePremises, .extremalDbraneSourceFormula],
      conclusion := .extremalDbraneEntropy, inference := .computation,
      justification := .paperDerivation },
    { id := .stateExtremalComparison, premises := [],
      conclusion := .extremalComparisonPremises, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveExtremalMatch,
      premises :=
        [.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises],
      conclusion := .extremalEntropyMatch,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateNearGravity, premises := [],
      conclusion := .nearGravityPremises, inference := .introduce,
      justification := .controlledApproximation },
    { id := .retainNearGravitySourceFormula,
      premises := [.nearGravityPremises],
      conclusion := .nearGravitySourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNearGravity,
      premises := [.nearGravityPremises, .nearGravitySourceFormula],
      conclusion := .nearGravityEntropy, inference := .approximation,
      justification := .paperDerivation },
    { id := .stateNearDbrane, premises := [],
      conclusion := .nearDbranePremises, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainNearDbraneSourceFormula,
      premises := [.nearDbranePremises],
      conclusion := .nearDbraneSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNearDbrane,
      premises := [.nearDbranePremises, .nearDbraneSourceFormula],
      conclusion := .nearDbraneEntropy, inference := .computation,
      justification := .paperDerivation },
    { id := .stateNearComparison, premises := [],
      conclusion := .nearComparisonPremises, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveNearMatch,
      premises :=
        [.nearGravityEntropy, .nearDbraneEntropy, .nearComparisonPremises],
      conclusion := .nearEntropyMatch, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRadiation, premises := [],
      conclusion := .radiationPremises, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveRadiation,
      premises := [.nearDbraneEntropy, .radiationPremises],
      conclusion := .thermalRadiation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateScope, premises := [], conclusion := .qualifications,
      inference := .introduce, justification := .openObligation },
    { id := .deriveScopedConclusion,
      premises :=
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateExtremalGravity =>
      [source "291-492" "state the extremal gravity route" .reconstructedStep]
  | .retainExtremalGravitySourceFormula =>
      [source "309-324, 441-443"
        "retain the area-law and extremal entropy formulas" .reconstructedStep]
  | .deriveExtremalGravity =>
      [source "434-448" "perform the area-entropy calculation"
        .reconstructedStep]
  | .stateExtremalDbrane =>
      [source "495-600" "state the D-brane counting route"
        .reconstructedStep]
  | .retainExtremalDbraneSourceFormula =>
      [source "594-605"
        "retain the partition asymptotic and microscopic entropy formula"
        .reconstructedStep]
  | .deriveExtremalDbrane =>
      [source "594-605" "apply the partition-function asymptotics"
        .reconstructedStep]
  | .stateExtremalComparison =>
      [source "497-505, 601-605" "identify the common charge sector"
        .reconstructedStep]
  | .deriveExtremalMatch =>
      [source "601-605" "compare the two extremal entropy outputs"
        .reconstructedStep]
  | .stateNearGravity =>
      [source "291-324, 684-696" "state the near-extremal gravity regime"
        .reconstructedStep]
  | .retainNearGravitySourceFormula =>
      [source "315-324"
        "retain the near-extremal horizon increment formula"
        .reconstructedStep]
  | .deriveNearGravity =>
      [source "313-324" "expand the macroscopic entropy"
        .reconstructedStep]
  | .stateNearDbrane =>
      [source "684-766" "state the controlled near-extremal D-brane inputs"
        .reconstructedStep]
  | .retainNearDbraneSourceFormula =>
      [source "720-787"
        "retain balanced entropy increments and the mass conversion"
        .reconstructedStep]
  | .deriveNearDbrane =>
      [source "720-787" "compose the excitation entropy calculation"
        .reconstructedStep]
  | .stateNearComparison =>
      [source "684-696, 733-787" "state the special comparison control"
        .reconstructedStep]
  | .deriveNearMatch =>
      [source "779-787" "compare the near-extremal entropy formulas"
        .reconstructedStep]
  | .stateRadiation =>
      [source "792-919" "state the open-to-closed-string decay setup"
        .reconstructedStep]
  | .deriveRadiation =>
      [source "920-928" "derive the thermal-temperature output"
        .reconstructedStep]
  | .stateScope =>
      [source "929-950, 1010-1039" "retain limitations and interpretation"
        .reconstructedStep]
  | .deriveScopedConclusion =>
      [source "958-1039" "attach scope to all established results"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | extremalGravity
  | extremalDbrane
  | extremalMatch
  | nearGravity
  | nearDbrane
  | nearMatch
  | thermalRadiation
  | scopedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | supergravityEntropy
  | dbraneStateCounting
  | sameSectorComparison
  | nearExtremalExpansion
  | controlledNonBPSCounting
  | thermalDecay
  | qualifiedInterpretation
deriving DecidableEq, Repr

def extremalGravityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .extremalGravity, kind := .supergravityEntropy,
    dependsOn := [],
    steps := [.stateExtremalGravity, .retainExtremalGravitySourceFormula,
      .deriveExtremalGravity],
    outputs := [.extremalGravityEntropy] }

def extremalDbraneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .extremalDbrane, kind := .dbraneStateCounting,
    dependsOn := [],
    steps := [.stateExtremalDbrane, .retainExtremalDbraneSourceFormula,
      .deriveExtremalDbrane],
    outputs := [.extremalDbraneEntropy] }

def extremalMatchRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .extremalMatch, kind := .sameSectorComparison,
    dependsOn := [.extremalGravity, .extremalDbrane],
    steps := [.stateExtremalComparison, .deriveExtremalMatch],
    outputs := [.extremalEntropyMatch] }

def nearGravityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nearGravity, kind := .nearExtremalExpansion,
    dependsOn := [],
    steps := [.stateNearGravity, .retainNearGravitySourceFormula,
      .deriveNearGravity],
    outputs := [.nearGravityEntropy] }

def nearDbraneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nearDbrane, kind := .controlledNonBPSCounting,
    dependsOn := [],
    steps := [.stateNearDbrane, .retainNearDbraneSourceFormula,
      .deriveNearDbrane],
    outputs := [.nearDbraneEntropy] }

def nearMatchRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nearMatch, kind := .sameSectorComparison,
    dependsOn := [.nearGravity, .nearDbrane],
    steps := [.stateNearComparison, .deriveNearMatch],
    outputs := [.nearEntropyMatch] }

def thermalRadiationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalRadiation, kind := .thermalDecay,
    dependsOn := [.nearDbrane],
    steps := [.stateRadiation, .deriveRadiation],
    outputs := [.thermalRadiation] }

def scopedConclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopedConclusion, kind := .qualifiedInterpretation,
    dependsOn := [.extremalMatch, .nearMatch, .thermalRadiation],
    steps := [.stateScope, .deriveScopedConclusion],
    outputs := [.scopedConclusion] }

def routes :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [extremalGravityRoute, extremalDbraneRoute, extremalMatchRoute,
    nearGravityRoute, nearDbraneRoute, nearMatchRoute,
    thermalRadiationRoute, scopedConclusionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Callan and Maldacena's 1996 D-brane black-hole argument"
    sources :=
      [source "1-1082" "complete original arXiv v1 submission"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    extremalGravityRoute.dependsOn = [] ∧
      extremalDbraneRoute.dependsOn = [] ∧
      extremalMatchRoute.dependsOn =
        [.extremalGravity, .extremalDbrane] ∧
      nearGravityRoute.dependsOn = [] ∧
      nearDbraneRoute.dependsOn = [] ∧
      nearMatchRoute.dependsOn = [.nearGravity, .nearDbrane] ∧
      thermalRadiationRoute.dependsOn = [.nearDbrane] ∧
      scopedConclusionRoute.dependsOn =
        [.extremalMatch, .nearMatch, .thermalRadiation] := by
  decide

theorem local_input_steps_are_premise_free :
    argument.stepRule? .stateExtremalGravity =
        some ([], .extremalGravityPremises) ∧
      argument.stepRule? .stateExtremalDbrane =
        some ([], .extremalDbranePremises) ∧
      argument.stepRule? .stateExtremalComparison =
        some ([], .extremalComparisonPremises) ∧
      argument.stepRule? .stateNearGravity =
        some ([], .nearGravityPremises) ∧
      argument.stepRule? .stateNearDbrane =
        some ([], .nearDbranePremises) ∧
      argument.stepRule? .stateNearComparison =
        some ([], .nearComparisonPremises) ∧
      argument.stepRule? .stateRadiation =
        some ([], .radiationPremises) ∧
      argument.stepRule? .stateScope =
        some ([], .qualifications) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveExtremalGravity =
        some ([.extremalGravityPremises, .extremalGravitySourceFormula],
          .extremalGravityEntropy) ∧
      argument.stepRule? .deriveExtremalDbrane =
        some ([.extremalDbranePremises, .extremalDbraneSourceFormula],
          .extremalDbraneEntropy) ∧
      argument.stepRule? .deriveExtremalMatch =
        some ([.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises], .extremalEntropyMatch) ∧
      argument.stepRule? .deriveNearGravity =
        some ([.nearGravityPremises, .nearGravitySourceFormula],
          .nearGravityEntropy) ∧
      argument.stepRule? .deriveNearDbrane =
        some ([.nearDbranePremises, .nearDbraneSourceFormula],
          .nearDbraneEntropy) ∧
      argument.stepRule? .deriveNearMatch =
        some ([.nearGravityEntropy, .nearDbraneEntropy,
          .nearComparisonPremises], .nearEntropyMatch) ∧
      argument.stepRule? .deriveRadiation =
        some ([.nearDbraneEntropy, .radiationPremises],
          .thermalRadiation) ∧
      argument.stepRule? .deriveScopedConclusion =
        some ([.extremalEntropyMatch, .nearEntropyMatch,
          .thermalRadiation, .qualifications], .scopedConclusion) := by
  decide

theorem formula_steps_recover_exact_source_formulas :
    argument.stepRule? .retainExtremalGravitySourceFormula =
        some ([.extremalGravityPremises],
          .extremalGravitySourceFormula) ∧
      argument.stepRule? .retainExtremalDbraneSourceFormula =
        some ([.extremalDbranePremises],
          .extremalDbraneSourceFormula) ∧
      argument.stepRule? .retainNearGravitySourceFormula =
        some ([.nearGravityPremises], .nearGravitySourceFormula) ∧
      argument.stepRule? .retainNearDbraneSourceFormula =
        some ([.nearDbranePremises], .nearDbraneSourceFormula) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .extremalEntropyMatch .deriveExtremalGravity ∧
      argument.ClaimReliesOnStep
        .extremalEntropyMatch .deriveExtremalDbrane ∧
      argument.ClaimReliesOnStep
        .nearEntropyMatch .deriveNearGravity ∧
      argument.ClaimReliesOnStep
        .nearEntropyMatch .deriveNearDbrane ∧
      argument.ClaimReliesOnStep
        .thermalRadiation .deriveNearDbrane ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveExtremalMatch ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveNearMatch ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveRadiation := by
  decide

theorem near_dbrane_entropy_retains_expectational_input :
    argument.ClaimReliesOnJustification
      .nearDbraneEntropy .authorExpectation := by
  decide

theorem near_entropy_match_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .nearEntropyMatch .controlledApproximation := by
  decide

theorem scoped_conclusion_retains_open_scope :
    argument.ClaimReliesOnJustification
      .scopedConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.CallanMaldacena1996
