import PhysicsLogic.Logic.Route

/-!
# Source Map for Chandrasekhar 1931

This auxiliary graph records the source order and epistemic provenance of the
original two-page note. The propositions interpreting its atoms live in
`Chandrasekhar1931.lean` and `Coverage.lean`; this graph supplies no physics
assumptions or proofs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Chandrasekhar1931

open PhysicsLogic.Logic

inductive Atom where
  | priorNonrelativisticSetup
  | priorNonrelativisticCalculation
  | priorNonrelativisticAssessment
  | relativisticEquationOfStateSetup
  | relativisticPressureAndCompositionCalculation
  | relativisticPressureAndComposition
  | relativisticEquationOfStateReductionCalculation
  | relativisticEquationOfState
  | polytropicMassLocalSetup
  | polytropicMassCalculation
  | uniquePolytropicMass
  | maximumMassInterpretationLocalSetup
  | maximumMassInterpretation
  | idealWhiteDwarfMassLimit
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | priorSetup
  | priorCalculation
  | priorAssessment
  | equationOfStateSetup
  | pressureCompositionCalculation
  | pressureCompositionResult
  | equationOfStateReductionCalculation
  | equationOfStateResult
  | massLocalSetup
  | massCalculation
  | massResult
  | limitLocalSetup
  | limitInterpretation
  | limitResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePriorSetup
  | supplyPriorCalculation
  | derivePriorAssessment
  | stateEquationOfStateSetup
  | supplyPressureCompositionCalculation
  | derivePressureComposition
  | supplyEquationOfStateReductionCalculation
  | deriveEquationOfState
  | stateMassLocalSetup
  | supplyMassCalculation
  | deriveUniqueMass
  | stateLimitLocalSetup
  | supplyLimitInterpretation
  | deriveMassLimit
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | priorNonrelativisticAssessment
  | relativisticEquationOfState
  | polytropicMass
  | maximumMassInterpretation
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | recalledNonrelativisticComparison
  | relativisticDegenerateEquationOfState
  | importedPolytropicRelationAndMassCalculation
  | modelScopedMaximumMassInterpretation
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. Chandrasekhar, The Maximum Mass of Ideal White Dwarfs, Astrophysical Journal 74 (1931) 81-82"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def eddingtonOriginal (page : Nat) (description : String) : SourceRef :=
  { work := "A. S. Eddington, The Internal Constitution of the Stars (1926), original edition"
    locator := "printed p. " ++ toString page ++ ": " ++ description
    relation := .reconstructedStep }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .priorSetup .priorNonrelativisticSetup .setupPremise
      [originalPaper 81
        "recall the cold nonrelativistic Fermi gas and polytropic-sphere model from the earlier density calculation"
        .normalizedStatement],
    paperClaim .priorCalculation .priorNonrelativisticCalculation .intermediate
      [originalPaper 81
        "state the previous density formula (1) and contrast it with Stoner's uniform-density treatment"
        .reconstructedStep],
    paperClaim .priorAssessment .priorNonrelativisticAssessment .evidence
      [originalPaper 81
        "report substantially better agreement than the unjustified uniform-density model"],

    paperClaim .equationOfStateSetup .relativisticEquationOfStateSetup
      .setupPremise
      [originalPaper 81
        "select the relativistically degenerate Fermi gas above 6 times 10^29 electrons per cubic centimetre"
        .normalizedStatement,
       originalPaper 82
        "reconstruct the positive electron and mass densities, positive molecular weight and hydrogen-atom mass, nonnegative ion/electron count ratio, and positive physical constants from the meanings of the quantities in equations (2)-(3)"
        .reconstructedStep],
    paperClaim .pressureCompositionCalculation
      .relativisticPressureAndCompositionCalculation .intermediate
      [originalPaper 81
        "supply equation (2), P = one eighth times (3/pi)^(1/3) times h c n^(4/3), and equation (3), n = rho/(mu H (1+f)), without reproducing their mathematical derivation"
        .reconstructedStep],
    paperClaim .pressureCompositionResult
      .relativisticPressureAndComposition .intermediate
      [originalPaper 81
        "retain equations (2) and (3) as pressure, electron-number-density, mass-density, and composition value relations",
       originalPaper 82
        "reconstruct strictly positive physical pressure and a strictly positive composition denominator from the source meanings of h, c, mu, H, and the nonnegative ion/electron ratio f"
        .reconstructedStep],
    paperClaim .equationOfStateReductionCalculation
      .relativisticEquationOfStateReductionCalculation .intermediate
      [originalPaper 82
        "insert mu = 2.5 while retaining the paper's usually-negligible f qualifier and reduce the pressure formula to equation (4); distinguish the retained-composition pressure from the reduced model with f dropped, and the derived model coefficient from the printed decimal report"
        .reconstructedStep],
    paperClaim .equationOfStateResult .relativisticEquationOfState
      .mainConclusion
      [originalPaper 82
        "obtain P = K rho^(4/3), K = 3.619 times 10^14, and gamma = 4/3",
       originalPaper 82
        "retain exact n = rho/(mu H (1+f)) separately from the qualitative usually-negligible-f approximation without replacing it by an exact f = 0 claim; equations (2)-(3) give P_retained=P_reduced/(1+f)^(4/3), so the two pressures cannot be exactly equal at positive f; no quantitative accuracy certificate for the printed K is supplied"
        .reconstructedStep],

    paperClaim .massLocalSetup .polytropicMassLocalSetup .setupPremise
      [originalPaper 82
        "supply the Newtonian polytropic-sphere framework and import Eddington's index-three mass relation"
        .normalizedStatement,
       eddingtonOriginal 81
        "supply the actual normalized Lane-Emden profile, central derivative, first zero, and n=3 differential equation; the mathematical existence and numerical integration remain external inputs"],
    paperClaim .massCalculation .polytropicMassCalculation .intermediate
      [originalPaper 82
        "supply gamma = 1 + 1/n, the EOS coefficient binding, positive central potential, actual surface-mass realization, and the numerical reports; do not supply uniqueness as an input"
        .reconstructedStep],
    paperClaim .massResult .uniquePolytropicMass .mainConclusion
      [originalPaper 82
        "retain the two equation (5) reports: 1.822 times 10^33 grams and nearly 0.91 solar masses",
       eddingtonOriginal 83
        "derive n=3, M'=-R'^2 u'(R'), (GM/M')^2=(4K)^3/(4 pi G), positive-root uniqueness, and independence of central potential while the radius varies; retain local enclosed-mass balance from the Lane-Emden equation",
       eddingtonOriginal 79
        "connect the actual rescaled potential to Newtonian M(r)=-r^2 phi'(r)/G and derive dM/dr=4 pi r^2 rho and dP/dr=-G M rho/r^2 on the positive interior",
       eddingtonOriginal 80
        "reconstruct rho=(phi/(4K))^3 and P=rho phi/4 from equations (55.41)-(55.42); the four-thirds EOS and hydrostatic pressure law do not by themselves supply Poisson's density equation"],

    paperClaim .limitLocalSetup .maximumMassInterpretationLocalSetup
      .setupPremise
      [originalPaper 82
        "retain that the mass was derived under ideal conditions of extreme degeneracy"
        .normalizedStatement],
    paperClaim .limitInterpretation .maximumMassInterpretation .intermediate
      [originalPaper 82
        "interpret the computed ideal-model mass as bounding every supported ideal white-dwarf equilibrium in the same extreme-degeneracy regime; retain its 1.822 times 10^33 gram report separately and compare with Stoner's 2.2 times 10^33 gram estimate"
        .normalizedStatement],
    paperClaim .limitResult .idealWhiteDwarfMassLimit .mainConclusion
      [originalPaper 82
        "retain the supported selected ideal mass and its universal computed-mass bound on every supported equilibrium, without identifying a printed decimal with the exact bound; call the agreement with Stoner surprising and retain the serious nonrelativistic discrepancy"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 81
        "recalled nonrelativistic polytropic comparison",
       originalPaper 82
        "relativistic equation of state, unique polytropic mass, and ideal-white-dwarf maximum-mass interpretation"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePriorSetup, premises := [], conclusion := .priorSetup,
      inference := .introduce, justification := .importedResult },
    { id := .supplyPriorCalculation, premises := [],
      conclusion := .priorCalculation, inference := .computation,
      justification := .importedResult },
    { id := .derivePriorAssessment,
      premises := [.priorSetup, .priorCalculation],
      conclusion := .priorAssessment, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateEquationOfStateSetup, premises := [],
      conclusion := .equationOfStateSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyPressureCompositionCalculation,
      premises := [],
      conclusion := .pressureCompositionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePressureComposition,
      premises := [.equationOfStateSetup, .pressureCompositionCalculation],
      conclusion := .pressureCompositionResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyEquationOfStateReductionCalculation,
      premises := [],
      conclusion := .equationOfStateReductionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveEquationOfState,
      premises := [.pressureCompositionResult,
        .equationOfStateReductionCalculation],
      conclusion := .equationOfStateResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateMassLocalSetup, premises := [],
      conclusion := .massLocalSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyMassCalculation,
      premises := [],
      conclusion := .massCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUniqueMass,
      premises := [.equationOfStateResult, .massLocalSetup,
        .massCalculation],
      conclusion := .massResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLimitLocalSetup, premises := [],
      conclusion := .limitLocalSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyLimitInterpretation,
      premises := [],
      conclusion := .limitInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveMassLimit,
      premises := [.massResult, .limitLocalSetup, .limitInterpretation],
      conclusion := .limitResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .combineCompleteResult,
      premises := [.priorAssessment, .equationOfStateResult, .massResult,
        .limitResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .statePriorSetup =>
      [originalPaper 81 "earlier nonrelativistic polytropic model"]
  | .supplyPriorCalculation =>
      [originalPaper 81 "recalled density formula (1)"]
  | .derivePriorAssessment =>
      [originalPaper 81 "comparison with Stoner's uniform-density model"]
  | .stateEquationOfStateSetup =>
      [originalPaper 81 "6 times 10^29 electron-density threshold and relativistic-degeneracy regime"]
  | .supplyPressureCompositionCalculation =>
      [originalPaper 81 "value-level pressure and composition formulas (2)-(3)"]
  | .derivePressureComposition =>
      [originalPaper 81 "pressure formula (2) and n = rho/(mu H (1+f)) relation (3)"]
  | .supplyEquationOfStateReductionCalculation =>
      [originalPaper 82 "mu = 2.5 insertion, usually-negligible f qualifier, and reduction to equation (4)"]
  | .deriveEquationOfState =>
      [originalPaper 82 "P = K rho^(4/3), K = 3.619 times 10^14, gamma = 4/3"]
  | .stateMassLocalSetup =>
      [originalPaper 82 "polytropic-sphere framework and Eddington relation"]
  | .supplyMassCalculation =>
      [originalPaper 82 "gamma = 1 + 1/n with n = 3 and application of the mass relation"]
  | .deriveUniqueMass =>
      [originalPaper 82 "equation (5), 1.822 times 10^33 grams and nearly 0.91 solar masses",
       eddingtonOriginal 83 "actual surface derivative and positive-root mass relation, with numerical reports kept distinct"]
  | .stateLimitLocalSetup =>
      [originalPaper 82 "ideal conditions of extreme degeneracy"]
  | .supplyLimitInterpretation =>
      [originalPaper 82 "attained model-scoped universal ideal-equilibrium mass bound and Stoner's 2.2 times 10^33 gram comparison"]
  | .deriveMassLimit =>
      [originalPaper 82 "supported selected limit, universal bound over ideal equilibria, and qualified comparison"]
  | .combineCompleteResult =>
      [originalPaper 82 "complete conclusion of the note"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Maximum mass of an ideal white dwarf (1931)"
    sources := [originalPaper 81 "complete original note, pp. 81-82"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def priorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .priorNonrelativisticAssessment,
    kind := .recalledNonrelativisticComparison,
    dependsOn := [],
    steps := [.statePriorSetup, .supplyPriorCalculation,
      .derivePriorAssessment],
    outputs := [.priorAssessment] }

def equationOfStateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativisticEquationOfState,
    kind := .relativisticDegenerateEquationOfState,
    dependsOn := [],
    steps := [.stateEquationOfStateSetup,
      .supplyPressureCompositionCalculation, .derivePressureComposition,
      .supplyEquationOfStateReductionCalculation, .deriveEquationOfState],
    outputs := [.equationOfStateResult] }

def massRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .polytropicMass,
    kind := .importedPolytropicRelationAndMassCalculation,
    dependsOn := [.relativisticEquationOfState],
    steps := [.stateMassLocalSetup, .supplyMassCalculation,
      .deriveUniqueMass],
    outputs := [.massResult] }

def limitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maximumMassInterpretation,
    kind := .modelScopedMaximumMassInterpretation,
    dependsOn := [.polytropicMass],
    steps := [.stateLimitLocalSetup, .supplyLimitInterpretation,
      .deriveMassLimit],
    outputs := [.limitResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment,
    kind := .scopedSynthesis,
    dependsOn := [.priorNonrelativisticAssessment,
      .relativisticEquationOfState, .polytropicMass,
      .maximumMassInterpretation],
    steps := [.combineCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [priorRoute, equationOfStateRoute, massRoute, limitRoute, completeRoute]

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
    priorRoute.dependsOn = [] ∧
      equationOfStateRoute.dependsOn = [] ∧
      massRoute.dependsOn = [.relativisticEquationOfState] ∧
      limitRoute.dependsOn = [.polytropicMass] ∧
      completeRoute.dependsOn =
        [.priorNonrelativisticAssessment, .relativisticEquationOfState,
          .polytropicMass, .maximumMassInterpretation] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .statePriorSetup = some ([], .priorSetup) ∧
      argument.stepRule? .stateEquationOfStateSetup =
        some ([], .equationOfStateSetup) ∧
      argument.stepRule? .stateMassLocalSetup =
        some ([], .massLocalSetup) ∧
      argument.stepRule? .stateLimitLocalSetup =
        some ([], .limitLocalSetup) := by
  decide

-- These implication-shaped paper contracts are applied by the result steps;
-- their declarations are not consequences of the antecedents they mention.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPriorCalculation =
        some ([], .priorCalculation) ∧
      argument.stepRule? .supplyPressureCompositionCalculation =
        some ([], .pressureCompositionCalculation) ∧
      argument.stepRule? .supplyEquationOfStateReductionCalculation =
        some ([], .equationOfStateReductionCalculation) ∧
      argument.stepRule? .supplyMassCalculation =
        some ([], .massCalculation) ∧
      argument.stepRule? .supplyLimitInterpretation =
        some ([], .limitInterpretation) := by
  decide

def equation_of_state_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .derivePressureComposition =
      some ([.equationOfStateSetup, .pressureCompositionCalculation],
        .pressureCompositionResult) ∧
    argument.stepRule? .deriveEquationOfState =
      some ([.pressureCompositionResult,
        .equationOfStateReductionCalculation], .equationOfStateResult)

def mass_and_limit_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveUniqueMass =
      some ([.equationOfStateResult, .massLocalSetup,
        .massCalculation], .massResult) ∧
    argument.stepRule? .deriveMassLimit =
      some ([.massResult, .limitLocalSetup, .limitInterpretation],
        .limitResult)

def complete_step_names_inherited_outputs : Prop :=
  argument.stepRule? .combineCompleteResult =
    some ([.priorAssessment, .equationOfStateResult, .massResult,
      .limitResult], .completeResult)

private theorem equation_of_state_steps_name_inherited_outputs_hold :
    equation_of_state_steps_name_inherited_outputs := by
  unfold equation_of_state_steps_name_inherited_outputs
  decide

private theorem mass_and_limit_steps_name_inherited_outputs_hold :
    mass_and_limit_steps_name_inherited_outputs := by
  unfold mass_and_limit_steps_name_inherited_outputs
  decide

private theorem complete_step_names_inherited_outputs_hold :
    complete_step_names_inherited_outputs := by
  unfold complete_step_names_inherited_outputs
  decide

theorem dependent_steps_name_inherited_outputs :
    equation_of_state_steps_name_inherited_outputs ∧
      mass_and_limit_steps_name_inherited_outputs ∧
        complete_step_names_inherited_outputs := by
  exact
    ⟨equation_of_state_steps_name_inherited_outputs_hold,
      mass_and_limit_steps_name_inherited_outputs_hold,
        complete_step_names_inherited_outputs_hold⟩

theorem
    equation_of_state_reduction_consumes_certified_pressure_and_composition_without_setup_wrapper :
    equationOfStateRoute.steps =
        [.stateEquationOfStateSetup,
          .supplyPressureCompositionCalculation,
          .derivePressureComposition,
          .supplyEquationOfStateReductionCalculation,
          .deriveEquationOfState] ∧
      argument.stepRule? .stateEquationOfStateSetup =
        some ([], .equationOfStateSetup) ∧
      argument.stepRule? .supplyPressureCompositionCalculation =
        some ([], .pressureCompositionCalculation) ∧
      argument.stepRule? .derivePressureComposition =
        some ([.equationOfStateSetup, .pressureCompositionCalculation],
          .pressureCompositionResult) ∧
      argument.stepRule? .supplyEquationOfStateReductionCalculation =
        some ([], .equationOfStateReductionCalculation) ∧
      argument.stepRule? .deriveEquationOfState =
        some ([.pressureCompositionResult,
          .equationOfStateReductionCalculation], .equationOfStateResult) := by
  decide

theorem mass_and_limit_routes_consume_predecessors_without_setup_wrappers :
    massRoute.steps =
        [.stateMassLocalSetup, .supplyMassCalculation,
          .deriveUniqueMass] ∧
      limitRoute.steps =
        [.stateLimitLocalSetup, .supplyLimitInterpretation,
          .deriveMassLimit] ∧
      argument.stepRule? .stateMassLocalSetup =
        some ([], .massLocalSetup) ∧
      argument.stepRule? .supplyMassCalculation =
        some ([], .massCalculation) ∧
      argument.stepRule? .deriveUniqueMass =
        some ([.equationOfStateResult, .massLocalSetup,
          .massCalculation], .massResult) ∧
      argument.stepRule? .stateLimitLocalSetup =
        some ([], .limitLocalSetup) ∧
      argument.stepRule? .supplyLimitInterpretation =
        some ([], .limitInterpretation) ∧
      argument.stepRule? .deriveMassLimit =
        some ([.massResult, .limitLocalSetup, .limitInterpretation],
          .limitResult) := by
  decide

def mass_and_limit_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .massResult .deriveEquationOfState ∧
    argument.ClaimReliesOnStep
      .limitResult .deriveUniqueMass ∧
    argument.ClaimReliesOnStep
      .limitResult .deriveEquationOfState

def complete_route_consumes_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .completeResult .derivePriorAssessment ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveEquationOfState ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveUniqueMass ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveMassLimit

private theorem mass_and_limit_routes_consume_certified_outputs_hold :
    mass_and_limit_routes_consume_certified_outputs := by
  unfold mass_and_limit_routes_consume_certified_outputs
  decide

private theorem complete_route_consumes_certified_outputs_hold :
    complete_route_consumes_certified_outputs := by
  unfold complete_route_consumes_certified_outputs
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    mass_and_limit_routes_consume_certified_outputs ∧
      complete_route_consumes_certified_outputs := by
  exact
    ⟨mass_and_limit_routes_consume_certified_outputs_hold,
      complete_route_consumes_certified_outputs_hold⟩

theorem equation_of_state_retains_approximation_and_deferred_calculation :
    argument.ClaimReliesOnJustification
        .equationOfStateResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .equationOfStateResult .deferredCalculation := by
  decide

theorem unique_mass_retains_imported_relation_and_paper_calculation :
    argument.ClaimReliesOnJustification .massResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .massResult .paperDerivation := by
  decide

theorem ideal_mass_limit_retains_controlled_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .limitResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .limitResult .interpretiveInference := by
  decide

theorem complete_result_retains_imported_deferred_and_interpretive_inputs :
    argument.ClaimReliesOnJustification .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .deferredCalculation ∧
        argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Chandrasekhar1931
