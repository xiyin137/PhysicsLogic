import PhysicsLogic.Logic.Route

/-!
# Hannay 1985 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status for Hannay's angle-holonomy argument. Physical semantics live
in `PhysicsLogic.Papers.Hannay1985`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hannay1985

open PhysicsLogic.Logic

inductive Atom where
  | actionSetup
  | actionPrinciples
  | actionCalculation
  | actionResult
  | holonomySetup
  | angleEvolutionCalculation
  | conventionCurvatureCalculation
  | holonomyResult
  | oscillatorSetup
  | oscillatorCalculation
  | oscillatorResult
  | hoopSetup
  | hoopCalculation
  | hoopResult
  | topSetup
  | topCalculation
  | topResult
  | manyFreedomSetup
  | manyFreedomCalculation
  | manyFreedomResult
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | actionSetup
  | actionPrinciples
  | actionCalculation
  | actionResult
  | holonomySetup
  | angleEvolutionCalculation
  | conventionCurvatureCalculation
  | holonomyResult
  | oscillatorSetup
  | oscillatorCalculation
  | oscillatorResult
  | hoopSetup
  | hoopCalculation
  | hoopResult
  | topSetup
  | topCalculation
  | topResult
  | manyFreedomSetup
  | manyFreedomCalculation
  | manyFreedomResult
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateActionSetup
  | stateActionPrinciples
  | supplyActionCalculation
  | deriveActionResult
  | stateHolonomySetup
  | supplyAngleEvolutionCalculation
  | supplyConventionCurvatureCalculation
  | deriveHolonomyResult
  | stateOscillatorSetup
  | supplyOscillatorCalculation
  | deriveOscillatorResult
  | stateHoopSetup
  | supplyHoopCalculation
  | deriveHoopResult
  | stateTopSetup
  | supplyTopCalculation
  | deriveTopResult
  | stateManyFreedomSetup
  | supplyManyFreedomCalculation
  | deriveManyFreedomResult
  | stateScopeAssessment
  | deriveScopedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | actionInvariance
  | angleHolonomy
  | quadraticOscillator
  | rotatingHoop
  | drivenTop
  | integrableGeneralization
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | qualifiedAdiabaticInvariant
  | connectionAndCurvature
  | phaseSpaceIllustration
  | realSpaceIllustration
  | parallelTransportIllustration
  | integrableManyFreedomExtension
  | qualificationAndExternalConnections
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. H. Hannay, Angle variable holonomy in adiabatic excursion of an integrable Hamiltonian, Journal of Physics A 18, 221-230 (1985)"
    locator := locator
    relation := relation }

def journalPage
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal " ++ pages ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .actionSetup .actionSetup .setupPremise
      [journalPage "pp. 222-223"
        "restrict to bound one-freedom motion, define I = phase-plane-area/(2 pi), require slow change, and exclude contour-topology change through a saddle"],
    paperClaim .actionPrinciples .actionPrinciples .intermediate
      [journalPage "p. 223"
        "state angle averaging as a physical adiabatic principle and distinguish it from exact Liouville area conservation"],
    paperClaim .actionCalculation .actionCalculation .intermediate
      [journalPage "pp. 222-224, eqs. (2), (4), and (6)"
        "combine contour averaging with Liouville conservation to make the averaged action-coordinate rate vanish"
        .reconstructedStep],
    paperClaim .actionResult .actionResult .mainConclusion
      [journalPage "pp. 222-224"
        "the action is adiabatically conserved, subject to the explicitly assumed physical adiabatic principle and fixed contour topology"],

    paperClaim .holonomySetup .holonomySetup .setupPremise
      [journalPage "pp. 223-225"
        "take a closed slow parameter excursion returning the Hamiltonian, distinguish it from a retraced one-parameter reversal, and permit invariant comparison of initial and final angle coordinates"],
    paperClaim .angleEvolutionCalculation
      .angleEvolutionCalculation .intermediate
      [journalPage "pp. 223-224, eqs. (1)-(7)"
        "retain value-level trajectories, derivatives, contour integrals, and exact and averaged rate equations, then split the total angle into dynamical and circuit-dependent parts; an inhabited witness has dynamical angle 1, geometric angle 1, and total angle 2"
        .reconstructedStep],
    paperClaim .conventionCurvatureCalculation
      .conventionCurvatureCalculation .intermediate
      [journalPage "pp. 224-225, eqs. (7)-(9), and appendix"
        "retain selected local two-plane readings of the curl and double-angle curvature formulas, separate angle-origin-dependent connection data from the curvature two-form, relate admissible angle origins by convention shifts, and calculate curvature 4 pi^2 from the actual double-angle integral"
        .reconstructedStep],
    paperClaim .holonomyResult .holonomyResult .mainConclusion
      [journalPage "pp. 224-225"
        "a closed adiabatic excursion generally gives an extra angle depending on action and circuit, not initial angle or duration, governed by curvature whose value is independent of the angle-origin representative, while retaining selected equations (1)-(9)"],

    paperClaim .oscillatorSetup .oscillatorSetup .setupPremise
      [journalPage "pp. 225-226, eq. (10)"
        "select H = (X q^2 + 2 Y q p + Z p^2)/2 in the elliptic regime X Z > Y^2 and vary its coefficients around a slow closed circuit"],
    paperClaim .oscillatorCalculation .oscillatorCalculation .intermediate
      [journalPage "p. 226, eqs. (11)-(17)"
        "calculate the axis-ratio connection -(alpha + alpha^-1)/2 and radial curvature -1/[4 (X Z - Y^2)^(3/2)]"
        .reconstructedStep],
    paperClaim .oscillatorResult .oscillatorResult .mainConclusion
      [journalPage "p. 226"
        "the holonomy depends only on the directional circuit, with signed full-rotation value -pi (alpha + alpha^-1)"],

    paperClaim .hoopSetup .hoopSetup .setupPremise
      [journalPage "pp. 226-227"
        "place a frictionless bead on a planar hoop and rotate the hoop slowly through one revolution"],
    paperClaim .hoopCalculation .hoopCalculation .intermediate
      [journalPage "p. 227, eqs. (18)-(21)"
        "calculate p = qdot + Omega cross q, I = (L v + 2 Omega A)/(2 pi), and Delta distance = -4 pi A/L, then use the slow-rotation average-speed approximation"
        .reconstructedStep],
    paperClaim .hoopResult .hoopResult .mainConclusion
      [journalPage "p. 227"
        "obtain Delta theta = -8 pi^2 A/L^2 in equation (21), with a genuinely noncircular A = 1, L = 4 witness giving Delta theta = -pi^2/2; separately obtain Delta theta = -2 pi for a distinct circular hoop with A = pi and L = 2 pi"],

    paperClaim .topSetup .topSetup .setupPremise
      [journalPage "p. 227"
        "drive a fixed-base symmetric top axis around a closed solid-angle circuit"],
    paperClaim .topCalculation .topCalculation .intermediate
      [journalPage "p. 227"
        "combine exact axial-spin conservation with parallel-transport holonomy on the unit sphere, whose Gaussian curvature is 1 and whose transport is independent of gravity"
        .reconstructedStep],
    paperClaim .topResult .topResult .mainConclusion
      [journalPage "p. 227"
        "the dynamical rotation is omega times duration while the extra angle equals the enclosed solid angle and remains nonzero when omega = 0"],

    paperClaim .manyFreedomSetup .manyFreedomSetup .setupPremise
      [journalPage "pp. 227-228"
        "select an integrable finite-many-freedom system admitting action-angle variables and a closed slow excursion"],
    paperClaim .manyFreedomCalculation .manyFreedomCalculation .intermediate
      [journalPage "p. 228, eq. (22), and appendix eqs. (A14)-(A15)"
        "add action-angle indices and derive the many-freedom curvature formula"
        .reconstructedStep],
    paperClaim .manyFreedomResult .manyFreedomResult .mainConclusion
      [journalPage "pp. 227-228"
        "all actions remain adiabatic invariants and every angle receives an extra closed-cycle change in the integrable case"],

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [journalPage "p. 228, eqs. (23)-(24)"
        "deny a generic mixed-system extension, leave the semiclassical question unanswered here, report a suggested externally confirmed relation, and record the WKB connection"],
    paperClaim .scopedConclusion .scopedConclusion .mainConclusion
      [journalPage "pp. 221-230"
        "collect the qualified action-invariance, angle-holonomy, illustrations, integrable extension, and scope conclusions"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateActionSetup, premises := [],
      conclusion := .actionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateActionPrinciples, premises := [],
      conclusion := .actionPrinciples, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyActionCalculation, premises := [],
      conclusion := .actionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveActionResult,
      premises := [.actionSetup, .actionPrinciples, .actionCalculation],
      conclusion := .actionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHolonomySetup, premises := [],
      conclusion := .holonomySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAngleEvolutionCalculation, premises := [],
      conclusion := .angleEvolutionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyConventionCurvatureCalculation, premises := [],
      conclusion := .conventionCurvatureCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveHolonomyResult,
      premises :=
        [.actionResult, .holonomySetup, .angleEvolutionCalculation,
          .conventionCurvatureCalculation],
      conclusion := .holonomyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOscillatorSetup, premises := [],
      conclusion := .oscillatorSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyOscillatorCalculation, premises := [],
      conclusion := .oscillatorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOscillatorResult,
      premises := [.holonomyResult, .oscillatorSetup,
        .oscillatorCalculation],
      conclusion := .oscillatorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHoopSetup, premises := [],
      conclusion := .hoopSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHoopCalculation, premises := [],
      conclusion := .hoopCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveHoopResult,
      premises := [.holonomyResult, .hoopSetup, .hoopCalculation],
      conclusion := .hoopResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTopSetup, premises := [],
      conclusion := .topSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTopCalculation, premises := [],
      conclusion := .topCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTopResult,
      premises := [.holonomyResult, .topSetup, .topCalculation],
      conclusion := .topResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateManyFreedomSetup, premises := [],
      conclusion := .manyFreedomSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyManyFreedomCalculation, premises := [],
      conclusion := .manyFreedomCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveManyFreedomResult,
      premises := [.holonomyResult, .manyFreedomSetup,
        .manyFreedomCalculation],
      conclusion := .manyFreedomResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveScopedConclusion,
      premises :=
        [.actionResult, .holonomyResult, .oscillatorResult, .hoopResult,
          .topResult, .manyFreedomResult, .scopeAssessment],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateActionSetup =>
      [journalPage "pp. 222-223" "state the one-freedom adiabatic setup"]
  | .stateActionPrinciples =>
      [journalPage "p. 223"
        "state the qualified adiabatic principle and exact Liouville theorem"]
  | .supplyActionCalculation =>
      [journalPage "pp. 223-224"
        "derive vanishing averaged action rate and action invariance"
        .reconstructedStep]
  | .deriveActionResult =>
      [journalPage "pp. 222-224" "obtain qualified adiabatic action invariance"]
  | .stateHolonomySetup =>
      [journalPage "pp. 223-225" "require a closed slow parameter excursion"]
  | .supplyAngleEvolutionCalculation =>
      [journalPage "pp. 223-224"
        "retain value-level equations (1)-(7) and derive angle evolution"
        .reconstructedStep]
  | .supplyConventionCurvatureCalculation =>
      [journalPage "p. 225 and appendix"
        "retain value-level equations (8)-(9) and derive the convention-independent angle two-form"
        .reconstructedStep]
  | .deriveHolonomyResult =>
      [journalPage "pp. 224-225"
        "obtain the central angle-holonomy result carrying equations (1)-(9)"]
  | .stateOscillatorSetup =>
      [journalPage "pp. 225-226" "state the elliptic quadratic-oscillator setup"]
  | .supplyOscillatorCalculation =>
      [journalPage "p. 226" "derive equations (11)-(17)"
        .reconstructedStep]
  | .deriveOscillatorResult =>
      [journalPage "p. 226" "obtain directional oscillator holonomy"]
  | .stateHoopSetup =>
      [journalPage "pp. 226-227" "state the rotating-hoop setup"]
  | .supplyHoopCalculation =>
      [journalPage "p. 227" "derive equations (18)-(21)"
        .reconstructedStep]
  | .deriveHoopResult =>
      [journalPage "p. 227" "obtain shape and circular-hoop conclusions"]
  | .stateTopSetup =>
      [journalPage "p. 227" "state the driven symmetric-top setup"]
  | .supplyTopCalculation =>
      [journalPage "p. 227"
        "apply exact axial invariance and parallel transport"
        .reconstructedStep]
  | .deriveTopResult =>
      [journalPage "p. 227" "obtain solid-angle top holonomy"]
  | .stateManyFreedomSetup =>
      [journalPage "pp. 227-228" "state the integrable many-freedom setup"]
  | .supplyManyFreedomCalculation =>
      [journalPage "p. 228 and appendix"
        "derive equation (22) and its indexed appendix forms"
        .reconstructedStep]
  | .deriveManyFreedomResult =>
      [journalPage "pp. 227-228" "obtain the integrable-system extension"]
  | .stateScopeAssessment =>
      [journalPage "p. 228"
        "retain mixed-system, semiclassical, and WKB qualifications"]
  | .deriveScopedConclusion =>
      [journalPage "pp. 221-230" "collect the scoped paper conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def actionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .actionInvariance, kind := .qualifiedAdiabaticInvariant,
    dependsOn := [],
    steps :=
      [.stateActionSetup, .stateActionPrinciples,
        .supplyActionCalculation, .deriveActionResult],
    outputs :=
      [.actionSetup, .actionPrinciples, .actionCalculation, .actionResult] }

def holonomyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angleHolonomy, kind := .connectionAndCurvature,
    dependsOn := [.actionInvariance],
    steps :=
      [.stateHolonomySetup, .supplyAngleEvolutionCalculation,
        .supplyConventionCurvatureCalculation, .deriveHolonomyResult],
    outputs :=
      [.holonomySetup, .angleEvolutionCalculation,
        .conventionCurvatureCalculation, .holonomyResult] }

def oscillatorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quadraticOscillator, kind := .phaseSpaceIllustration,
    dependsOn := [.angleHolonomy],
    steps :=
      [.stateOscillatorSetup, .supplyOscillatorCalculation,
        .deriveOscillatorResult],
    outputs :=
      [.oscillatorSetup, .oscillatorCalculation, .oscillatorResult] }

def hoopRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rotatingHoop, kind := .realSpaceIllustration,
    dependsOn := [.angleHolonomy],
    steps := [.stateHoopSetup, .supplyHoopCalculation, .deriveHoopResult],
    outputs := [.hoopSetup, .hoopCalculation, .hoopResult] }

def topRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .drivenTop, kind := .parallelTransportIllustration,
    dependsOn := [.angleHolonomy],
    steps := [.stateTopSetup, .supplyTopCalculation, .deriveTopResult],
    outputs := [.topSetup, .topCalculation, .topResult] }

def manyFreedomRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .integrableGeneralization, kind := .integrableManyFreedomExtension,
    dependsOn := [.angleHolonomy],
    steps :=
      [.stateManyFreedomSetup, .supplyManyFreedomCalculation,
        .deriveManyFreedomResult],
    outputs :=
      [.manyFreedomSetup, .manyFreedomCalculation, .manyFreedomResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .qualificationAndExternalConnections,
    dependsOn :=
      [.quadraticOscillator, .rotatingHoop, .drivenTop,
        .integrableGeneralization],
    steps := [.stateScopeAssessment, .deriveScopedConclusion],
    outputs := [.scopeAssessment, .scopedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [actionRoute, holonomyRoute, oscillatorRoute, hoopRoute, topRoute,
    manyFreedomRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hannay angle-variable-holonomy argument (1985)"
    sources :=
      [originalPaper "complete original article, journal pp. 221-230"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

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
    actionRoute.dependsOn = [] ∧
      holonomyRoute.dependsOn = [.actionInvariance] ∧
      oscillatorRoute.dependsOn = [.angleHolonomy] ∧
      hoopRoute.dependsOn = [.angleHolonomy] ∧
      topRoute.dependsOn = [.angleHolonomy] ∧
      manyFreedomRoute.dependsOn = [.angleHolonomy] ∧
      scopeRoute.dependsOn =
        [.quadraticOscillator, .rotatingHoop, .drivenTop,
          .integrableGeneralization] := by
  decide

theorem local_setups_and_scope_are_independent_hypotheses :
    argument.stepRule? .stateActionSetup =
        some ([], .actionSetup) ∧
      argument.stepRule? .stateHolonomySetup =
        some ([], .holonomySetup) ∧
      argument.stepRule? .stateOscillatorSetup =
        some ([], .oscillatorSetup) ∧
      argument.stepRule? .stateHoopSetup =
        some ([], .hoopSetup) ∧
      argument.stepRule? .stateTopSetup =
        some ([], .topSetup) ∧
      argument.stepRule? .stateManyFreedomSetup =
        some ([], .manyFreedomSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem principle_and_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .stateActionPrinciples =
        some ([], .actionPrinciples) ∧
      argument.stepRule? .supplyActionCalculation =
        some ([], .actionCalculation) ∧
      argument.stepRule? .supplyAngleEvolutionCalculation =
        some ([], .angleEvolutionCalculation) ∧
      argument.stepRule? .supplyConventionCurvatureCalculation =
        some ([], .conventionCurvatureCalculation) ∧
      argument.stepRule? .supplyOscillatorCalculation =
        some ([], .oscillatorCalculation) ∧
      argument.stepRule? .supplyHoopCalculation =
        some ([], .hoopCalculation) ∧
      argument.stepRule? .supplyTopCalculation =
        some ([], .topCalculation) ∧
      argument.stepRule? .supplyManyFreedomCalculation =
        some ([], .manyFreedomCalculation) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveActionResult =
        some ([.actionSetup, .actionPrinciples, .actionCalculation],
          .actionResult) ∧
      argument.stepRule? .deriveHolonomyResult =
        some ([.actionResult, .holonomySetup,
          .angleEvolutionCalculation, .conventionCurvatureCalculation],
          .holonomyResult) ∧
      argument.stepRule? .deriveOscillatorResult =
        some ([.holonomyResult, .oscillatorSetup,
          .oscillatorCalculation], .oscillatorResult) ∧
      argument.stepRule? .deriveHoopResult =
        some ([.holonomyResult, .hoopSetup, .hoopCalculation],
          .hoopResult) ∧
      argument.stepRule? .deriveTopResult =
        some ([.holonomyResult, .topSetup, .topCalculation],
          .topResult) ∧
      argument.stepRule? .deriveManyFreedomResult =
        some ([.holonomyResult, .manyFreedomSetup,
          .manyFreedomCalculation], .manyFreedomResult) ∧
      argument.stepRule? .deriveScopedConclusion =
        some ([.actionResult, .holonomyResult, .oscillatorResult,
          .hoopResult, .topResult, .manyFreedomResult,
          .scopeAssessment], .scopedConclusion) := by
  decide

theorem action_result_retains_controlled_adiabatic_principle :
    argument.ClaimReliesOnJustification
      .actionResult .controlledApproximation := by
  decide

theorem holonomy_result_retains_controlled_adiabatic_evolution :
    argument.ClaimReliesOnJustification
      .holonomyResult .controlledApproximation := by
  decide

theorem hoop_result_retains_slow_rotation_approximation :
    argument.ClaimReliesOnJustification
      .hoopResult .controlledApproximation := by
  decide

theorem holonomy_and_examples_depend_on_certified_predecessors :
    argument.ClaimReliesOnStep
        .holonomyResult .deriveActionResult /\
      argument.ClaimReliesOnStep
        .oscillatorResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .hoopResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .topResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .manyFreedomResult .deriveHolonomyResult := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .holonomyResult .deriveActionResult /\
      argument.ClaimReliesOnStep
        .oscillatorResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .hoopResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .topResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .manyFreedomResult .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveActionResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveOscillatorResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveHoopResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveTopResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveManyFreedomResult := by
  decide

theorem scope_assessment_is_local_to_the_qualification_stage :
    argument.stepRule? .stateScopeAssessment =
      some ([], .scopeAssessment) := by
  decide

theorem scoped_conclusion_depends_on_every_route_output :
    argument.ClaimReliesOnStep
        .scopedConclusion .deriveActionResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveHolonomyResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveOscillatorResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveHoopResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveTopResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveManyFreedomResult := by
  decide

theorem scoped_conclusion_retains_interpretive_external_connections :
    argument.ClaimReliesOnJustification
      .scopedConclusion .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Hannay1985
