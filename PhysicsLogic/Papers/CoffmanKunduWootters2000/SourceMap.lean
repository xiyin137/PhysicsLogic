import PhysicsLogic.Logic.Route

/-!
# Coffman-Kundu-Wootters 2000 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status.  Physical semantics are in
`PhysicsLogic.Papers.CoffmanKunduWootters2000`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CoffmanKunduWootters2000

open PhysicsLogic.Logic

inductive Atom where
  | openingScope
  | tangleDefinitionCalculation
  | spinFlipTraceFormula
  | pureStateSelection
  | pureThreeQubitSetup
  | pairTraceBoundCalculation
  | traceDeterminantIdentity
  | compositeTangleIdentification
  | pureMonogamyBound
  | sharedTripartiteConstraint
  | mixedStateAveragingCalculation
  | mixedMonogamyBound
  | saturatingFamilyCalculation
  | pureBoundSharp
  | alternativeMeasureAssessment
  | alternativeMeasureResult
  | entanglementOfFormationCounterexample
  | residualTangleDefinition
  | residualPolynomialCalculation
  | threeWayTangleInterpretationContract
  | threeWayTangleInterpretation
  | threeWayTangleDecomposition
  | ghzExample
  | wFamilyExample
  | arbitraryNQubitConjecture
deriving DecidableEq, Repr

inductive ClaimId where
  | scope
  | tangleDefinition
  | spinFlipFormula
  | pureState
  | pureSetup
  | pairTraceBounds
  | traceIdentity
  | compositeIdentification
  | pureMonogamy
  | sharedConstraint
  | mixedCalculation
  | mixedMonogamy
  | saturatingCalculation
  | sharpness
  | alternativeMeasureAssessment
  | alternativeMeasure
  | formationCounterexample
  | residualDefinition
  | residualCalculation
  | threeWayInterpretationContract
  | threeWayInterpretation
  | threeWayDecomposition
  | ghz
  | wFamily
  | nQubitConjecture
deriving DecidableEq, Repr

inductive StepId where
  | stateScope
  | defineTangle
  | stateSpinFlipTraceFormula
  | statePureState
  | establishPureSetup
  | calculatePairTraceBounds
  | calculateTraceIdentity
  | identifyCompositeTangle
  | derivePureMonogamy
  | establishSharedConstraint
  | calculateMixedAverage
  | deriveMixedMonogamy
  | calculateSaturatingFamily
  | establishSharpness
  | stateAlternativeMeasureAssessment
  | assessAlternativeMeasures
  | calculateFormationCounterexample
  | defineResidualTangle
  | calculateResidualPolynomial
  | stateThreeWayInterpretation
  | interpretThreeWayTangle
  | deriveThreeWayDecomposition
  | calculateGHZExample
  | calculateWFamilyExample
  | stateNQubitConjecture
deriving DecidableEq, Repr

inductive RouteId where
  | pureMonogamy
  | mixedExtension
  | sharpnessAndMeasures
  | residualThreeWayTangle
  | examplesAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | pureThreeQubitTangleInequality
  | convexRoofMixedStateExtension
  | saturatingFamilyAndMeasureAssessment
  | permutationInvariantResidualTangle
  | examplesAndQualifiedGeneralization
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "V. Coffman, J. Kundu, and W. K. Wootters, Distributed Entanglement, Physical Review A 61, 052306 (2000), arXiv:quant-ph/9907047v2"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("arXiv v2 PDF p. " ++ toString number ++ ": " ++ description)
      relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .scope .openingScope .setupPremise
      [page 2
        "three distinct qubits A, B, and C and the trade-off between A-B and A-C entanglement sharing"],
    paperClaim .tangleDefinition .tangleDefinitionCalculation .intermediate
      [page 3
        "equations (1)-(2), positive unit-trace density matrix, actual spin-flip-product spectrum, ordered four-root tangle formula, and interpretation"],
    paperClaim .spinFlipFormula .spinFlipTraceFormula .intermediate
      [page 4
        "equations (3)-(6), two-eigenvalue trace bounds and coefficient contraction",
       page 5
        "equations (7)-(10), determinant reductions and summed trace identity"],
    paperClaim .pureState .pureStateSelection .setupPremise
      [page 4 "select the pure state of the three-qubit system"],
    paperClaim .pureSetup .pureThreeQubitSetup .setupPremise
      [page 4 "join the three-qubit scope, selected pure state, and reduced pair data"
        .reconstructedStep],
    paperClaim .pairTraceBounds .pairTraceBoundCalculation .intermediate
      [page 4 "equations (3)-(4), pairwise tangles bounded by spin-flip traces"
        .reconstructedStep],
    paperClaim .traceIdentity .traceDeterminantIdentity .intermediate
      [page 5 "equations (7)-(10), summed trace identity"
        .reconstructedStep],
    paperClaim .compositeIdentification .compositeTangleIdentification
      .intermediate
      [page 5 "identify 4 det rho_A with the tangle between A and BC"],
    paperClaim .pureMonogamy .pureMonogamyBound .mainConclusion
      [page 5 "equation (12), tau_AB + tau_AC <= tau_A(BC)"],
    paperClaim .sharedConstraint .sharedTripartiteConstraint .mainConclusion
      [page 5 "the first pair's tangle is unavailable to the competing pair"
        .reconstructedStep],

    paperClaim .mixedCalculation .mixedStateAveragingCalculation .intermediate
      [page 6 "optimal pure-state decomposition and convexity argument"
        .reconstructedStep],
    paperClaim .mixedMonogamy .mixedMonogamyBound .mainConclusion
      [page 6 "equation (14), mixed-state convex-roof extension"],

    paperClaim .saturatingCalculation .saturatingFamilyCalculation .intermediate
      [page 6 "equation (15) family saturates the tangle inequality"],
    paperClaim .sharpness .pureBoundSharp .mainConclusion
      [page 6 "the inequality is as strong as possible"],
    paperClaim .alternativeMeasureAssessment .alternativeMeasureAssessment
      .setupPremise
      [page 7 "assess sharpness against monotone functions of tangle"],
    paperClaim .alternativeMeasure .alternativeMeasureResult
      .interpretation
      [page 7 "apply sharpness to conclude that no monotone tangle function supplies a stronger bound"
        .reconstructedStep],
    paperClaim .formationCounterexample .entanglementOfFormationCounterexample
      .intermediate
      [page 7 "explicit state with E_AB = E_AC = 0.601 and E_A(BC) = 1"],

    paperClaim .residualDefinition .residualTangleDefinition .intermediate
      [page 8 "define residual tangle as the unaccounted part of tau_A(BC)"],
    paperClaim .residualCalculation .residualPolynomialCalculation
      .intermediate
      [page 9 "printed four-term d1, six-term d2, and two-term d3 coefficient polynomials",
       page 9 "restricted two-eigenvalue product equals abs(d1 - 2*d2 + 4*d3)",
       page 9 "tau_ABC = 4*abs(d1 - 2*d2 + 4*d3) and qubit-permutation invariance"],
    paperClaim .threeWayInterpretationContract
      .threeWayTangleInterpretationContract .setupPremise
      [page 10 "supply the interpretation from invariant residual to three-way entanglement"],
    paperClaim .threeWayDecomposition .threeWayTangleDecomposition
      .intermediate
      [page 10 "equation (24), pairwise plus three-way decomposition"],
    paperClaim .threeWayInterpretation .threeWayTangleInterpretation
      .interpretation
      [page 10 "interpret the invariant residual as three-way tangle"],

    paperClaim .ghz .ghzExample .intermediate
      [page 10 "GHZ state has unit residual tangle and zero pairwise tangles"],
    paperClaim .wFamily .wFamilyExample .intermediate
      [page 6 "single-excitation family saturates the pairwise bound"],
    paperClaim .nQubitConjecture .arbitraryNQubitConjecture .setupPremise
      [page 10 "equation (27) example and explicitly conjectured n-qubit inequality"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateScope, premises := [], conclusion := .scope,
      inference := .introduce, justification := .paperDerivation },
    { id := .defineTangle, premises := [], conclusion := .tangleDefinition,
      inference := .computation, justification := .paperDerivation },
    { id := .stateSpinFlipTraceFormula, premises := [],
      conclusion := .spinFlipFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .statePureState, premises := [], conclusion := .pureState,
      inference := .introduce, justification := .paperDerivation },
    { id := .establishPureSetup,
      premises := [.scope, .pureState, .tangleDefinition],
      conclusion := .pureSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .calculatePairTraceBounds, premises := [.spinFlipFormula],
      conclusion := .pairTraceBounds, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateTraceIdentity, premises := [.spinFlipFormula],
      conclusion := .traceIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .identifyCompositeTangle, premises := [],
      conclusion := .compositeIdentification, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePureMonogamy,
      premises := [.pairTraceBounds, .traceIdentity, .compositeIdentification],
      conclusion := .pureMonogamy, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .establishSharedConstraint,
      premises := [.pureSetup, .pureMonogamy],
      conclusion := .sharedConstraint, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateMixedAverage, premises := [], conclusion := .mixedCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveMixedMonogamy, premises := [.mixedCalculation],
      conclusion := .mixedMonogamy, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateSaturatingFamily, premises := [],
      conclusion := .saturatingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishSharpness, premises := [.saturatingCalculation],
      conclusion := .sharpness, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAlternativeMeasureAssessment, premises := [],
      conclusion := .alternativeMeasureAssessment,
      inference := .introduce, justification := .interpretiveInference },
    { id := .assessAlternativeMeasures,
      premises := [.sharpness, .alternativeMeasureAssessment],
      conclusion := .alternativeMeasure, inference := .interpretation,
      justification := .interpretiveInference },
    { id := .calculateFormationCounterexample, premises := [],
      conclusion := .formationCounterexample, inference := .computation,
      justification := .paperDerivation },

    { id := .defineResidualTangle, premises := [],
      conclusion := .residualDefinition, inference := .introduce,
      justification := .paperDerivation },
    { id := .calculateResidualPolynomial, premises := [],
      conclusion := .residualCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveThreeWayDecomposition,
      premises := [.residualDefinition, .residualCalculation],
      conclusion := .threeWayDecomposition, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateThreeWayInterpretation, premises := [],
      conclusion := .threeWayInterpretationContract,
      inference := .introduce, justification := .interpretiveInference },
    { id := .interpretThreeWayTangle,
      premises := [.threeWayDecomposition, .threeWayInterpretationContract],
      conclusion := .threeWayInterpretation, inference := .interpretation,
      justification := .interpretiveInference },

    { id := .calculateGHZExample, premises := [], conclusion := .ghz,
      inference := .computation, justification := .paperDerivation },
    { id := .calculateWFamilyExample, premises := [], conclusion := .wFamily,
      inference := .computation, justification := .paperDerivation },
    { id := .stateNQubitConjecture, premises := [], conclusion := .nQubitConjecture,
      inference := .introduce, justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .stateScope => [page 2 "state the three-qubit scope"]
  | .defineTangle =>
      [page 3 "retain equations (1)-(2) and define tangle through the spin flip"]
  | .stateSpinFlipTraceFormula =>
      [page 4 "retain equations (3)-(6) as typed source formulas",
       page 5 "retain equations (7)-(10) as typed source formulas"]
  | .statePureState => [page 4 "select the pure three-qubit state"]
  | .establishPureSetup =>
      [page 4 "join scope, pure-state selection, and tangle data"
        .reconstructedStep]
  | .calculatePairTraceBounds => [page 4 "derive equations (3)-(4)" .reconstructedStep]
  | .calculateTraceIdentity => [page 5 "derive equations (7)-(10)" .reconstructedStep]
  | .identifyCompositeTangle => [page 5 "identify the composite tangle"]
  | .derivePureMonogamy => [page 5 "combine the trace bounds and identity" .reconstructedStep]
  | .establishSharedConstraint => [page 5 "interpret the unavailable competing share" .reconstructedStep]
  | .calculateMixedAverage => [page 6 "average the pure inequality over an optimal decomposition" .reconstructedStep]
  | .deriveMixedMonogamy => [page 6 "use convexity to obtain equation (14)" .reconstructedStep]
  | .calculateSaturatingFamily => [page 6 "calculate the single-excitation family"]
  | .establishSharpness => [page 6 "infer sharpness from saturation"]
  | .stateAlternativeMeasureAssessment =>
      [page 7 "state the monotone-measure assessment bridge"]
  | .assessAlternativeMeasures =>
      [page 7 "apply sharpness to the monotone-measure assessment"
        .reconstructedStep]
  | .calculateFormationCounterexample => [page 7 "calculate the entanglement-of-formation values"]
  | .defineResidualTangle => [page 8 "define the residual difference"]
  | .calculateResidualPolynomial =>
      [page 9 "retain every printed d1, d2, and d3 coefficient monomial",
       page 9 "apply the restricted determinant product and derive the absolute residual"]
  | .stateThreeWayInterpretation =>
      [page 10 "state the residual-to-three-way interpretation bridge"]
  | .interpretThreeWayTangle =>
      [page 10 "apply the interpretation to the invariant decomposition"
        .reconstructedStep]
  | .deriveThreeWayDecomposition => [page 10 "derive equation (24)" .reconstructedStep]
  | .calculateGHZExample => [page 10 "calculate the GHZ tangles"]
  | .calculateWFamilyExample => [page 6 "calculate the saturating family"]
  | .stateNQubitConjecture => [page 10 "state the qualified n-qubit conjecture"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def pureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pureMonogamy, kind := .pureThreeQubitTangleInequality,
    dependsOn := [],
    steps := [.stateScope, .defineTangle, .stateSpinFlipTraceFormula,
      .statePureState,
      .establishPureSetup,
      .calculatePairTraceBounds, .calculateTraceIdentity,
      .identifyCompositeTangle, .derivePureMonogamy,
      .establishSharedConstraint],
    outputs := [.pureMonogamy, .sharedConstraint, .tangleDefinition] }

def mixedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mixedExtension, kind := .convexRoofMixedStateExtension,
    dependsOn := [],
    steps := [.calculateMixedAverage, .deriveMixedMonogamy],
    outputs := [.mixedMonogamy] }

def sharpnessRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sharpnessAndMeasures,
    kind := .saturatingFamilyAndMeasureAssessment, dependsOn := [],
    steps := [.calculateSaturatingFamily, .establishSharpness,
      .stateAlternativeMeasureAssessment, .assessAlternativeMeasures,
      .calculateFormationCounterexample],
    outputs := [.sharpness, .alternativeMeasure, .formationCounterexample] }

def residualRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .residualThreeWayTangle,
    kind := .permutationInvariantResidualTangle, dependsOn := [],
    steps := [.defineResidualTangle, .calculateResidualPolynomial,
      .deriveThreeWayDecomposition, .stateThreeWayInterpretation,
      .interpretThreeWayTangle],
    outputs := [.threeWayDecomposition, .threeWayInterpretation] }

def examplesRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .examplesAndScope, kind := .examplesAndQualifiedGeneralization,
    dependsOn := [],
    steps := [.calculateGHZExample, .calculateWFamilyExample,
      .stateNQubitConjecture],
    outputs := [.ghz, .wFamily, .nQubitConjecture] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [pureRoute, mixedRoute, sharpnessRoute, residualRoute, examplesRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Coffman-Kundu-Wootters distributed entanglement",
    sources := [originalPaper "complete arXiv v2 paper, pp. 1-13"
      .directStatement],
    claims := claims, steps := steps,
    mainConclusion := .pureMonogamy }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    pureRoute.dependsOn = [] ∧
      mixedRoute.dependsOn = [] ∧
      sharpnessRoute.dependsOn = [] ∧
      residualRoute.dependsOn = [] ∧
      examplesRoute.dependsOn = [] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateScope = some ([], .scope) ∧
      argument.stepRule? .defineTangle = some ([], .tangleDefinition) ∧
      argument.stepRule? .stateSpinFlipTraceFormula =
        some ([], .spinFlipFormula) ∧
      argument.stepRule? .statePureState = some ([], .pureState) ∧
      argument.stepRule? .identifyCompositeTangle =
        some ([], .compositeIdentification) ∧
      argument.stepRule? .calculateMixedAverage =
        some ([], .mixedCalculation) ∧
      argument.stepRule? .calculateSaturatingFamily =
        some ([], .saturatingCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateAlternativeMeasureAssessment =
        some ([], .alternativeMeasureAssessment) ∧
      argument.stepRule? .calculateFormationCounterexample =
        some ([], .formationCounterexample) ∧
      argument.stepRule? .defineResidualTangle =
        some ([], .residualDefinition) ∧
      argument.stepRule? .calculateResidualPolynomial =
        some ([], .residualCalculation) ∧
      argument.stepRule? .stateThreeWayInterpretation =
        some ([], .threeWayInterpretationContract) ∧
      argument.stepRule? .calculateGHZExample = some ([], .ghz) ∧
      argument.stepRule? .calculateWFamilyExample =
        some ([], .wFamily) ∧
      argument.stepRule? .stateNQubitConjecture =
        some ([], .nQubitConjecture) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishPureSetup =
        some ([.scope, .pureState, .tangleDefinition], .pureSetup) ∧
      argument.stepRule? .calculatePairTraceBounds =
        some ([.spinFlipFormula], .pairTraceBounds) ∧
      argument.stepRule? .calculateTraceIdentity =
        some ([.spinFlipFormula], .traceIdentity) ∧
      argument.stepRule? .derivePureMonogamy =
        some ([.pairTraceBounds, .traceIdentity, .compositeIdentification],
          .pureMonogamy) ∧
      argument.stepRule? .establishSharedConstraint =
        some ([.pureSetup, .pureMonogamy], .sharedConstraint) ∧
      argument.stepRule? .deriveMixedMonogamy =
        some ([.mixedCalculation], .mixedMonogamy) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishSharpness =
        some ([.saturatingCalculation], .sharpness) ∧
      argument.stepRule? .assessAlternativeMeasures =
        some ([.sharpness, .alternativeMeasureAssessment],
          .alternativeMeasure) ∧
      argument.stepRule? .deriveThreeWayDecomposition =
        some ([.residualDefinition, .residualCalculation],
          .threeWayDecomposition) ∧
      argument.stepRule? .interpretThreeWayTangle =
        some ([.threeWayDecomposition, .threeWayInterpretationContract],
          .threeWayInterpretation) := by
  native_decide

theorem n_qubit_extension_retains_conjectural_status :
    argument.ClaimReliesOnJustification
      .nQubitConjecture .authorExpectation := by decide

end PhysicsLogic.Papers.CoffmanKunduWootters2000
