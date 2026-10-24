import PhysicsLogic.Logic.Route

/-!
# Thomas 1935 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for Thomas's finite-range and singular three-body arguments. The formal
semantics are in `PhysicsLogic.Papers.Thomas1935`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Thomas1935

open PhysicsLogic.Logic

inductive Atom where
  | finiteRangeSetup
  | finiteRangeVariationalCalculation
  | printedEquationThirtySixVariationalFamily
  | arbitrarilyDeepThreeBodyBinding
  | observedTritonBinding
  | observedConstraintCalculation
  | observedRangeConstraint
  | finiteRangeLowerBound
  | alternativeExhaustionCalculation
  | physicalAlternatives
  | singularPairwiseSetup
  | singularVariationalCalculation
  | noAlgebraicallyLeastEnergy
  | sharedPairwiseInputInsufficiency
  | uncontrolledNumericalRangeEstimate
  | qualitativeRangeConstraintWithUncontrolledEstimate
  | majoranaExchangeSetup
  | majoranaExchangeCalculation
  | majoranaExchangeQualification
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteSetup
  | finiteCalculation
  | equationThirtySixFamily
  | finiteCollapse
  | observedBinding
  | constraintCalculation
  | observedConstraint
  | rangeConstraint
  | exhaustionCalculation
  | alternatives
  | singularSetup
  | singularCalculation
  | singularCollapse
  | sharedInsufficiency
  | numericalQualification
  | qualifiedRangeConstraint
  | majoranaSetup
  | majoranaCalculation
  | majoranaNote
deriving DecidableEq, Repr

inductive StepId where
  | stateFiniteRangeSetup
  | supplyFiniteRangeCalculation
  | retainPrintedEquationThirtySix
  | deriveFiniteRangeCollapse
  | stateObservedBinding
  | supplyObservedConstraintCalculation
  | assembleObservedConstraint
  | deriveRangeConstraint
  | supplyAlternativeExhaustion
  | derivePhysicalAlternatives
  | stateSingularSetup
  | supplySingularCalculation
  | deriveSingularCollapse
  | realizeSharedPairwiseInsufficiency
  | stateNumericalQualification
  | deriveQualifiedRangeConstraint
  | stateMajoranaSetup
  | supplyMajoranaCalculation
  | deriveMajoranaNote
deriving DecidableEq, Repr

inductive RouteId where
  | finiteRangeCollapse
  | observedMassConstraint
  | singularLimitCollapse
  | scopeQualifications
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteRangeVariationalFamily
  | empiricalRangeConstraint
  | singularBoundaryObstruction
  | numericalAndExchangeScope
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "L. H. Thomas, The Interaction Between a Neutron and a Proton and the Structure of H^3, Physical Review 47 (1935) 903-909"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review " ++ pages ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteSetup .finiteRangeSetup .setupPremise
      [pageRange "pp. 903-904"
        "equations (1)-(6): attractive neutron-proton potential of finite support, normalized exterior A exp(-lambda r)/r deuteron, and h^2 lambda^2/(4 pi^2 m)=-E0",
       page 904
        "equations (10)-(12): both neutron-proton pair potentials, the mixed relative kinetic derivative, neglected neutron-neutron force, and symmetric neutron spatial state"],
    paperClaim .finiteCalculation .finiteRangeVariationalCalculation
      .intermediate
      [pageRange "pp. 904-907, eqs. (13)-(36)"
        "construct the trial function and derive the variational energy bound"
        .reconstructedStep],
    paperClaim .equationThirtySixFamily
      .printedEquationThirtySixVariationalFamily .intermediate
      [page 907
        "equation (36): after l=a/epsilon and mu=(1/a) epsilon exp(-1/(K epsilon^2)), the selected E1/E0 lower bound retains its a^-2, lambda, K, epsilon, exponential, and asymptotic-correction factors"],
    paperClaim .finiteCollapse .arbitrarilyDeepThreeBodyBinding
      .mainConclusion
      [page 903
        "the H^3 mass defect is made arbitrarily large by taking the interaction range sufficiently small"],
    paperClaim .observedBinding .observedTritonBinding .evidence
      [page 903
        "use the observed H^3 mass defect as the empirical constraint"],
    paperClaim .constraintCalculation .observedConstraintCalculation
      .intermediate
      [page 907
        "compare the variational collapse with the observed E1/E0 ratio"
        .reconstructedStep],
    paperClaim .observedConstraint .observedRangeConstraint .intermediate
      [page 907
        "apply the observed binding comparison to the established finite-range collapse"
        .reconstructedStep],
    paperClaim .rangeConstraint .finiteRangeLowerBound .mainConclusion
      [page 907
        "the interaction range cannot be very small compared with 10^-13 cm"],
    paperClaim .exhaustionCalculation .alternativeExhaustionCalculation
      .intermediate
      [page 903
        "exhaust the assumptions that can avoid the contradiction"
        .reconstructedStep],
    paperClaim .alternatives .physicalAlternatives .mainConclusion
      [page 903
        "either neutron-neutron repulsion is nonnegligible, neutron spatial symmetry is forbidden, or the neutron-proton force is not confined to a much shorter distance"],
    paperClaim .singularSetup .singularPairwiseSetup .setupPremise
      [pageRange "pp. 907-908, eqs. (37)-(50)"
        "retain the one-sided A(1/r-lambda) contact limit, normalized A exp(-lambda r)/r deuteron, 4 pi A^2=2 lambda, both distinct neutron-proton coincidence channels, the mixed relative kinetic derivative, and admissible three-body eigenstates",
       page 908
        "equation (46): the two pairwise conditions impose no independent boundary condition at the simultaneous three-body coincidence"],
    paperClaim .singularCalculation .singularVariationalCalculation
      .intermediate
      [pageRange "pp. 908-909, eqs. (50)-(58)"
        "retain equation (50), which bounds every admissible trial energy by any least eigenenergy, apply equation (51)'s two pair-contact and matching surface corrections rather than the nonconvergent naive gradient form, and construct admissible trial energies below every real bound"
        .reconstructedStep],
    paperClaim .singularCollapse .noAlgebraicallyLeastEnergy
      .mainConclusion
      [page 909
        "under the singularity assumption no admissible three-body eigenstate attains an algebraically least energy"],
    paperClaim .sharedInsufficiency
      .sharedPairwiseInputInsufficiency .mainConclusion
      [pageRange "pp. 907-909"
        "a deuteron-calibrated singular pairwise input does not determine a stable triton energy"
        .reconstructedStep],
    paperClaim .numericalQualification
      .uncontrolledNumericalRangeEstimate .interpretation
      [page 907
        "the numerical lower bound would be poor because the trial function need not approximate the true solution well"],
    paperClaim .qualifiedRangeConstraint
      .qualitativeRangeConstraintWithUncontrolledEstimate .interpretation
      [page 907
        "retain the qualitative lower-range conclusion while keeping the numerical estimate explicitly poor"
        .reconstructedStep],
    paperClaim .majoranaSetup .majoranaExchangeSetup .setupPremise
      [page 909
        "the note-added force is Majorana type and the chosen trial state is symmetric wherever the potential is nonzero"],
    paperClaim .majoranaCalculation .majoranaExchangeCalculation
      .intermediate
      [page 909
        "use support-local trial-state symmetry to show that the collapse argument is unchanged"
        .reconstructedStep],
    paperClaim .majoranaNote .majoranaExchangeQualification
      .interpretation
      [page 909
        "note added in proof: the argument is unchanged for a Majorana-type force because the trial state is symmetric where the potential is nonzero"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFiniteRangeSetup, premises := [],
      conclusion := .finiteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFiniteRangeCalculation, premises := [],
      conclusion := .finiteCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedEquationThirtySix,
      premises := [.finiteSetup, .finiteCalculation],
      conclusion := .equationThirtySixFamily,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFiniteRangeCollapse,
      premises := [.finiteSetup, .finiteCalculation,
        .equationThirtySixFamily],
      conclusion := .finiteCollapse, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateObservedBinding, premises := [],
      conclusion := .observedBinding, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .supplyObservedConstraintCalculation,
      premises := [],
      conclusion := .constraintCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .assembleObservedConstraint,
      premises := [.finiteSetup, .finiteCollapse, .observedBinding,
        .constraintCalculation],
      conclusion := .observedConstraint, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRangeConstraint,
      premises := [.observedConstraint],
      conclusion := .rangeConstraint, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyAlternativeExhaustion,
      premises := [],
      conclusion := .exhaustionCalculation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .derivePhysicalAlternatives,
      premises := [.observedConstraint, .exhaustionCalculation],
      conclusion := .alternatives, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateSingularSetup, premises := [],
      conclusion := .singularSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySingularCalculation, premises := [],
      conclusion := .singularCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSingularCollapse,
      premises := [.singularSetup, .singularCalculation],
      conclusion := .singularCollapse,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedPairwiseInsufficiency,
      premises := [.singularSetup, .singularCollapse],
      conclusion := .sharedInsufficiency,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateNumericalQualification,
      premises := [],
      conclusion := .numericalQualification,
      inference := .interpretation,
      justification := .interpretiveInference },
    { id := .deriveQualifiedRangeConstraint,
      premises := [.rangeConstraint, .numericalQualification],
      conclusion := .qualifiedRangeConstraint,
      inference := .interpretation,
      justification := .interpretiveInference },
    { id := .stateMajoranaSetup,
      premises := [],
      conclusion := .majoranaSetup,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMajoranaCalculation,
      premises := [],
      conclusion := .majoranaCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMajoranaNote,
      premises := [.finiteSetup, .finiteCollapse, .majoranaSetup,
        .majoranaCalculation],
      conclusion := .majoranaNote,
      inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateFiniteRangeSetup =>
      [pageRange "pp. 903-904" "state the finite-range pairwise assumptions"]
  | .supplyFiniteRangeCalculation =>
      [pageRange "pp. 904-907" "derive equations (13)-(36)"
        .reconstructedStep]
  | .retainPrintedEquationThirtySix =>
      [page 907
        "retain equation (36) from the finite-range setup and variational calculation"]
  | .deriveFiniteRangeCollapse =>
      [page 903 "take the range sufficiently small" .reconstructedStep]
  | .stateObservedBinding =>
      [page 903 "insert the observed H^3 mass defect"]
  | .supplyObservedConstraintCalculation =>
      [page 907 "compare the observed ratio with equation (36)"
        .reconstructedStep]
  | .assembleObservedConstraint =>
      [page 907
        "apply the comparison to the finite-range collapse and observed binding"
        .reconstructedStep]
  | .deriveRangeConstraint =>
      [page 907 "project the lower-range conclusion"
        .reconstructedStep]
  | .supplyAlternativeExhaustion =>
      [page 903 "enumerate revisions of the model assumptions"
        .reconstructedStep]
  | .derivePhysicalAlternatives =>
      [page 903 "state the three-way physical conclusion"]
  | .stateSingularSetup =>
      [pageRange "pp. 907-908" "state equations (37)-(50)"]
  | .supplySingularCalculation =>
      [pageRange "pp. 908-909" "derive equations (51)-(58)"
        .reconstructedStep]
  | .deriveSingularCollapse =>
      [page 909 "let the variational parameter tend to zero"
        .reconstructedStep]
  | .realizeSharedPairwiseInsufficiency =>
      [pageRange "pp. 907-909"
        "identify absence of a lowest energy as failure of pairwise input sufficiency"
        .reconstructedStep]
  | .stateNumericalQualification =>
      [page 907 "retain the poor numerical-control qualification"]
  | .deriveQualifiedRangeConstraint =>
      [page 907
        "retain the qualitative range requirement together with its poor numerical status"
        .reconstructedStep]
  | .stateMajoranaSetup =>
      [page 909
        "state the Majorana interaction and support-local trial-state symmetry"]
  | .supplyMajoranaCalculation =>
      [page 909
        "use support-local symmetry to retain the collapse argument"
        .reconstructedStep]
  | .deriveMajoranaNote =>
      [page 909 "retain the note-added Majorana qualification"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def finiteRangeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteRangeCollapse, kind := .finiteRangeVariationalFamily,
    dependsOn := [],
    steps := [.stateFiniteRangeSetup, .supplyFiniteRangeCalculation,
      .retainPrintedEquationThirtySix, .deriveFiniteRangeCollapse],
    outputs := [.finiteSetup, .equationThirtySixFamily, .finiteCollapse] }

def observedConstraintRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observedMassConstraint, kind := .empiricalRangeConstraint,
    dependsOn := [.finiteRangeCollapse],
    steps := [.stateObservedBinding,
      .supplyObservedConstraintCalculation, .assembleObservedConstraint,
      .deriveRangeConstraint, .supplyAlternativeExhaustion,
      .derivePhysicalAlternatives],
    outputs := [.observedConstraint, .rangeConstraint, .alternatives] }

def singularRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singularLimitCollapse, kind := .singularBoundaryObstruction,
    dependsOn := [],
    steps := [.stateSingularSetup, .supplySingularCalculation,
      .deriveSingularCollapse, .realizeSharedPairwiseInsufficiency],
    outputs := [.singularCollapse, .sharedInsufficiency] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeQualifications, kind := .numericalAndExchangeScope,
    dependsOn := [.observedMassConstraint, .finiteRangeCollapse],
    steps := [.stateNumericalQualification, .deriveQualifiedRangeConstraint,
      .stateMajoranaSetup, .supplyMajoranaCalculation,
      .deriveMajoranaNote],
    outputs := [.numericalQualification, .qualifiedRangeConstraint,
      .majoranaNote] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteRangeRoute, observedConstraintRoute, singularRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Thomas finite-range and singular three-body collapse (1935)"
    sources :=
      [originalPaper "complete paper, pp. 903-909" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .alternatives }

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
    finiteRangeRoute.dependsOn = [] ∧
      observedConstraintRoute.dependsOn = [.finiteRangeCollapse] ∧
      singularRoute.dependsOn = [] ∧
      scopeRoute.dependsOn =
        [.observedMassConstraint, .finiteRangeCollapse] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds finiteRangeRoute = [] ∧
      routedArgument.routeDependencyIds observedConstraintRoute =
        [.finiteRangeCollapse] ∧
      routedArgument.routeDependencyIds singularRoute = [] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.observedMassConstraint, .finiteRangeCollapse] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    finiteRangeRoute.outputs =
        [.finiteSetup, .equationThirtySixFamily, .finiteCollapse] ∧
      observedConstraintRoute.outputs =
        [.observedConstraint, .rangeConstraint, .alternatives] ∧
      singularRoute.outputs =
        [.singularCollapse, .sharedInsufficiency] ∧
      scopeRoute.outputs =
        [.numericalQualification, .qualifiedRangeConstraint,
          .majoranaNote] := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyFiniteRangeCalculation =
        some ([], .finiteCalculation) ∧
      argument.stepRule? .supplyObservedConstraintCalculation =
        some ([], .constraintCalculation) ∧
      argument.stepRule? .supplyAlternativeExhaustion =
        some ([], .exhaustionCalculation) ∧
      argument.stepRule? .supplySingularCalculation =
        some ([], .singularCalculation) ∧
      argument.stepRule? .supplyMajoranaCalculation =
        some ([], .majoranaCalculation) := by
  native_decide

theorem equation_thirty_six_family_is_retained_from_exact_finite_inputs :
    argument.stepRule? .retainPrintedEquationThirtySix =
      some ([.finiteSetup, .finiteCalculation],
        .equationThirtySixFamily) := by
  native_decide

theorem local_setup_inputs_are_independent_hypotheses :
    argument.stepRule? .stateFiniteRangeSetup =
        some ([], .finiteSetup) ∧
      argument.stepRule? .stateSingularSetup =
        some ([], .singularSetup) := by
  native_decide

theorem empirical_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateObservedBinding =
        some ([], .observedBinding) ∧
      argument.stepRule? .stateNumericalQualification =
        some ([], .numericalQualification) ∧
      argument.stepRule? .stateMajoranaSetup =
        some ([], .majoranaSetup) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveFiniteRangeCollapse =
        some ([.finiteSetup, .finiteCalculation,
          .equationThirtySixFamily], .finiteCollapse) ∧
      argument.stepRule? .assembleObservedConstraint =
        some
          ([.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation],
            .observedConstraint) ∧
      argument.stepRule? .deriveRangeConstraint =
        some ([.observedConstraint], .rangeConstraint) ∧
      argument.stepRule? .derivePhysicalAlternatives =
        some ([.observedConstraint, .exhaustionCalculation],
          .alternatives) ∧
      argument.stepRule? .deriveSingularCollapse =
        some ([.singularSetup, .singularCalculation], .singularCollapse) ∧
      argument.stepRule? .realizeSharedPairwiseInsufficiency =
        some
          ([.singularSetup, .singularCollapse],
            .sharedInsufficiency) ∧
      argument.stepRule? .deriveQualifiedRangeConstraint =
        some
          ([.rangeConstraint, .numericalQualification],
            .qualifiedRangeConstraint) ∧
      argument.stepRule? .deriveMajoranaNote =
        some
          ([.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation],
            .majoranaNote) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .assembleObservedConstraint =
        some
          ([.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation],
            .observedConstraint) ∧
      argument.stepRule? .deriveQualifiedRangeConstraint =
        some
          ([.rangeConstraint, .numericalQualification],
            .qualifiedRangeConstraint) ∧
      argument.stepRule? .deriveMajoranaNote =
        some
          ([.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation],
            .majoranaNote) := by
  native_decide

theorem alternatives_retain_interpretive_status :
    argument.ClaimReliesOnJustification
      .alternatives .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Thomas1935
