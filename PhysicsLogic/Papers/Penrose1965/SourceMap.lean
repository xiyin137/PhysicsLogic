import PhysicsLogic.Logic.Route

/-!
# Penrose 1965 Source Map

This auxiliary module records the source order and epistemic status of the
original Letter. Proposition-valued physical semantics are defined in
`PhysicsLogic.Papers.Penrose1965`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Penrose1965

open PhysicsLogic.Logic

inductive Atom where
  | symmetryMotivationSetup
  | symmetryScopeAssessment
  | genericCollapseNotSettled
  | collapseAndMatterSetup
  | trappedSurfaceConstruction
  | futureTrappedSurface
  | globalCausalSetup
  | futureNullCompletenessHypothesis
  | orthogonalNullCongruenceSetup
  | opticalScalarEvolutionCalculation
  | printedOpticalScalarFocusingFormula
  | finiteAffineAreaCollapseCalculation
  | areaCollapseCausticInterpretation
  | sharedCongruenceFocusing
  | orthogonalFamilyFocusingInterpretation
  | nullFocusingCalculation
  | compactBoundaryBridge
  | compactBoundaryCalculation
  | noncompactCauchyDegreeObstruction
  | futureNullIncompleteness
  | physicalAlternativesAssessment
  | alternativesExhaustive
  | physicalAlternatives
  | paperScope
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | symmetrySetup
  | symmetryAssessment
  | symmetryResult
  | collapseSetup
  | trappedCalculation
  | trappedResult
  | globalSetup
  | futureCompletenessHypothesis
  | nullCongruenceSetup
  | opticalScalarEvolution
  | opticalScalarFormula
  | finiteAffineCollapse
  | causticInterpretation
  | sharedFocusing
  | familyInterpretation
  | focusingCalculation
  | boundaryBridge
  | boundaryCalculation
  | topologyObstruction
  | incompletenessResult
  | alternativesAssessment
  | alternativesExhaustive
  | alternativesResult
  | scope
  | conclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateSymmetrySetup
  | assessSymmetryScope
  | deriveGenericScope
  | stateCollapseSetup
  | supplyTrappedCalculation
  | deriveTrappedSurface
  | stateGlobalSetup
  | supposeFutureNullCompleteness
  | selectOrthogonalNullCongruence
  | supplyOpticalScalarEvolution
  | retainPrintedOpticalScalarFormula
  | supplyFiniteAffineCollapse
  | interpretAreaCollapseAsCaustic
  | realizeSharedCongruenceFocusing
  | stateOrthogonalFamilyInterpretation
  | supplyFocusingCalculation
  | supplyBoundaryBridge
  | supplyBoundaryCalculation
  | supplyTopologyObstruction
  | deriveFutureIncompleteness
  | stateAlternativesAssessment
  | stateAlternativesExhaustive
  | derivePhysicalAlternatives
  | statePaperScope
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | symmetryScope
  | trappedSurface
  | globalIncompleteness
  | physicalAlternatives
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | nonsymmetricCollapseMotivation
  | criticalCollapseConstruction
  | trappedSurfaceTopologyContradiction
  | conditionalPhysicalInterpretation
  | directionalIncompletenessScope
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. Penrose, Gravitational Collapse and Space-Time Singularities, Physical Review Letters 14, 57-59 (1965)"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .symmetrySetup .symmetryMotivationSetup .setupPremise
      [originalPaper "p. 57, columns 1-2"
        "spherical collapse calculations exclude gravitational radiation and leave open whether their singularities are symmetry artifacts"],
    paperClaim .symmetryAssessment .symmetryScopeAssessment .intermediate
      [originalPaper "p. 57, column 2"
        "compare spherical and Kerr examples with collapse without symmetry"
        .reconstructedStep],
    paperClaim .symmetryResult .genericCollapseNotSettled .mainConclusion
      [originalPaper "p. 57, column 2"
        "highly symmetric exact solutions do not settle generic nonsymmetric collapse"],

    paperClaim .collapseSetup .collapseAndMatterSetup .setupPremise
      [originalPaper "p. 58, column 1"
        "Cauchy development, field equations, equations of state, nonnegative local energy, and a critical collapse condition"],
    paperClaim .trappedCalculation .trappedSurfaceConstruction .intermediate
      [originalPaper "p. 58, columns 1-2 and Fig. 1"
        "compute the Schwarzschild reference metric, its future null normals and A=4pi r^2; reconstruct sufficiently small nonspherical departures by a strict relative bound on both actual area expansions"
        .reconstructedStep],
    paperClaim .trappedResult .futureTrappedSurface .mainConclusion
      [originalPaper "p. 58, column 1, trapped-surface definition"
        "both future null expansions theta_out = -2rho_out and theta_in = -2rho_in are strictly negative at every surface point; r < 2m characterizes the spherical reference, not the general nonspherical target"],

    paperClaim .globalSetup .globalCausalSetup .setupPremise
      [originalPaper "pp. 58-59, assumptions (i)-(v)"
        "regular time-oriented spacetime, noncompact Cauchy hypersurface, nonnegative energy, and a trapped surface"],
    paperClaim .futureCompletenessHypothesis
      .futureNullCompletenessHypothesis .setupPremise
      [originalPaper "p. 59, column 1"
        "temporarily suppose that every future-directed null geodesic is complete"],
    paperClaim .nullCongruenceSetup .orthogonalNullCongruenceSetup
      .intermediate
      [originalPaper "p. 59, column 1"
        "select future-directed orthogonal null geodesics and identify their affine origin and local area profile with the same represented surface normal curve"
        .reconstructedStep],
    paperClaim .opticalScalarEvolution
      .opticalScalarEvolutionCalculation .intermediate
      [originalPaper "p. 59, column 1"
        "supply the optical-scalar equalities, shear and null-energy Ricci signs, and identification of the local area curve; derive concavity from those equations"
        .reconstructedStep],
    paperClaim .opticalScalarFormula
      .printedOpticalScalarFocusingFormula .intermediate
      [originalPaper "p. 59, column 1"
        "retain the displayed square-root-area equality chain, Phi definition, source signs, and positive initial rho derived from the same trapped-surface area curve",
       originalPaper "p. 59, column 1, area and convergence definitions"
        "retain the underlying first-order area/convergence transport needed to turn positive rho into initial contraction"
        .reconstructedStep],
    paperClaim .finiteAffineCollapse
      .finiteAffineAreaCollapseCalculation .intermediate
      [originalPaper "p. 59, column 1"
        "retain the selected typed finite-collapse calculation and analytic continuation through each normal profile's inverse-convergence bound under temporary completeness; derive each actual area zero from its optical equations"
        .reconstructedStep],
    paperClaim .causticInterpretation
      .areaCollapseCausticInterpretation .intermediate
      [originalPaper "p. 59, column 1"
        "interpret zero cross-sectional area as a caustic and congruence focusing, without identifying that finite caustic with an inextendible null geodesic"],
    paperClaim .sharedFocusing .sharedCongruenceFocusing .intermediate
      [originalPaper "p. 59, column 1"
        "realize the selected finite-affine congruence-focusing route"
        .normalizedStatement],
    paperClaim .familyInterpretation
      .orthogonalFamilyFocusingInterpretation .intermediate
      [originalPaper "p. 59, column 1"
        "retain transverse continuity of the actual initial convergence and representation of future real affine coordinates; derive a uniform positive margin on the compact surface and apply the optical calculation to every generator in both normal families"
        .reconstructedStep],
    paperClaim .focusingCalculation .nullFocusingCalculation .intermediate
      [originalPaper "p. 59, column 1"
        "every represented orthogonal normal profile reaches an actual area zero and geometric caustic within one common finite affine bound under temporary completeness; the selected profile is not extrapolated to the other normals"],
    paperClaim .boundaryBridge .compactBoundaryBridge .intermediate
      [originalPaper "p. 59, column 1"
        "use finite focusing under temporary completeness to derive a compact causal boundary"
        .reconstructedStep],
    paperClaim .boundaryCalculation .compactBoundaryCalculation .intermediate
      [originalPaper "p. 59, column 1"
        "the future causal boundary is generated by a compact family of finite null segments and is compact"
        .reconstructedStep],
    paperClaim .topologyObstruction .noncompactCauchyDegreeObstruction
      .intermediate
      [originalPaper "p. 59, columns 1-2"
        "transport signed degree n_plus-n_minus=1 from boundary interpolation s=1 to Cauchy interpolation s=0; its bounded compact image contradicts unbounded noncompact Cauchy coordinates"
        .reconstructedStep],
    paperClaim .incompletenessResult .futureNullIncompleteness
      .mainConclusion
      [originalPaper "pp. 58-59"
        "assumptions (i)-(v) are inconsistent; retaining the other assumptions rejects future null completeness"],

    paperClaim .alternativesAssessment .physicalAlternativesAssessment
      .intermediate
      [originalPaper "p. 58, column 1"
        "if physical spacetime singularities are disallowed, list negative energy, field-equation violation, incompleteness, or breakdown of spacetime"
        .reconstructedStep],
    paperClaim .alternativesExhaustive .alternativesExhaustive .setupPremise
      [originalPaper "p. 58, column 1"
        "present the four alternatives as the paper's physical assessment"],
    paperClaim .alternativesResult .physicalAlternatives .mainConclusion
      [originalPaper "p. 58, column 1"
        "at least one of the four stated physical alternatives must be accepted"],

    paperClaim .scope .paperScope .setupPremise
      [originalPaper "p. 59, footnote 9"
        "visibility of singularities is not covered; the Letter does not calculate curvature divergence or establish a black-hole theorem"],
    paperClaim .conclusion .qualifiedConclusion .mainConclusion
      [originalPaper "pp. 58-59"
        "generic trapped collapse yields directional null incompleteness under retained assumptions, with stronger interpretations left separate"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSymmetrySetup, premises := [],
      conclusion := .symmetrySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessSymmetryScope, premises := [],
      conclusion := .symmetryAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveGenericScope,
      premises := [.symmetrySetup, .symmetryAssessment],
      conclusion := .symmetryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCollapseSetup, premises := [],
      conclusion := .collapseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTrappedCalculation, premises := [],
      conclusion := .trappedCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveTrappedSurface,
      premises := [.collapseSetup, .trappedCalculation],
      conclusion := .trappedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGlobalSetup, premises := [],
      conclusion := .globalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supposeFutureNullCompleteness,
      premises := [.globalSetup, .trappedResult],
      conclusion := .futureCompletenessHypothesis,
      inference := .introduce,
      justification := .reductioHypothesis },
    { id := .selectOrthogonalNullCongruence, premises := [],
      conclusion := .nullCongruenceSetup, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyOpticalScalarEvolution, premises := [],
      conclusion := .opticalScalarEvolution, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedOpticalScalarFormula,
      premises := [.globalSetup, .trappedResult, .opticalScalarEvolution],
      conclusion := .opticalScalarFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyFiniteAffineCollapse, premises := [],
      conclusion := .finiteAffineCollapse, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretAreaCollapseAsCaustic, premises := [],
      conclusion := .causticInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .realizeSharedCongruenceFocusing,
      premises := [.globalSetup, .trappedResult,
        .futureCompletenessHypothesis, .nullCongruenceSetup,
        .opticalScalarEvolution, .finiteAffineCollapse,
        .causticInterpretation],
      conclusion := .sharedFocusing, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateOrthogonalFamilyInterpretation, premises := [],
      conclusion := .familyInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyFocusingCalculation,
      premises := [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
        .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
        .causticInterpretation, .familyInterpretation],
      conclusion := .focusingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyBoundaryBridge, premises := [],
      conclusion := .boundaryBridge, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyBoundaryCalculation,
      premises := [.globalSetup, .trappedResult,
        .futureCompletenessHypothesis, .focusingCalculation,
        .boundaryBridge],
      conclusion := .boundaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyTopologyObstruction, premises := [],
      conclusion := .topologyObstruction, inference := .obstruction,
      justification := .deferredCalculation },
    { id := .deriveFutureIncompleteness,
      premises := [.futureCompletenessHypothesis, .globalSetup,
        .trappedResult, .boundaryCalculation, .topologyObstruction],
      conclusion := .incompletenessResult,
      inference := .obstruction,
      justification := .logicalRule,
      discharges := [.supposeFutureNullCompleteness] },

    { id := .stateAlternativesAssessment, premises := [],
      conclusion := .alternativesAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateAlternativesExhaustive, premises := [],
      conclusion := .alternativesExhaustive, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .derivePhysicalAlternatives,
      premises := [.trappedResult, .alternativesAssessment,
        .alternativesExhaustive],
      conclusion := .alternativesResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .statePaperScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.incompletenessResult, .scope],
      conclusion := .conclusion, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateSymmetrySetup =>
      [originalPaper "p. 57" "state the symmetry limitation of prior exact models"]
  | .assessSymmetryScope =>
      [originalPaper "p. 57" "compare spherical and Kerr symmetry"
        .reconstructedStep]
  | .deriveGenericScope =>
      [originalPaper "p. 57" "motivate collapse without symmetry"]
  | .stateCollapseSetup =>
      [originalPaper "p. 58" "state matter, equation, energy, and collapse conditions"]
  | .supplyTrappedCalculation =>
      [originalPaper "p. 58 and Fig. 1" "construct and perturb the trapped surface"
        .reconstructedStep]
  | .deriveTrappedSurface =>
      [originalPaper "p. 58" "identify the future-trapped surface"]
  | .stateGlobalSetup =>
      [originalPaper "pp. 58-59, assumptions (i)-(v)"
        "state the global theorem assumptions"]
  | .supposeFutureNullCompleteness =>
      [originalPaper "p. 59" "suppose future null completeness for contradiction"]
  | .selectOrthogonalNullCongruence =>
      [originalPaper "p. 59"
        "select orthogonal null generators and their area profile"
        .reconstructedStep]
  | .supplyOpticalScalarEvolution =>
      [originalPaper "p. 59"
        "apply the optical-scalar equation and energy-sign input"
        .reconstructedStep]
  | .retainPrintedOpticalScalarFormula =>
      [originalPaper "p. 59"
        "retain the displayed A^(1/2), rho, shear, and Phi chain from the checked optical calculation"]
  | .supplyFiniteAffineCollapse =>
      [originalPaper "p. 59"
        "integrate the concavity estimate to finite affine-area collapse"
        .reconstructedStep]
  | .interpretAreaCollapseAsCaustic =>
      [originalPaper "p. 59" "identify area collapse with a caustic"]
  | .realizeSharedCongruenceFocusing =>
      [originalPaper "p. 59"
        "normalize the local calculation as finite-parameter focusing"]
  | .stateOrthogonalFamilyInterpretation =>
      [originalPaper "p. 59"
        "retain transverse continuity and an actual affine-coordinate representation before deriving the compact-surface uniform bound"
        .reconstructedStep]
  | .supplyFocusingCalculation =>
      [originalPaper "p. 59"
        "apply the indexed optical and continuation data to every normal, realize each area zero through shared congruence focusing, and derive one finite bound from the compact-surface convergence margin"]
  | .supplyBoundaryBridge =>
      [originalPaper "p. 59"
        "state the global-causal compact-boundary bridge"
        .reconstructedStep]
  | .supplyBoundaryCalculation =>
      [originalPaper "p. 59" "derive compactness of the causal boundary"
        .reconstructedStep]
  | .supplyTopologyObstruction =>
      [originalPaper "p. 59" "outline the degree contradiction and defer full details"
        .reconstructedStep]
  | .deriveFutureIncompleteness =>
      [originalPaper "p. 59" "discharge future completeness"]
  | .stateAlternativesAssessment =>
      [originalPaper "p. 58" "state the four physical alternatives"]
  | .stateAlternativesExhaustive =>
      [originalPaper "p. 58" "treat the listed alternatives as the physical assessment"]
  | .derivePhysicalAlternatives =>
      [originalPaper "p. 58" "infer that one listed alternative must hold"]
  | .statePaperScope =>
      [originalPaper "p. 59, footnote 9" "exclude the visible-singularity question"]
  | .retainQualifiedConclusion =>
      [originalPaper "pp. 58-59" "retain directional and interpretive qualifications"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def symmetryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .symmetryScope, kind := .nonsymmetricCollapseMotivation,
    dependsOn := [],
    steps := [.stateSymmetrySetup, .assessSymmetryScope,
      .deriveGenericScope],
    outputs := [.symmetryResult] }

def trappedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .trappedSurface, kind := .criticalCollapseConstruction,
    dependsOn := [],
    steps := [.stateCollapseSetup, .supplyTrappedCalculation,
      .deriveTrappedSurface],
    outputs := [.trappedResult] }

def incompletenessRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .globalIncompleteness,
    kind := .trappedSurfaceTopologyContradiction,
    dependsOn := [.trappedSurface],
    steps := [.stateGlobalSetup, .supposeFutureNullCompleteness,
      .selectOrthogonalNullCongruence, .supplyOpticalScalarEvolution,
      .retainPrintedOpticalScalarFormula, .supplyFiniteAffineCollapse,
      .interpretAreaCollapseAsCaustic,
      .realizeSharedCongruenceFocusing,
      .stateOrthogonalFamilyInterpretation, .supplyFocusingCalculation,
      .supplyBoundaryBridge, .supplyBoundaryCalculation,
      .supplyTopologyObstruction,
      .deriveFutureIncompleteness],
    outputs := [.incompletenessResult, .opticalScalarFormula] }

def alternativesRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalAlternatives, kind := .conditionalPhysicalInterpretation,
    dependsOn := [.trappedSurface],
    steps := [.stateAlternativesAssessment, .stateAlternativesExhaustive,
      .derivePhysicalAlternatives],
    outputs := [.alternativesResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .directionalIncompletenessScope,
    dependsOn := [.globalIncompleteness],
    steps := [.statePaperScope, .retainQualifiedConclusion],
    outputs := [.conclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [symmetryRoute, trappedRoute, incompletenessRoute, alternativesRoute,
    scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Penrose gravitational collapse and singularities (1965)"
    sources := [originalPaper "pp. 57-59" "complete original journal Letter"]
    claims := claims
    steps := steps
    mainConclusion := .conclusion }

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
    symmetryRoute.dependsOn = [] ∧
      trappedRoute.dependsOn = [] ∧
      incompletenessRoute.dependsOn = [.trappedSurface] ∧
      alternativesRoute.dependsOn = [.trappedSurface] ∧
      scopeRoute.dependsOn = [.globalIncompleteness] := by
  decide

theorem setup_scope_and_reductio_inputs_are_explicit :
    argument.stepRule? .stateSymmetrySetup =
        some ([], .symmetrySetup) ∧
      argument.stepRule? .stateCollapseSetup =
        some ([], .collapseSetup) ∧
      argument.stepRule? .stateGlobalSetup =
        some ([], .globalSetup) ∧
      argument.stepRule? .supposeFutureNullCompleteness =
        some ([.globalSetup, .trappedResult],
          .futureCompletenessHypothesis) ∧
      argument.stepRule? .stateAlternativesExhaustive =
        some ([], .alternativesExhaustive) ∧
      argument.stepRule? .statePaperScope =
        some ([], .scope) := by
  decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .assessSymmetryScope =
        some ([], .symmetryAssessment) ∧
      argument.stepRule? .supplyTrappedCalculation =
        some ([], .trappedCalculation) ∧
      argument.stepRule? .selectOrthogonalNullCongruence =
        some ([], .nullCongruenceSetup) ∧
      argument.stepRule? .supplyOpticalScalarEvolution =
        some ([], .opticalScalarEvolution) ∧
      argument.stepRule? .supplyFiniteAffineCollapse =
        some ([], .finiteAffineCollapse) ∧
      argument.stepRule? .interpretAreaCollapseAsCaustic =
        some ([], .causticInterpretation) ∧
      argument.stepRule? .stateOrthogonalFamilyInterpretation =
        some ([], .familyInterpretation) ∧
      argument.stepRule? .supplyBoundaryBridge =
        some ([], .boundaryBridge) ∧
      argument.stepRule? .supplyTopologyObstruction =
        some ([], .topologyObstruction) ∧
      argument.stepRule? .stateAlternativesAssessment =
        some ([], .alternativesAssessment) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGenericScope =
        some ([.symmetrySetup, .symmetryAssessment],
          .symmetryResult) ∧
      argument.stepRule? .deriveTrappedSurface =
        some ([.collapseSetup, .trappedCalculation], .trappedResult) ∧
      argument.stepRule? .retainPrintedOpticalScalarFormula =
        some ([.globalSetup, .trappedResult, .opticalScalarEvolution],
          .opticalScalarFormula) ∧
      argument.stepRule? .realizeSharedCongruenceFocusing =
        some ([.globalSetup, .trappedResult,
          .futureCompletenessHypothesis, .nullCongruenceSetup,
          .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation], .sharedFocusing) ∧
      argument.stepRule? .supplyFocusingCalculation =
        some ([.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation],
          .focusingCalculation) ∧
      argument.stepRule? .supplyBoundaryCalculation =
        some ([.globalSetup, .trappedResult,
          .futureCompletenessHypothesis, .focusingCalculation,
          .boundaryBridge], .boundaryCalculation) ∧
      argument.stepRule? .deriveFutureIncompleteness =
        some ([.futureCompletenessHypothesis, .globalSetup,
          .trappedResult, .boundaryCalculation, .topologyObstruction],
          .incompletenessResult) ∧
      argument.stepRule? .derivePhysicalAlternatives =
        some ([.trappedResult, .alternativesAssessment,
          .alternativesExhaustive], .alternativesResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.incompletenessResult, .scope], .conclusion) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .opticalScalarFormula .supplyOpticalScalarEvolution ∧
      argument.ClaimReliesOnStep
        .incompletenessResult .deriveTrappedSurface ∧
      argument.ClaimReliesOnStep
        .alternativesResult .deriveTrappedSurface ∧
      argument.ClaimReliesOnStep
        .conclusion .deriveFutureIncompleteness := by
  decide

theorem global_route_exposes_printed_optical_scalar_formula :
    incompletenessRoute.outputs =
        [.incompletenessResult, .opticalScalarFormula] ∧
      argument.stepRule? .retainPrintedOpticalScalarFormula =
        some ([.globalSetup, .trappedResult, .opticalScalarEvolution],
          .opticalScalarFormula) ∧
      argument.ClaimReliesOnStep
        .opticalScalarFormula .supplyOpticalScalarEvolution := by
  native_decide

theorem incompleteness_retains_deferred_topology_detail :
    argument.ClaimReliesOnJustification
      .incompletenessResult .deferredCalculation := by
  decide

theorem incompleteness_reductio_is_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by
  native_decide

theorem incompleteness_output_discharges_future_completeness :
    argument.ClaimIndependentOfJustification
      .incompletenessResult .reductioHypothesis := by
  native_decide

theorem trapped_surface_retains_controlled_deformation_status :
    argument.ClaimReliesOnJustification
      .trappedResult .controlledApproximation := by
  decide

theorem focusing_retains_reductio_calculation_and_interpretation :
    argument.ClaimReliesOnJustification
        .focusingCalculation .reductioHypothesis ∧
      argument.ClaimReliesOnJustification
          .focusingCalculation .paperDerivation ∧
        argument.ClaimReliesOnJustification
          .focusingCalculation .interpretiveInference := by
  decide

theorem conclusion_retains_open_and_interpretive_scope :
    argument.ClaimReliesOnJustification .conclusion .openObligation ∧
      argument.ClaimReliesOnJustification
        .conclusion .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Penrose1965
