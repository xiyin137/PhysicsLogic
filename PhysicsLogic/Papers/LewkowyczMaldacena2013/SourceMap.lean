import PhysicsLogic.Logic.Route

/-!
# Lewkowycz-Maldacena 2013 Source Map

This auxiliary module records provenance, route order, and epistemic status
in the original arXiv v1 TeX. The paper-local replica and gravity semantics
are defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LewkowyczMaldacena2013

open PhysicsLogic.Logic

inductive Atom where
  | euclideanDensityMatrixSetup
  | integerReplicaConstruction
  | replicaEntropyContinuation
  | replicaEntropyCalculation
  | densityMatrixEntropyResult
  | scalarExampleLocalSetup
  | scalarExampleSetup
  | scalarExampleCalculation
  | scalarEntropyAreaAgreement
  | replicaSymmetricFixedSurfaceLocalSetup
  | replicaSymmetricFixedSurfaceSetup
  | analyticContinuationAssumptions
  | nearDefectEinsteinEquations
  | nearDefectEinsteinCalculation
  | minimalSurfaceCondition
  | coneAreaCalculation
  | generalizedGravityAreaEntropy
  | adsCftSubregionSetup
  | adsCftEntropyBridge
  | adsCftOutputLocalData
  | sharedHolographicRegionEntropy
  | reflectionEntanglementSetup
  | reflectionEntanglementBridge
  | reflectionEntanglementInterpretation
  | scopeAssessment
  | qualifiedDerivationScope
deriving DecidableEq, Repr

inductive ClaimId where
  | densitySetup
  | integerReplicas
  | replicaContinuation
  | replicaEntropyCalculation
  | densityEntropy
  | scalarLocalSetup
  | scalarSetup
  | scalarCalculation
  | scalarAgreement
  | fixedSurfaceLocalSetup
  | fixedSurface
  | continuationAssumptions
  | einsteinEquations
  | einsteinCalculation
  | minimalSurface
  | coneCalculation
  | gravityAreaEntropy
  | adsCftSetup
  | adsCftBridge
  | adsCftOutputLocalData
  | holographicEntropy
  | reflectionSetup
  | reflectionBridge
  | reflectionInterpretation
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | prepareEuclideanDensityMatrix
  | constructIntegerReplicas
  | stateReplicaEntropyContinuation
  | supplyReplicaEntropyCalculation
  | deriveDensityMatrixEntropy
  | stateScalarLocalSetup
  | deriveScalarSetup
  | supplyScalarCalculation
  | deriveScalarAgreement
  | stateReplicaFixedSurfaceLocalSetup
  | deriveReplicaFixedSurface
  | stateContinuationAssumptions
  | stateNearDefectEinsteinEquations
  | supplyEinsteinCalculation
  | deriveMinimalSurface
  | supplyConeCalculation
  | deriveGravityAreaEntropy
  | translateBoundarySubregion
  | stateAdsCftEntropyBridge
  | stateAdsCftOutputLocalData
  | deriveHolographicEntropy
  | stateReflectionSetup
  | stateReflectionBridge
  | deriveReflectionInterpretation
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | euclideanDensityMatrix
  | replicaConstruction
  | scalarExample
  | integerReplicaGeometry
  | minimalSurfaceCondition
  | coneAreaEntropy
  | adsCftEntanglement
  | reflectionInterpretation
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | euclideanPreparation
  | replicaTraceAndContinuation
  | explicitPerturbativeCheck
  | replicaSymmetryGeometry
  | conditionalEinsteinDerivation
  | localConeCalculation
  | holographicSubregionTranslation
  | reflectionSymmetricInterpretation
  | explicitOpenObligations
deriving DecidableEq, Repr

def originalPaper
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Lewkowycz and J. Maldacena, Generalized Gravitational Entropy (2013)"
    locator :=
      "arXiv:1304.4926v1, author TeX lines " ++ lines ++
        ": " ++ description
    relation := relation }

def atomClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (lines description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role,
    sources := [originalPaper lines description relation] }

def claims : List (Claim ClaimId Atom) :=
  [
    atomClaim .densitySetup .euclideanDensityMatrixSetup .setupPremise
      "954-968"
      "Euclidean evolution prepares an unnormalized density matrix and closing the circle computes its trace",
    atomClaim .integerReplicas .integerReplicaConstruction .setupPremise
      "963-999, 1831-1842"
      "period-2pi-n smooth classical bulk geometries compute traces of integer powers",
    atomClaim .replicaContinuation .replicaEntropyContinuation
      .setupPremise "972-999"
      "assume analytic continuation of the replica partition function near n=1",
    atomClaim .replicaEntropyCalculation .replicaEntropyCalculation
      .intermediate "972-999"
      "analytic continuation of Z(n) and the derivative at n=1 compute normalized von Neumann entropy",
    atomClaim .densityEntropy .densityMatrixEntropyResult .mainConclusion
      "972-979"
      "the replica derivative equals the entropy of the normalized density matrix",

    atomClaim .scalarLocalSetup .scalarExampleLocalSetup .setupPremise
      "1052-1088"
      "BTZ with a boundary scalar perturbation that breaks geometric U(1) symmetry",
    atomClaim .scalarSetup .scalarExampleSetup .intermediate
      "1052-1125"
      "combine the density-entropy output with the selected scalar perturbation"
      .reconstructedStep,
    atomClaim .scalarCalculation .scalarExampleCalculation .intermediate
      "1078-1123, 1908-2006"
      "replica action and Einstein backreaction calculations at quadratic order",
    atomClaim .scalarAgreement .scalarEntropyAreaAgreement .evidence
      "1113-1125, 1910-1912, 1998-2006"
      "the replica entropy change equals the change in the surface area",

    atomClaim .fixedSurfaceLocalSetup
      .replicaSymmetricFixedSurfaceLocalSetup
      .setupPremise "1368-1401"
      "assumed bulk Z_n symmetry and its codimension-two fixed surface where the circle contracts",
    atomClaim .fixedSurface .replicaSymmetricFixedSurfaceSetup
      .intermediate "963-999, 1368-1401"
      "combine integer replicas with the selected replica-symmetric fixed surface"
      .reconstructedStep,
    atomClaim .continuationAssumptions .analyticContinuationAssumptions
      .setupPremise "1413-1448, 1851-1858"
      "noninteger continuation, fixed periodic modes, and controlled mild singularities"
      .normalizedStatement,
    atomClaim .einsteinEquations .nearDefectEinsteinEquations
      .setupPremise "1453-1595"
      "assume the near-defect Einstein equations at the selected replica surface",
    atomClaim .einsteinCalculation .nearDefectEinsteinCalculation
      .intermediate "1453-1595"
      "near-defect Einstein equations and periodicity eliminate both extrinsic-curvature traces",
    atomClaim .minimalSurface .minimalSurfaceCondition .mainConclusion
      "1582-1597"
      "K1 and K2 vanish, giving the equations of motion of a minimal-area surface while traceless parts may remain",

    atomClaim .coneCalculation .coneAreaCalculation .intermediate
      "1605-1635"
      "local cone variation leaves only the transverse curvature contribution",
    atomClaim .gravityAreaEntropy .generalizedGravityAreaEntropy
      .mainConclusion "1608-1629, 1868-1871"
      "generalized gravitational entropy equals area over four G",

    atomClaim .adsCftSetup .adsCftSubregionSetup .setupPremise
      "1678-1753"
      "boundary subregion replica geometry translates through standard AdS/CFT to the gravity replica problem",
    atomClaim .adsCftBridge .adsCftEntropyBridge .intermediate
      "1745-1753"
      "the boundary replica entropy is identified with generalized gravitational entropy",
    atomClaim .adsCftOutputLocalData .adsCftOutputLocalData
      .setupPremise "1748-1753"
      "identify the selected surface area and selected entropy normalization",
    atomClaim .holographicEntropy .sharedHolographicRegionEntropy
      .mainConclusion "1678-1753"
      "the anchored codimension-two minimal surface computes the selected boundary-region entropy",

    atomClaim .reflectionSetup .reflectionEntanglementSetup
      .setupPremise "1775-1795"
      "time-reflection symmetric Euclidean data prepare a bipartite pure state and reduced density matrix",
    atomClaim .reflectionBridge .reflectionEntanglementBridge
      .intermediate "1789-1796"
      "partial-trace preparation permits an entanglement interpretation",
    atomClaim .reflectionInterpretation
      .reflectionEntanglementInterpretation .interpretation
      "1789-1796"
      "the generalized entropy is entanglement entropy between the two prepared factors",

    atomClaim .scopeAssessment .scopeAssessment .setupPremise
      "1848-1893"
      "continuation assumptions are justified only by the example; time-dependent and higher-derivative extensions remain open",
    atomClaim .scopeConclusion .qualifiedDerivationScope .mainConclusion
      "1851-1893"
      "retain the result as a conditional classical derivation with explicit unresolved extensions"
      .reconstructedStep
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .prepareEuclideanDensityMatrix, premises := [],
      conclusion := .densitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .constructIntegerReplicas, premises := [],
      conclusion := .integerReplicas, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateReplicaEntropyContinuation, premises := [],
      conclusion := .replicaContinuation, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyReplicaEntropyCalculation,
      premises := [],
      conclusion := .replicaEntropyCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveDensityMatrixEntropy,
      premises := [.densitySetup, .integerReplicas,
        .replicaContinuation, .replicaEntropyCalculation],
      conclusion := .densityEntropy,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScalarLocalSetup, premises := [],
      conclusion := .scalarLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveScalarSetup,
      premises := [.densityEntropy, .scalarLocalSetup],
      conclusion := .scalarSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyScalarCalculation, premises := [],
      conclusion := .scalarCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveScalarAgreement,
      premises := [.scalarSetup, .scalarCalculation],
      conclusion := .scalarAgreement,
      inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateReplicaFixedSurfaceLocalSetup, premises := [],
      conclusion := .fixedSurfaceLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveReplicaFixedSurface,
      premises := [.integerReplicas, .fixedSurfaceLocalSetup],
      conclusion := .fixedSurface, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateContinuationAssumptions, premises := [],
      conclusion := .continuationAssumptions, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateNearDefectEinsteinEquations, premises := [],
      conclusion := .einsteinEquations, inference := .introduce,
      justification := .importedResult },
    { id := .supplyEinsteinCalculation,
      premises := [],
      conclusion := .einsteinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMinimalSurface,
      premises := [.fixedSurface, .continuationAssumptions,
        .einsteinEquations, .einsteinCalculation],
      conclusion := .minimalSurface,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyConeCalculation,
      premises := [],
      conclusion := .coneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGravityAreaEntropy,
      premises := [.continuationAssumptions, .minimalSurface,
        .coneCalculation],
      conclusion := .gravityAreaEntropy,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .translateBoundarySubregion,
      premises := [],
      conclusion := .adsCftSetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .stateAdsCftEntropyBridge,
      premises := [],
      conclusion := .adsCftBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateAdsCftOutputLocalData, premises := [],
      conclusion := .adsCftOutputLocalData, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveHolographicEntropy,
      premises := [.minimalSurface, .gravityAreaEntropy,
        .adsCftSetup, .adsCftBridge, .adsCftOutputLocalData],
      conclusion := .holographicEntropy,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateReflectionSetup, premises := [],
      conclusion := .reflectionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateReflectionBridge, premises := [],
      conclusion := .reflectionBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveReflectionInterpretation,
      premises := [.reflectionSetup, .reflectionBridge],
      conclusion := .reflectionInterpretation,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedScope,
      premises := [.minimalSurface, .holographicEntropy,
        .scopeAssessment],
      conclusion := .scopeConclusion, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .prepareEuclideanDensityMatrix =>
      [originalPaper "954-968" "prepare the Euclidean density matrix"]
  | .constructIntegerReplicas =>
      [originalPaper "987-999" "construct smooth integer replicas"]
  | .stateReplicaEntropyContinuation =>
      [originalPaper "972-999" "state the analytic continuation near n=1"]
  | .supplyReplicaEntropyCalculation =>
      [originalPaper "972-979" "differentiate the continued replica partition function"
        .reconstructedStep]
  | .deriveDensityMatrixEntropy =>
      [originalPaper "972-979" "identify the derivative with von Neumann entropy"]
  | .stateScalarLocalSetup =>
      [originalPaper "1052-1088" "select the non-U(1) scalar example"
        .reconstructedStep]
  | .deriveScalarSetup =>
      [originalPaper "1052-1125"
        "combine density entropy with the selected scalar perturbation"
        .reconstructedStep]
  | .supplyScalarCalculation =>
      [originalPaper "1078-1123" "compute action and backreaction"
        .reconstructedStep]
  | .deriveScalarAgreement =>
      [originalPaper "1113-1125" "compare entropy and area changes"]
  | .stateReplicaFixedSurfaceLocalSetup =>
      [originalPaper "1368-1401" "assume replica symmetry and select its fixed surface"]
  | .deriveReplicaFixedSurface =>
      [originalPaper "963-999, 1368-1401"
        "combine integer replicas with their selected fixed surface"
        .reconstructedStep]
  | .stateContinuationAssumptions =>
      [originalPaper "1413-1448" "state noninteger continuation assumptions"]
  | .stateNearDefectEinsteinEquations =>
      [originalPaper "1453-1595"
        "state the near-defect Einstein-equation input"]
  | .supplyEinsteinCalculation =>
      [originalPaper "1453-1595" "analyze the singular Einstein equations"
        .reconstructedStep]
  | .deriveMinimalSurface =>
      [originalPaper "1582-1597" "deduce vanishing traces and minimality"]
  | .supplyConeCalculation =>
      [originalPaper "1605-1627" "localize the action variation at the cone"
        .reconstructedStep]
  | .deriveGravityAreaEntropy =>
      [originalPaper "1628-1629" "obtain the area entropy"]
  | .translateBoundarySubregion =>
      [originalPaper "1678-1748" "translate the field-theory replica boundary data"]
  | .stateAdsCftEntropyBridge =>
      [originalPaper "1745-1753" "apply the standard AdS/CFT relation"]
  | .stateAdsCftOutputLocalData =>
      [originalPaper "1748-1753"
        "state the selected area and entropy normalization data"]
  | .deriveHolographicEntropy =>
      [originalPaper "1748-1753" "derive the subregion area formula"
        .reconstructedStep]
  | .stateReflectionSetup =>
      [originalPaper "1775-1795" "cut reflection-symmetric Euclidean data"]
  | .stateReflectionBridge =>
      [originalPaper "1789-1796" "identify the partial trace"
        .reconstructedStep]
  | .deriveReflectionInterpretation =>
      [originalPaper "1789-1796" "interpret the entropy as bipartite entanglement"]
  | .stateScopeAssessment =>
      [originalPaper "1848-1893" "state assumptions and open extensions"]
  | .retainQualifiedScope =>
      [originalPaper "1851-1893" "retain conditional derivation status"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def euclideanDensityMatrixRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .euclideanDensityMatrix, kind := .euclideanPreparation,
    dependsOn := [], steps := [.prepareEuclideanDensityMatrix],
    outputs := [.densitySetup] }

def replicaConstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .replicaConstruction, kind := .replicaTraceAndContinuation,
    dependsOn := [.euclideanDensityMatrix],
    steps := [.constructIntegerReplicas, .stateReplicaEntropyContinuation,
      .supplyReplicaEntropyCalculation, .deriveDensityMatrixEntropy],
    outputs := [.integerReplicas, .replicaContinuation, .densityEntropy] }

def scalarExampleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scalarExample, kind := .explicitPerturbativeCheck,
    dependsOn := [.replicaConstruction],
    steps := [.stateScalarLocalSetup, .deriveScalarSetup,
      .supplyScalarCalculation, .deriveScalarAgreement],
    outputs := [.scalarAgreement] }

def integerReplicaGeometryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .integerReplicaGeometry, kind := .replicaSymmetryGeometry,
    dependsOn := [.replicaConstruction],
    steps := [.stateReplicaFixedSurfaceLocalSetup,
      .deriveReplicaFixedSurface],
    outputs := [.fixedSurface] }

def minimalSurfaceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .minimalSurfaceCondition,
    kind := .conditionalEinsteinDerivation,
    dependsOn := [.integerReplicaGeometry],
    steps := [.stateContinuationAssumptions,
      .stateNearDefectEinsteinEquations, .supplyEinsteinCalculation,
      .deriveMinimalSurface],
    outputs := [.continuationAssumptions, .minimalSurface] }

def coneAreaRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coneAreaEntropy, kind := .localConeCalculation,
    dependsOn := [.minimalSurfaceCondition],
    steps := [.supplyConeCalculation, .deriveGravityAreaEntropy],
    outputs := [.gravityAreaEntropy] }

def adsCftRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adsCftEntanglement,
    kind := .holographicSubregionTranslation,
    dependsOn := [.coneAreaEntropy],
    steps := [.translateBoundarySubregion,
      .stateAdsCftEntropyBridge, .stateAdsCftOutputLocalData,
      .deriveHolographicEntropy],
    outputs := [.holographicEntropy] }

def reflectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reflectionInterpretation,
    kind := .reflectionSymmetricInterpretation,
    dependsOn := [],
    steps := [.stateReflectionSetup, .stateReflectionBridge,
      .deriveReflectionInterpretation],
    outputs := [.reflectionInterpretation] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .explicitOpenObligations,
    dependsOn := [.adsCftEntanglement],
    steps := [.stateScopeAssessment, .retainQualifiedScope],
    outputs := [.scopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [euclideanDensityMatrixRoute, replicaConstructionRoute,
    scalarExampleRoute, integerReplicaGeometryRoute,
    minimalSurfaceRoute, coneAreaRoute, adsCftRoute,
    reflectionRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Lewkowycz-Maldacena generalized gravitational entropy",
    sources :=
      [originalPaper "889-1893"
        "complete original argument, examples, AdS/CFT application, and scope"],
    claims := claims, steps := steps, mainConclusion := .scopeConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    euclideanDensityMatrixRoute.dependsOn = [] ∧
      replicaConstructionRoute.dependsOn = [.euclideanDensityMatrix] ∧
      scalarExampleRoute.dependsOn = [.replicaConstruction] ∧
      integerReplicaGeometryRoute.dependsOn = [.replicaConstruction] ∧
      minimalSurfaceRoute.dependsOn = [.integerReplicaGeometry] ∧
      coneAreaRoute.dependsOn = [.minimalSurfaceCondition] ∧
      adsCftRoute.dependsOn = [.coneAreaEntropy] ∧
      reflectionRoute.dependsOn = [] ∧
      scopeRoute.dependsOn = [.adsCftEntanglement] := by
  native_decide

theorem early_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .prepareEuclideanDensityMatrix =
        some ([], .densitySetup) ∧
      argument.stepRule? .constructIntegerReplicas =
        some ([], .integerReplicas) ∧
      argument.stepRule? .stateReplicaEntropyContinuation =
        some ([], .replicaContinuation) ∧
      argument.stepRule? .supplyReplicaEntropyCalculation =
        some ([], .replicaEntropyCalculation) ∧
      argument.stepRule? .stateScalarLocalSetup =
        some ([], .scalarLocalSetup) ∧
      argument.stepRule? .supplyScalarCalculation =
        some ([], .scalarCalculation) ∧
      argument.stepRule? .stateReplicaFixedSurfaceLocalSetup =
        some ([], .fixedSurfaceLocalSetup) ∧
      argument.stepRule? .stateContinuationAssumptions =
        some ([], .continuationAssumptions) ∧
      argument.stepRule? .stateNearDefectEinsteinEquations =
        some ([], .einsteinEquations) ∧
      argument.stepRule? .supplyEinsteinCalculation =
        some ([], .einsteinCalculation) := by
  native_decide

theorem late_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .supplyConeCalculation =
        some ([], .coneCalculation) ∧
      argument.stepRule? .translateBoundarySubregion =
        some ([], .adsCftSetup) ∧
      argument.stepRule? .stateAdsCftEntropyBridge =
        some ([], .adsCftBridge) ∧
      argument.stepRule? .stateAdsCftOutputLocalData =
        some ([], .adsCftOutputLocalData) ∧
      argument.stepRule? .stateReflectionSetup =
        some ([], .reflectionSetup) ∧
      argument.stepRule? .stateReflectionBridge =
        some ([], .reflectionBridge) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveDensityMatrixEntropy =
        some ([.densitySetup, .integerReplicas, .replicaContinuation,
          .replicaEntropyCalculation], .densityEntropy) ∧
      argument.stepRule? .deriveScalarSetup =
        some ([.densityEntropy, .scalarLocalSetup], .scalarSetup) ∧
      argument.stepRule? .deriveScalarAgreement =
        some ([.scalarSetup, .scalarCalculation], .scalarAgreement) ∧
      argument.stepRule? .deriveReplicaFixedSurface =
        some ([.integerReplicas, .fixedSurfaceLocalSetup],
          .fixedSurface) ∧
      argument.stepRule? .deriveMinimalSurface =
        some ([.fixedSurface, .continuationAssumptions,
          .einsteinEquations, .einsteinCalculation], .minimalSurface) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveGravityAreaEntropy =
        some ([.continuationAssumptions, .minimalSurface,
          .coneCalculation], .gravityAreaEntropy) ∧
      argument.stepRule? .deriveHolographicEntropy =
        some ([.minimalSurface, .gravityAreaEntropy, .adsCftSetup,
          .adsCftBridge, .adsCftOutputLocalData], .holographicEntropy) ∧
      argument.stepRule? .deriveReflectionInterpretation =
        some ([.reflectionSetup, .reflectionBridge],
          .reflectionInterpretation) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.minimalSurface, .holographicEntropy,
          .scopeAssessment], .scopeConclusion) := by
  native_decide

theorem continuation_retains_controlled_assumption_status :
    argument.ClaimReliesOnJustification
      .continuationAssumptions .controlledApproximation := by
  decide

theorem ads_cft_bridge_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .adsCftBridge .interpretiveInference := by
  decide

theorem scope_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .scopeConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.LewkowyczMaldacena2013
