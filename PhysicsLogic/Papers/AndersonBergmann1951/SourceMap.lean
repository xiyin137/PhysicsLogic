import PhysicsLogic.Logic.Route

/-!
# Anderson-Bergmann 1951 Source Map

This auxiliary module records the provenance and order of the original
paper's argument. The physical semantics and checked deductions remain in
`PhysicsLogic.Papers.AndersonBergmann1951`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonBergmann1951

open PhysicsLogic.Logic

inductive Atom where
  | variationalSetup
  | identityHamiltonianCalculation
  | identityHamiltonianResult
  | generatorSetup
  | generatorCalculation
  | generatorResult
  | noncontradictionAssessment
  | consistencySetup
  | consistencyCalculation
  | consistencyResult
  | electromagneticSetup
  | electromagneticCalculation
  | electromagneticResult
  | coordinateSetup
  | coordinateCalculation
  | coordinateResult
  | initialValueSetup
  | initialValueCalculation
  | initialValueResult
  | quantizationDeferred
deriving DecidableEq, Repr

inductive ClaimId where
  | variationalSetup
  | identityCalculation
  | identityResult
  | generatorSetup
  | generatorCalculation
  | generatorResult
  | noncontradictionAssessment
  | consistencySetup
  | consistencyCalculation
  | consistencyResult
  | electromagneticSetup
  | electromagneticCalculation
  | electromagneticResult
  | coordinateSetup
  | coordinateCalculation
  | coordinateResult
  | initialSetup
  | initialCalculation
  | initialResult
  | quantizationScope
deriving DecidableEq, Repr

inductive StepId where
  | stateVariationalSetup
  | supplyIdentityCalculation
  | deriveIdentityResult
  | assembleGeneratorSetup
  | supplyGeneratorCalculation
  | deriveGeneratorResult
  | stateNoncontradictionAssessment
  | assembleConsistencySetup
  | supplyConsistencyCalculation
  | deriveConsistencyResult
  | stateElectromagneticSetup
  | supplyElectromagneticCalculation
  | deriveElectromagneticResult
  | stateCoordinateSetup
  | supplyCoordinateCalculation
  | deriveCoordinateResult
  | stateInitialSetup
  | supplyInitialCalculation
  | deriveInitialResult
  | stateQuantizationScope
deriving DecidableEq, Repr

inductive RouteId where
  | identityHamiltonian
  | canonicalGenerators
  | consistencyCompletion
  | electromagneticApplication
  | coordinateApplication
  | initialValueConclusion
  | quantizationScope
deriving DecidableEq, Repr

inductive RouteKind where
  | invariantVariationalIdentities
  | canonicalGeneratorFunctionGroup
  | preservationCompletion
  | gaugeInvariantSpecialization
  | coordinateInvariantSpecialization
  | qualifiedInitialValueConclusion
  | singularRegionQuantizationScope
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. L. Anderson and P. G. Bergmann, Constraints in Covariant Field Theories, Physical Review 83, 1018-1025 (1951)"
    locator := locator
    relation := relation }

def source
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper (locator ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .variationalSetup .variationalSetup .setupPremise
      [source "pp. 1018-1020, §§I-II"
        "variational field theory invariant under arbitrary-function transformations"],
    paperClaim .identityCalculation .identityHamiltonianCalculation
      .intermediate
      [source "pp. 1020-1021, eqs. (3.1)-(4.9)"
        "generalized identities, singular Legendre matrix, primary constraints, and Hamiltonian construction"
        .reconstructedStep],
    paperClaim .identityResult .identityHamiltonianResult .mainConclusion
      [source "pp. 1019-1021"
        "invariance identities imply primary constraints and a constraint-linear Hamiltonian"],

    paperClaim .generatorSetup .generatorSetup .setupPremise
      [source "pp. 1021-1022, §V"
        "identify invariant Lagrangian transformations with canonical transformations"],
    paperClaim .generatorCalculation .generatorCalculation .intermediate
      [source "p. 1022, eqs. (5.4)-(5.6)"
        "calculate the commutator and Poisson bracket of two invariant canonical generators"
        .reconstructedStep,
       source "pp. 1022-1023, eqs. (5.7)-(5.13)"
        "separately calculate the brackets of the generator coefficients with the Hamiltonian"
        .reconstructedStep],
    paperClaim .generatorResult .generatorResult .mainConclusion
      [source "p. 1022, after eq. (5.6)"
        "Poisson brackets of invariant canonical generators are again invariant canonical generators, hence form a function group",
       source "p. 1023, eq. (5.13)"
        "the generator coefficients together with the Hamiltonian form a function group"],

    paperClaim .noncontradictionAssessment
      .noncontradictionAssessment .setupPremise
      [source "p. 1023, after eq. (5.13)"
        "select the noncontradictory preservation branch before iterating the constraint family"
        .reconstructedStep],
    paperClaim .consistencySetup .consistencySetup .setupPremise
      [source "pp. 1019 and 1023"
        "select the canonical Hamiltonian evolution and primary family, require preservation, and exclude contradiction"],
    paperClaim .consistencyCalculation .consistencyCalculation .intermediate
      [source "p. 1023, after eq. (5.13)"
        "iterate preservation under the selected Hamiltonian until the completed constraint family produces no new constraints"
        .reconstructedStep],
    paperClaim .consistencyResult .consistencyResult .mainConclusion
      [source "abstract and p. 1023"
        "the selected completed family includes all primaries, remains preserved under the same Hamiltonian, is finite, and forms a function group"],

    paperClaim .electromagneticSetup .electromagneticSetup .setupPremise
      [source "pp. 1023-1024, §VI"
        "specialize the general transformation law to gauge-invariant electrodynamics"],
    paperClaim .electromagneticCalculation .electromagneticCalculation
      .intermediate
      [source "pp. 1023-1024, eqs. (6.1)-(6.9)"
        "retain the pointwise momentum relation (6.6), identify the primary and secondary constraint surfaces, construct the generator (6.8), and calculate the bracket chain (6.9)"
        .reconstructedStep],
    paperClaim .electromagneticResult .electromagneticResult .mainConclusion
      [source "abstract and p. 1024"
        "one primary plus one secondary electromagnetic constraint close with the Hamiltonian while retaining equations (6.6)-(6.9)"],

    paperClaim .coordinateSetup .coordinateSetup .setupPremise
      [source "pp. 1024-1025, §VII"
        "specialize to four arbitrary coordinate descriptors and a quadratic Lagrangian"],
    paperClaim .coordinateCalculation .coordinateCalculation .intermediate
      [source "pp. 1024-1025, eqs. (7.1)-(7.7)"
        "retain the pointwise degeneracy and primary surfaces, construct the primary-proportional velocity-dependent generator, define the secondary surfaces, and calculate the closing bracket pattern"
        .reconstructedStep],
    paperClaim .coordinateResult .coordinateResult .mainConclusion
      [source "abstract and p. 1025"
        "four distinct primary plus four distinct secondary coordinate constraints form a function group while retaining the section-VII canonical package"],

    paperClaim .initialSetup .initialValueSetup .setupPremise
      [source "p. 1025, §VIII"
        "specify all constraints on one hypersurface and choose a Hamiltonian for spacetime"],
    paperClaim .initialCalculation .initialValueCalculation .intermediate
      [source "p. 1025, §VIII"
        "interpret completed preservation as an initial-value statement"
        .reconstructedStep],
    paperClaim .initialResult .initialValueResult .mainConclusion
      [source "p. 1025, §VIII"
        "canonical evolution is unique for the chosen Hamiltonian and coordinate changes alter the future Hamiltonian"],
    paperClaim .quantizationScope .quantizationDeferred .intermediate
      [source "p. 1025, §VIII"
        "quantization awaits a proper formulation of singular regions"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateVariationalSetup, premises := [],
      conclusion := .variationalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyIdentityCalculation,
      premises := [],
      conclusion := .identityCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveIdentityResult,
      premises := [.variationalSetup, .identityCalculation],
      conclusion := .identityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleGeneratorSetup,
      premises := [.variationalSetup, .identityResult],
      conclusion := .generatorSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyGeneratorCalculation,
      premises := [],
      conclusion := .generatorCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveGeneratorResult,
      premises := [.generatorSetup, .generatorCalculation],
      conclusion := .generatorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNoncontradictionAssessment, premises := [],
      conclusion := .noncontradictionAssessment, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleConsistencySetup,
      premises := [.identityResult, .generatorResult,
        .noncontradictionAssessment],
      conclusion := .consistencySetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyConsistencyCalculation,
      premises := [],
      conclusion := .consistencyCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveConsistencyResult,
      premises := [.consistencySetup, .consistencyCalculation],
      conclusion := .consistencyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateElectromagneticSetup,
      premises := [],
      conclusion := .electromagneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyElectromagneticCalculation,
      premises := [],
      conclusion := .electromagneticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveElectromagneticResult,
      premises := [.electromagneticSetup, .electromagneticCalculation],
      conclusion := .electromagneticResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCoordinateSetup,
      premises := [],
      conclusion := .coordinateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCoordinateCalculation,
      premises := [],
      conclusion := .coordinateCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCoordinateResult,
      premises := [.coordinateSetup, .coordinateCalculation],
      conclusion := .coordinateResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInitialSetup,
      premises := [],
      conclusion := .initialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyInitialCalculation,
      premises := [],
      conclusion := .initialCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveInitialResult,
      premises := [.initialSetup, .consistencyResult,
        .initialCalculation],
      conclusion := .initialResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateQuantizationScope, premises := [],
      conclusion := .quantizationScope, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateVariationalSetup =>
      [source "pp. 1018-1020" "state invariance and variational assumptions"]
  | .supplyIdentityCalculation =>
      [source "pp. 1020-1021" "derive equations (3.3)-(4.9)"
        .reconstructedStep]
  | .deriveIdentityResult =>
      [source "pp. 1019-1021" "identify primary constraints and Hamiltonian"]
  | .assembleGeneratorSetup =>
      [source "pp. 1021-1022"
        "reuse the invariant descriptor group and constructed Hamiltonian/primary output for canonical generators"]
  | .supplyGeneratorCalculation =>
      [source "pp. 1022-1023" "calculate equations (5.4)-(5.13)"
        .reconstructedStep]
  | .deriveGeneratorResult =>
      [source "p. 1023" "infer generator and Hamiltonian function-group closure"]
  | .stateNoncontradictionAssessment =>
      [source "p. 1023, after eq. (5.13)"
        "retain the noncontradictory preservation branch"
        .reconstructedStep]
  | .assembleConsistencySetup =>
      [source "pp. 1019 and 1023"
        "assemble canonical evolution, the primary family, generator closure, and the noncontradictory branch"]
  | .supplyConsistencyCalculation =>
      [source "p. 1023"
        "iterate preservation to select the completed constraint family"
        .reconstructedStep]
  | .deriveConsistencyResult =>
      [source "abstract and p. 1023"
        "state primary inclusion and preservation of the selected finite completion"]
  | .stateElectromagneticSetup =>
      [source "p. 1023, §VI" "specialize to electromagnetic gauge invariance"]
  | .supplyElectromagneticCalculation =>
      [source "pp. 1023-1024"
        "calculate and retain equations (6.6)-(6.9) before counting the electromagnetic constraints"
        .reconstructedStep]
  | .deriveElectromagneticResult =>
      [source "p. 1024"
        "obtain two electromagnetic constraints together with the canonical formulas used to identify them"]
  | .stateCoordinateSetup =>
      [source "p. 1024, §VII" "specialize to coordinate invariance"]
  | .supplyCoordinateCalculation =>
      [source "pp. 1024-1025"
        "calculate and retain the section-VII canonical package from equations (7.1)-(7.7)"
        .reconstructedStep]
  | .deriveCoordinateResult =>
      [source "p. 1025"
        "obtain eight distinct coordinate constraints together with the canonical formulas used to identify them"]
  | .stateInitialSetup =>
      [source "p. 1025, §VIII" "state complete initial data and Hamiltonian"]
  | .supplyInitialCalculation =>
      [source "p. 1025, §VIII" "transfer preservation to the initial-value claim"
        .reconstructedStep]
  | .deriveInitialResult =>
      [source "p. 1025, §VIII" "derive uniqueness and Hamiltonian-change interpretation"]
  | .stateQuantizationScope =>
      [source "p. 1025, §VIII" "retain singular-region quantization caveat"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def identityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .identityHamiltonian, kind := .invariantVariationalIdentities,
    dependsOn := [],
    steps := [.stateVariationalSetup, .supplyIdentityCalculation,
      .deriveIdentityResult],
    outputs := [.variationalSetup, .identityResult] }

def generatorRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalGenerators, kind := .canonicalGeneratorFunctionGroup,
    dependsOn := [.identityHamiltonian],
    steps := [.assembleGeneratorSetup, .supplyGeneratorCalculation,
      .deriveGeneratorResult],
    outputs := [.generatorResult] }

def consistencyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .consistencyCompletion, kind := .preservationCompletion,
    dependsOn := [.identityHamiltonian, .canonicalGenerators],
    steps := [.stateNoncontradictionAssessment,
      .assembleConsistencySetup, .supplyConsistencyCalculation,
      .deriveConsistencyResult],
    outputs := [.consistencyResult] }

def electromagneticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electromagneticApplication,
    kind := .gaugeInvariantSpecialization,
    dependsOn := [],
    steps := [.stateElectromagneticSetup,
      .supplyElectromagneticCalculation,
      .deriveElectromagneticResult],
    outputs := [.electromagneticResult] }

def coordinateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coordinateApplication,
    kind := .coordinateInvariantSpecialization,
    dependsOn := [],
    steps := [.stateCoordinateSetup, .supplyCoordinateCalculation,
      .deriveCoordinateResult],
    outputs := [.coordinateResult] }

def initialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .initialValueConclusion,
    kind := .qualifiedInitialValueConclusion,
    dependsOn := [.consistencyCompletion],
    steps := [.stateInitialSetup, .supplyInitialCalculation,
      .deriveInitialResult],
    outputs := [.initialResult] }

def quantizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantizationScope,
    kind := .singularRegionQuantizationScope,
    dependsOn := [],
    steps := [.stateQuantizationScope],
    outputs := [.quantizationScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [identityRoute, generatorRoute, consistencyRoute,
    electromagneticRoute, coordinateRoute, initialRoute,
    quantizationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Anderson-Bergmann constraints in covariant field theories (1951)"
    sources :=
      [originalPaper "complete original article, pp. 1018-1025"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .initialResult }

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
    identityRoute.dependsOn = [] ∧
      generatorRoute.dependsOn = [.identityHamiltonian] ∧
      consistencyRoute.dependsOn =
        [.identityHamiltonian, .canonicalGenerators] ∧
      electromagneticRoute.dependsOn = [] ∧
      coordinateRoute.dependsOn = [] ∧
      initialRoute.dependsOn = [.consistencyCompletion] ∧
      quantizationRoute.dependsOn = [] := by
  native_decide

theorem source_contracts_are_premise_free :
    argument.stepRule? .stateVariationalSetup =
        some ([], .variationalSetup) /\
      argument.stepRule? .supplyIdentityCalculation =
        some ([], .identityCalculation) /\
      argument.stepRule? .supplyGeneratorCalculation =
        some ([], .generatorCalculation) /\
      argument.stepRule? .stateNoncontradictionAssessment =
        some ([], .noncontradictionAssessment) /\
      argument.stepRule? .supplyConsistencyCalculation =
        some ([], .consistencyCalculation) /\
      argument.stepRule? .stateElectromagneticSetup =
        some ([], .electromagneticSetup) /\
      argument.stepRule? .supplyElectromagneticCalculation =
        some ([], .electromagneticCalculation) /\
      argument.stepRule? .stateCoordinateSetup =
        some ([], .coordinateSetup) /\
      argument.stepRule? .supplyCoordinateCalculation =
        some ([], .coordinateCalculation) /\
      argument.stepRule? .stateInitialSetup =
        some ([], .initialSetup) /\
      argument.stepRule? .supplyInitialCalculation =
        some ([], .initialCalculation) /\
      argument.stepRule? .stateQuantizationScope =
        some ([], .quantizationScope) := by
  native_decide

theorem assembly_and_result_steps_apply_exact_predecessors :
    argument.stepRule? .deriveIdentityResult =
        some ([.variationalSetup, .identityCalculation],
          .identityResult) /\
      argument.stepRule? .assembleGeneratorSetup =
        some ([.variationalSetup, .identityResult],
          .generatorSetup) /\
      argument.stepRule? .deriveGeneratorResult =
        some ([.generatorSetup, .generatorCalculation],
          .generatorResult) /\
      argument.stepRule? .assembleConsistencySetup =
        some ([.identityResult, .generatorResult,
          .noncontradictionAssessment], .consistencySetup) /\
      argument.stepRule? .deriveConsistencyResult =
        some ([.consistencySetup, .consistencyCalculation],
          .consistencyResult) /\
      argument.stepRule? .deriveElectromagneticResult =
        some ([.electromagneticSetup, .electromagneticCalculation],
          .electromagneticResult) /\
      argument.stepRule? .deriveCoordinateResult =
        some ([.coordinateSetup, .coordinateCalculation],
          .coordinateResult) /\
      argument.stepRule? .deriveInitialResult =
        some ([.initialSetup, .consistencyResult,
          .initialCalculation], .initialResult) := by
  native_decide

theorem application_routes_are_independent_local_calculations :
    electromagneticRoute.dependsOn = [] /\
      coordinateRoute.dependsOn = [] := by
  constructor <;> rfl

theorem quantization_scope_route_is_independent :
    quantizationRoute.dependsOn = [] := by
  rfl

theorem identity_route_retains_deferred_variational_calculation :
    argument.ClaimReliesOnJustification
      .identityResult .deferredCalculation := by
  decide

theorem generator_route_retains_deferred_poisson_calculation :
    argument.ClaimReliesOnJustification
      .generatorResult .deferredCalculation := by
  decide

theorem consistency_route_retains_deferred_completion_calculation :
    argument.ClaimReliesOnJustification
      .consistencyResult .deferredCalculation := by
  decide

theorem quantization_scope_route_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .quantizationScope .openObligation := by
  decide

end PhysicsLogic.Papers.AndersonBergmann1951
