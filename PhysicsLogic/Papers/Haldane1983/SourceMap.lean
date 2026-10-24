import PhysicsLogic.Logic.Route

/-!
# Haldane 1983 Source Map

This auxiliary module records original-paper provenance, paper order, and
epistemic status.  The physical semantics are in
`PhysicsLogic.Papers.Haldane1983`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1983

open PhysicsLogic.Logic

inductive Atom where
  | openingScope
  | parentFluidState
  | parentExcitationGap
  | gapInterpretationPrinciple
  | establishedGappedFluid
  | sphericalGeometrySetup
  | sphericalKinematicsCalculation
  | sphericalMonopoleFormula
  | homogeneousRotationalStateAndPlanarLimit
  | parentStateSetup
  | parentFluxFillingFormula
  | parentStateCalculation
  | finiteOverlapEvidence
  | hardCoreExactGeneralVariationalState
  | excitationSetup
  | excitationCalculation
  | fractionalChargeCalculation
  | fixedFieldChargeFormula
  | bosonicDefectsAndFractionalCharge
  | sharedFractionalHallChargeInputs
  | sharedHoleChargeAssignment
  | hierarchyParentSetup
  | excitationManifoldCalculation
  | weakExcitationInteraction
  | evenHierarchyExponent
  | hierarchyConstructionCalculation
  | conditionalHierarchyConstruction
  | hierarchyObservableCalculation
  | observedAnomalies
  | oddDenominatorChargeAndHallRelation
  | existenceScopeAssessment
  | openExistenceProblem
deriving DecidableEq, Repr

inductive ClaimId where
  | scope
  | fluid
  | gap
  | gapPrinciple
  | gappedFluid
  | sphereSetup
  | sphereCalculation
  | sphereFormula
  | sphereConclusion
  | parentSetup
  | parentFormula
  | parentCalculation
  | finiteEvidence
  | parentConclusion
  | excitationSetup
  | excitationCalculation
  | chargeCalculation
  | chargeFormula
  | excitationConclusion
  | sharedChargeInputs
  | sharedCharge
  | hierarchyParent
  | manifoldCalculation
  | weakInteraction
  | evenExponent
  | hierarchyCalculation
  | hierarchyConclusion
  | observableCalculation
  | anomalies
  | observableConclusion
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateOpeningScope
  | stateParentFluid
  | assumeParentGap
  | stateGapPrinciple
  | deriveGappedFluid
  | stateSphereSetup
  | supplySphereCalculation
  | retainSphereFormula
  | deriveSphereConclusion
  | stateParentSetup
  | retainParentFormula
  | supplyParentCalculation
  | stateFiniteEvidence
  | deriveParentConclusion
  | stateExcitationSetup
  | supplyExcitationCalculation
  | supplyChargeCalculation
  | retainChargeFormula
  | deriveExcitationConclusion
  | supplySharedChargeInputs
  | establishSharedCharge
  | stateHierarchyParent
  | supplyManifoldCalculation
  | assumeWeakExcitationInteraction
  | supplyEvenExponentCalculation
  | supplyHierarchyCalculation
  | deriveHierarchyConclusion
  | supplyObservableCalculation
  | stateObservedAnomalies
  | deriveObservableConclusion
  | stateExistenceScope
  | retainOpenExistenceProblem
deriving DecidableEq, Repr

inductive RouteId where
  | gappedFluid
  | sphericalGeometry
  | parentState
  | excitationsAndCharge
  | hierarchyConstruction
  | hierarchyObservables
  | existenceScope
deriving DecidableEq, Repr

inductive RouteKind where
  | spectralDefinitionOfIncompressibleFluid
  | sphericalLowestLandauConstruction
  | pairAngularMomentumStateAssessment
  | excitationOperatorAndCounting
  | conditionalBosonicHierarchy
  | continuedFractionChargeAndResistance
  | unresolvedInteractionDependentExistence
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "F. D. M. Haldane, Fractional Quantization of the Hall Effect: A Hierarchy of Incompressible Quantum Fluid States, Physical Review Letters 51 (1983) 605-608"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review Letters p. " ++ toString number ++ ": " ++ description)
      relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .scope .openingScope .setupPremise
      [page 605 "two-dimensional electron gas, perpendicular field, low-temperature quantum Hall regime"],
    paperClaim .fluid .parentFluidState .setupPremise
      [page 605 "a state without gapless excitations is characterized as an incompressible quantum fluid"],
    paperClaim .gap .parentExcitationGap .setupPremise
      [page 607 "the parent Laughlin fluid is explicitly assumed to have a gap in its excitation spectrum"],
    paperClaim .gapPrinciple .gapInterpretationPrinciple .setupPremise
      [page 605 "absence of gapless excitations gives incompressibility and suppresses low-temperature dissipation"],
    paperClaim .gappedFluid .establishedGappedFluid .mainConclusion
      [page 605 "gapped fluid interpretation" .reconstructedStep],

    paperClaim .sphereSetup .sphericalGeometrySetup .setupPremise
      [page 605 "finite particles on a sphere in a radial monopole field with Dirac-quantized flux"],
    paperClaim .sphereCalculation .sphericalKinematicsCalculation .intermediate
      [page 605 "lowest-Landau-level spherical kinematics and rotation generators"
        .reconstructedStep],
    paperClaim .sphereFormula .sphericalMonopoleFormula .intermediate
      [page 605 "radial field B=hbar S/(eR^2), integral 2S Dirac flux, and flux quantum h/e",
       page 606 "l=S+n spectrum, lowest-Landau-level energy, and 2S+1 degeneracy"
         .reconstructedStep,
       page 606 "a consistent six-flux spherical witness has seven lowest-Landau-level states"
         .reconstructedStep],
    paperClaim .sphereConclusion .homogeneousRotationalStateAndPlanarLimit
      .mainConclusion
      [page 606 "the spherical state is homogeneous and rotationally invariant, and the planar droplet is recovered in the limit"],

    paperClaim .parentSetup .parentStateSetup .setupPremise
      [page 606 "odd-m spherical Jastrow state with 2S=m(N-1)",
       page 607 "nu=N/(2S) in the thermodynamic limit gives parent filling nu=1/m"],
    paperClaim .parentFormula .parentFluxFillingFormula .intermediate
      [page 606 "finite spherical parent relation 2S=m(N-1) and finite N/(2S) filling",
       page 607 "thermodynamic nu=N/(2S) limit gives parent filling 1/m"
         .reconstructedStep,
       page 607 "finite N=3 gives 2S=6 and nu=1/2, while thermodynamic nu tends to 1/3"
         .reconstructedStep],
    paperClaim .parentCalculation .parentStateCalculation .intermediate
      [page 606 "pair-angular-momentum decomposition and projection interaction"
        .reconstructedStep],
    paperClaim .finiteEvidence .finiteOverlapEvidence .evidence
      [page 606 "reported planar finite-system overlap is close to but not exactly unity"],
    paperClaim .parentConclusion .hardCoreExactGeneralVariationalState
      .mainConclusion
      [page 606 "exact hard-core ground state, suppressed close approach, but only a variational state for a general interaction"],

    paperClaim .excitationSetup .excitationSetup .setupPremise
      [page 607 "particle and hole excitation operators"],
    paperClaim .excitationCalculation .excitationCalculation .intermediate
      [page 607 "localized excitation states and operator commutators"
        .reconstructedStep],
    paperClaim .chargeCalculation .fractionalChargeCalculation .intermediate
      [page 607 "fixed-field electron addition and excitation degeneracy give charges plus or minus e/m"
        .reconstructedStep],
    paperClaim .chargeFormula .fixedFieldChargeFormula .intermediate
      [page 607 "hole and particle operators shift 2S by plus or minus one and angular momentum by minus or plus N hbar/2",
       page 607 "fixed-field electron addition produces m holes, N+1 degeneracy, and charges plus or minus e/m"
         .reconstructedStep,
       page 607 "one fixed-field electron produces m=3 holes of charge e/3 and N+1=4 states"
         .reconstructedStep],
    paperClaim .excitationConclusion .bosonicDefectsAndFractionalCharge
      .mainConclusion
      [page 607 "like excitations are symmetric while particle-hole operators do not commute, and the defects carry fractional charge"],
    paperClaim .sharedChargeInputs .sharedFractionalHallChargeInputs
      .intermediate
      [page 606 "parent filling nu=1/m from the spherical state"
        .reconstructedStep,
       page 607 "fixed-field counting, selected hole sector, and positive electron-charge convention"
        .reconstructedStep],
    paperClaim .sharedCharge .sharedHoleChargeAssignment .mainConclusion
      [page 607 "the selected hole occupies the calculated fractional-charge sector"
        .reconstructedStep],

    paperClaim .hierarchyParent .hierarchyParentSetup .setupPremise
      [page 607 "accepted parent approximation and bound particle-hole lowest excitations; the gap is retained by the earlier gapped-fluid route"],
    paperClaim .manifoldCalculation .excitationManifoldCalculation .intermediate
      [page 607 "field shift produces a pure particle or pure hole low-energy manifold separated by a gap"
        .reconstructedStep],
    paperClaim .weakInteraction .weakExcitationInteraction .setupPremise
      [page 607 "excitation interaction energy is assumed small compared with the parent gap"],
    paperClaim .evenExponent .evenHierarchyExponent .intermediate
      [page 607 "the excitation fluid uses an even exponent because the like excitations are bosonic"],
    paperClaim .hierarchyCalculation .hierarchyConstructionCalculation
      .intermediate
      [page 607 "recursive hierarchy equations for excitation fluids"
        .reconstructedStep,
       page 607 "m=3, p=2, N=6 gives parent flux 15 and child fluxes 19 and 11"
        .reconstructedStep],
    paperClaim .hierarchyConclusion .conditionalHierarchyConstruction
      .mainConclusion
      [page 607 "a child fluid requires its parent and can be iterated only if the child has a sufficiently strong gap"],

    paperClaim .observableCalculation .hierarchyObservableCalculation
      .intermediate
      [page 607 "continued-fraction filling, denominator charge, and Hall-resistance calculation"
        .reconstructedStep,
       page 607 "[3,+2]=2/7 and [3,-2]=2/5"
        .reconstructedStep,
       page 607 "child charges e/7 and e/5 and Hall resistances 7h/(2e^2) and 5h/(2e^2)"
        .reconstructedStep],
    paperClaim .anomalies .observedAnomalies .evidence
      [page 605 "the observed fractions are organized by the m=1 and m=3 hierarchies"],
    paperClaim .observableConclusion .oddDenominatorChargeAndHallRelation
      .mainConclusion
      [page 607 "odd-denominator fillings, e/Q excitation charge, and the charge-resistance relation"],

    paperClaim .scopeAssessment .existenceScopeAssessment .setupPremise
      [page 607 "no direct scheme yet decides whether a candidate fluid exists for a given interaction; finite-size gap scaling is proposed"],
    paperClaim .scopeConclusion .openExistenceProblem .mainConclusion
      [page 607 "the hierarchy construction retains the interaction-dependent existence problem",
       page 607 "all printed hierarchy formulas remain compatible with zero child gap"
         .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateOpeningScope, premises := [], conclusion := .scope,
      inference := .introduce, justification := .paperDerivation },
    { id := .stateParentFluid, premises := [], conclusion := .fluid,
      inference := .introduce, justification := .paperDerivation },
    { id := .assumeParentGap, premises := [], conclusion := .gap,
      inference := .introduce, justification := .authorExpectation },
    { id := .stateGapPrinciple, premises := [], conclusion := .gapPrinciple,
      inference := .introduce, justification := .paperDerivation },
    { id := .deriveGappedFluid,
      premises := [.fluid, .gap, .gapPrinciple],
      conclusion := .gappedFluid, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSphereSetup, premises := [], conclusion := .sphereSetup,
      inference := .introduce, justification := .paperDerivation },
    { id := .supplySphereCalculation, premises := [],
      conclusion := .sphereCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainSphereFormula,
      premises := [.sphereSetup, .sphereCalculation],
      conclusion := .sphereFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSphereConclusion,
      premises := [.sphereSetup, .sphereCalculation],
      conclusion := .sphereConclusion, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateParentSetup, premises := [],
      conclusion := .parentSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .retainParentFormula, premises := [.parentSetup],
      conclusion := .parentFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyParentCalculation,
      premises := [],
      conclusion := .parentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateFiniteEvidence, premises := [], conclusion := .finiteEvidence,
      inference := .evidentialSupport, justification := .importedResult },
    { id := .deriveParentConclusion,
      premises := [.sphereConclusion, .parentSetup, .parentCalculation,
        .finiteEvidence],
      conclusion := .parentConclusion, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateExcitationSetup, premises := [],
      conclusion := .excitationSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyExcitationCalculation,
      premises := [],
      conclusion := .excitationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyChargeCalculation,
      premises := [],
      conclusion := .chargeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainChargeFormula,
      premises := [.parentConclusion, .excitationSetup, .chargeCalculation],
      conclusion := .chargeFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveExcitationConclusion,
      premises := [.parentConclusion, .excitationSetup,
        .excitationCalculation, .chargeCalculation],
      conclusion := .excitationConclusion,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplySharedChargeInputs, premises := [],
      conclusion := .sharedChargeInputs, inference := .computation,
      justification := .paperDerivation },
    { id := .establishSharedCharge,
      premises := [.excitationConclusion, .sharedChargeInputs],
      conclusion := .sharedCharge, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHierarchyParent, premises := [],
      conclusion := .hierarchyParent, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyManifoldCalculation,
      premises := [],
      conclusion := .manifoldCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .assumeWeakExcitationInteraction, premises := [],
      conclusion := .weakInteraction, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyEvenExponentCalculation, premises := [],
      conclusion := .evenExponent, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyHierarchyCalculation,
      premises := [],
      conclusion := .hierarchyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHierarchyConclusion,
      premises := [.gappedFluid, .excitationConclusion, .hierarchyParent,
        .manifoldCalculation, .weakInteraction, .evenExponent,
        .hierarchyCalculation],
      conclusion := .hierarchyConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyObservableCalculation,
      premises := [],
      conclusion := .observableCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateObservedAnomalies, premises := [], conclusion := .anomalies,
      inference := .evidentialSupport, justification := .importedResult },
    { id := .deriveObservableConclusion,
      premises := [.hierarchyConclusion, .observableCalculation, .anomalies],
      conclusion := .observableConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateExistenceScope, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainOpenExistenceProblem, premises := [.scopeAssessment],
      conclusion := .scopeConclusion, inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateOpeningScope => [page 605 "state the physical Hall regime"]
  | .stateParentFluid => [page 605 "state the candidate fluid"]
  | .assumeParentGap => [page 607 "assume a parent excitation gap"]
  | .stateGapPrinciple => [page 605 "state the gapped-fluid interpretation"]
  | .deriveGappedFluid => [page 605 "classify the parent as an incompressible low-loss fluid" .reconstructedStep]
  | .stateSphereSetup => [page 605 "introduce the spherical monopole geometry"]
  | .supplySphereCalculation => [page 605 "perform the lowest-Landau-level spherical calculation" .reconstructedStep]
  | .retainSphereFormula =>
      [page 605 "retain the radial-field and Dirac-flux formulas" .reconstructedStep,
       page 606 "retain the lowest-Landau-level spectrum and degeneracy" .reconstructedStep]
  | .deriveSphereConclusion => [page 606 "obtain homogeneity, rotational invariance, and the planar limit" .reconstructedStep]
  | .stateParentSetup => [page 606 "state the odd-m spherical Jastrow state"]
  | .retainParentFormula =>
      [page 606 "retain the finite 2S=m(N-1) and N/(2S) relations" .reconstructedStep,
       page 607 "retain the thermodynamic parent filling 1/m" .reconstructedStep]
  | .supplyParentCalculation => [page 606 "analyze pair angular momenta and the projection interaction" .reconstructedStep]
  | .stateFiniteEvidence => [page 606 "retain the quoted nonunit finite overlap"]
  | .deriveParentConclusion => [page 606 "separate hard-core exactness from general variational status" .reconstructedStep]
  | .stateExcitationSetup => [page 607 "introduce particle and hole operators"]
  | .supplyExcitationCalculation => [page 607 "calculate localization, symmetry, and commutators" .reconstructedStep]
  | .supplyChargeCalculation => [page 607 "compare fixed-field electron addition and degeneracy" .reconstructedStep]
  | .retainChargeFormula =>
      [page 607 "retain operator shifts, fixed-field hole count, degeneracy, and fractional charges" .reconstructedStep]
  | .deriveExcitationConclusion => [page 607 "derive defect statistics and fractional charge" .reconstructedStep]
  | .supplySharedChargeInputs => [page 606 "retain parent filling, selected hole admissibility, and charge-sector side conditions" .reconstructedStep]
  | .establishSharedCharge => [page 607 "interpret the calculated hole charge" .reconstructedStep]
  | .stateHierarchyParent => [page 607 "state the parent-fluid assumptions"]
  | .supplyManifoldCalculation => [page 607 "construct the pure particle or hole manifold" .reconstructedStep]
  | .assumeWeakExcitationInteraction => [page 607 "assume excitation interactions are small relative to the gap"]
  | .supplyEvenExponentCalculation =>
      [page 607 "use even p for bosonic excitation fluids"]
  | .supplyHierarchyCalculation => [page 607 "derive the hierarchy recursion" .reconstructedStep]
  | .deriveHierarchyConclusion => [page 607 "retain parent dependence and the child-gap condition" .reconstructedStep]
  | .supplyObservableCalculation => [page 607 "calculate filling, charge, and Hall relation" .reconstructedStep]
  | .stateObservedAnomalies => [page 605 "list the observed fractions organized by the hierarchies"]
  | .deriveObservableConclusion => [page 607 "combine hierarchy calculation with observed fractions" .reconstructedStep]
  | .stateExistenceScope => [page 607 "state the missing direct existence criterion and proposed numerical program"]
  | .retainOpenExistenceProblem => [page 607 "preserve the open interaction-dependent existence question"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def gappedFluidRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gappedFluid, kind := .spectralDefinitionOfIncompressibleFluid,
    dependsOn := [],
    steps := [.stateOpeningScope, .stateParentFluid, .assumeParentGap,
      .stateGapPrinciple, .deriveGappedFluid],
    outputs := [.gappedFluid] }

def sphereRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sphericalGeometry, kind := .sphericalLowestLandauConstruction,
    dependsOn := [],
    steps := [.stateSphereSetup, .supplySphereCalculation,
      .retainSphereFormula, .deriveSphereConclusion],
    outputs := [.sphereFormula, .sphereConclusion] }

def parentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parentState, kind := .pairAngularMomentumStateAssessment,
    dependsOn := [.sphericalGeometry],
    steps := [.stateParentSetup, .retainParentFormula, .supplyParentCalculation,
      .stateFiniteEvidence, .deriveParentConclusion],
    outputs := [.parentFormula, .parentConclusion] }

def excitationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .excitationsAndCharge, kind := .excitationOperatorAndCounting,
    dependsOn := [.parentState],
    steps := [.stateExcitationSetup, .supplyExcitationCalculation,
      .supplyChargeCalculation, .retainChargeFormula,
      .deriveExcitationConclusion,
      .supplySharedChargeInputs, .establishSharedCharge],
    outputs := [.chargeFormula, .excitationConclusion, .sharedCharge] }

def hierarchyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hierarchyConstruction, kind := .conditionalBosonicHierarchy,
    dependsOn := [.gappedFluid, .excitationsAndCharge],
    steps := [.stateHierarchyParent, .supplyManifoldCalculation,
      .assumeWeakExcitationInteraction, .supplyEvenExponentCalculation,
      .supplyHierarchyCalculation, .deriveHierarchyConclusion],
    outputs := [.hierarchyConclusion] }

def observableRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hierarchyObservables,
    kind := .continuedFractionChargeAndResistance,
    dependsOn := [.hierarchyConstruction],
    steps := [.supplyObservableCalculation, .stateObservedAnomalies,
      .deriveObservableConclusion],
    outputs := [.observableConclusion] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .existenceScope,
    kind := .unresolvedInteractionDependentExistence,
    dependsOn := [],
    steps := [.stateExistenceScope, .retainOpenExistenceProblem],
    outputs := [.scopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [gappedFluidRoute, sphereRoute, parentRoute, excitationRoute,
    hierarchyRoute, observableRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Haldane's 1983 hierarchy of incompressible Hall fluids",
    sources := [originalPaper "complete Letter, pp. 605-608" .directStatement],
    claims := claims, steps := steps,
    mainConclusion := .observableConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    gappedFluidRoute.dependsOn = [] ∧
      sphereRoute.dependsOn = [] ∧
      parentRoute.dependsOn = [.sphericalGeometry] ∧
      excitationRoute.dependsOn = [.parentState] ∧
      hierarchyRoute.dependsOn = [.gappedFluid, .excitationsAndCharge] ∧
      observableRoute.dependsOn = [.hierarchyConstruction] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateParentSetup =
        some ([], .parentSetup) ∧
      argument.stepRule? .stateExcitationSetup =
        some ([], .excitationSetup) ∧
      argument.stepRule? .stateHierarchyParent =
        some ([], .hierarchyParent) := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySphereCalculation =
        some ([], .sphereCalculation) ∧
      argument.stepRule? .supplyParentCalculation =
        some ([], .parentCalculation) ∧
      argument.stepRule? .supplyExcitationCalculation =
        some ([], .excitationCalculation) ∧
      argument.stepRule? .supplyChargeCalculation =
        some ([], .chargeCalculation) ∧
      argument.stepRule? .supplyManifoldCalculation =
        some ([], .manifoldCalculation) ∧
      argument.stepRule? .supplyEvenExponentCalculation =
        some ([], .evenExponent) ∧
      argument.stepRule? .supplyHierarchyCalculation =
        some ([], .hierarchyCalculation) ∧
      argument.stepRule? .supplyObservableCalculation =
        some ([], .observableCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGappedFluid =
        some ([.fluid, .gap, .gapPrinciple], .gappedFluid) ∧
      argument.stepRule? .deriveSphereConclusion =
        some ([.sphereSetup, .sphereCalculation], .sphereConclusion) ∧
      argument.stepRule? .retainSphereFormula =
        some ([.sphereSetup, .sphereCalculation], .sphereFormula) ∧
      argument.stepRule? .retainParentFormula =
        some ([.parentSetup], .parentFormula) ∧
      argument.stepRule? .deriveParentConclusion =
        some
          ([.sphereConclusion, .parentSetup, .parentCalculation,
            .finiteEvidence],
            .parentConclusion) ∧
      argument.stepRule? .deriveExcitationConclusion =
        some
          ([.parentConclusion, .excitationSetup,
            .excitationCalculation, .chargeCalculation],
            .excitationConclusion) ∧
      argument.stepRule? .retainChargeFormula =
        some
          ([.parentConclusion, .excitationSetup, .chargeCalculation],
            .chargeFormula) ∧
      argument.stepRule? .establishSharedCharge =
        some
          ([.excitationConclusion, .sharedChargeInputs],
            .sharedCharge) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveHierarchyConclusion =
        some
          ([.gappedFluid, .excitationConclusion, .hierarchyParent,
            .manifoldCalculation, .weakInteraction, .evenExponent,
            .hierarchyCalculation],
            .hierarchyConclusion) ∧
      argument.stepRule? .deriveObservableConclusion =
        some
          ([.hierarchyConclusion, .observableCalculation, .anomalies],
            .observableConclusion) ∧
      argument.stepRule? .retainOpenExistenceProblem =
        some ([.scopeAssessment], .scopeConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .parentConclusion .deriveSphereConclusion ∧
      argument.ClaimReliesOnStep
        .excitationConclusion .deriveParentConclusion ∧
      argument.ClaimReliesOnStep
        .sharedCharge .deriveParentConclusion ∧
      argument.ClaimReliesOnStep
        .hierarchyConclusion .deriveGappedFluid ∧
      argument.ClaimReliesOnStep
        .hierarchyConclusion .deriveExcitationConclusion ∧
      argument.ClaimReliesOnStep
        .observableConclusion .deriveHierarchyConclusion := by
  native_decide

theorem shared_charge_retains_explicit_counting_inputs :
    argument.ClaimReliesOnStep
      .sharedCharge .supplySharedChargeInputs := by
  native_decide

theorem parent_gap_retains_author_assumption_status :
    argument.ClaimReliesOnJustification .gap .authorExpectation := by decide

theorem weak_excitation_interaction_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .weakInteraction .controlledApproximation := by decide

theorem existence_question_retains_open_problem_status :
    argument.ClaimReliesOnJustification
      .scopeConclusion .openObligation := by decide

end PhysicsLogic.Papers.Haldane1983
