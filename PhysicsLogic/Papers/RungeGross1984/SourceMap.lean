import PhysicsLogic.Logic.Route

/-!
# Runge-Gross 1984 Source Map

This auxiliary module records primary-source provenance and paper order for
the proposition-valued formalization in
`PhysicsLogic.Papers.RungeGross1984`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RungeGross1984

open PhysicsLogic.Logic

inductive Atom where
  | potentialDomainSetup
  | gaugeEquivalenceCalculation
  | taylorCurrentCalculation
  | continuityDensityCalculation
  | boundaryReductioCalculation
  | equationSixDensitySeparationFormula
  | densityFunctionalConsequences
  | gaugeQualifiedDetermination
  | hydrodynamicSetup
  | hydrodynamicCalculation
  | densityHydrodynamics
  | densityActionSetup
  | densityActionCalculation
  | noActionMinimum
  | stationaryDensityAction
  | effectiveOrbitalSetup
  | effectiveOrbitalCalculation
  | timeDependentKohnSham
  | exactSchemeComparisonCalculation
  | exactSchemeEquivalence
  | groundStateExtensionSetup
  | groundStateExtensionCalculation
  | groundStateExtension
  | representableDomainOnly
  | domainSizeOpen
  | fixedInitialStateScope
  | interactionDependence
  | practicalFunctionalsOpen
  | qualifiedScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | potentialSetup
  | gaugeCalculation
  | taylorCalculation
  | continuityCalculation
  | boundaryCalculation
  | equationSixFormula
  | functionalConsequences
  | determinationResult
  | hydroSetup
  | hydroCalculation
  | hydroResult
  | actionSetup
  | actionCalculation
  | noMinimum
  | actionResult
  | orbitalSetup
  | orbitalCalculation
  | orbitalResult
  | schemeComparisonCalculation
  | schemeEquivalence
  | groundStateExtensionSetup
  | groundStateExtensionCalculation
  | stationaryLimit
  | representableOnly
  | openDomain
  | fixedInitialScope
  | interactionScope
  | practicalOpen
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePotentialDomain
  | supplyGaugeCalculation
  | supplyTaylorCurrentCalculation
  | supplyContinuityDensityCalculation
  | supplyBoundaryReductio
  | retainPrintedEquationSixFormula
  | supplyDensityFunctionalConsequences
  | deriveGaugeDetermination
  | stateHydrodynamicSetup
  | supplyHydrodynamicCalculation
  | deriveHydrodynamics
  | stateDensityActionSetup
  | supplyDensityActionCalculation
  | stateNoMinimum
  | deriveStationaryAction
  | stateEffectiveOrbitalSetup
  | supplyEffectiveOrbitalCalculation
  | deriveEffectiveOrbitals
  | supplyExactSchemeComparisonCalculation
  | deriveExactSchemeEquivalence
  | stateGroundStateExtensionSetup
  | supplyGroundStateExtensionCalculation
  | deriveGroundStateExtension
  | stateRepresentableDomain
  | stateOpenDomainSize
  | stateFixedInitialScope
  | stateInteractionDependence
  | statePracticalOpenProblem
  | deriveQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | gaugeQualifiedDetermination
  | densityHydrodynamics
  | stationaryDensityAction
  | effectiveOrbitalConstruction
  | exactSchemeComparison
  | groundStateExtension
  | scopeAssessment
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | timeAnalyticDensityPotentialUniqueness
  | densityFunctionalHydrodynamicEquations
  | stationaryDensityActionPrinciple
  | exactTimeDependentKohnShamConstruction
  | exactSchemeEquivalenceAssessment
  | nondegenerateGroundStateExtension
  | representabilityAndPracticalScope
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. Runge and E. K. U. Gross, Density-Functional Theory for Time-Dependent Systems, Physical Review Letters 52, 997-1000 (1984)"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .potentialSetup .potentialDomainSetup .setupPremise
      (originalPaper 998
        "fixed initial state, fixed interaction, time-Taylor-expandable potentials, spatial differentiability, and decaying initial density"),
    paperClaim .gaugeCalculation .gaugeEquivalenceCalculation .intermediate
      (originalPaper 997
        "potentials differing by a purely time-dependent scalar give phase-related wave functions and the same density"
        .reconstructedStep),
    paperClaim .taylorCalculation .taylorCurrentCalculation .intermediate
      (originalPaper 998
        "minimal Taylor order k fixes current derivative order k+1, density derivative order k+2, and the occupied-density-weighted potential gradient"
        .reconstructedStep),
    paperClaim .continuityCalculation .continuityDensityCalculation
      .intermediate
      (originalPaper 998
        "the signed continuity equation transfers the order-(k+1) current derivative to the order-(k+2) density derivative"
        .reconstructedStep),
    paperClaim .boundaryCalculation .boundaryReductioCalculation
      .intermediate
      (originalPaper 999
        "integration by parts retains int(u div(n grad u))=-int(n|grad u|^2)+surface; the surface vanishes and a nonconstant gradient must lie on occupied density support"
        .reconstructedStep),
    paperClaim .equationSixFormula .equationSixDensitySeparationFormula
      .intermediate
      (originalPaper 998
        "equation (6), together with the p. 999 boundary reductio, retains the nonzero density-difference derivative as the divergence of the initial density times the gradient of the minimal potential-difference jet"),
    paperClaim .functionalConsequences .densityFunctionalConsequences
      .intermediate
      (originalPaper 997
        "density fixes the wave function up to phase and phase-independent expectation values become density functionals"
        .normalizedStatement),
    paperClaim .determinationResult .gaugeQualifiedDetermination
      .mainConclusion
      (originalPaper 998
        "theorem 1: the potential-to-density map is invertible up to an additive time-only function"),
    paperClaim .hydroSetup .hydrodynamicSetup .setupPremise
      (originalPaper 999
        "v-representable exact density and current with fixed initial conditions"),
    paperClaim .hydroCalculation .hydrodynamicCalculation .intermediate
      (originalPaper 999
        "equations (7)-(8) retain dt n=-div j, dt j=P[n], and independently fixed initial density and current"
        .reconstructedStep),
    paperClaim .hydroResult .densityHydrodynamics .mainConclusion
      (originalPaper 999
        "theorem 2: continuity and current equations determine exact particle and current densities"),
    paperClaim .actionSetup .densityActionSetup .setupPremise
      (originalPaper 999
        "choose a representative potential with no removable time-only scalar and a v-representable density"),
    paperClaim .actionCalculation .densityActionCalculation .intermediate
      (originalPaper 999
        "equations (10)-(11) retain A[n]=B[n]-int(nv), an interaction-dependent universal action, and stationary first variation without a minimum condition"
        .reconstructedStep),
    paperClaim .noMinimum .noActionMinimum .setupPremise
      (originalPaper 997
        "the time-dependent action supplies a stationary point but in general no minimum"),
    paperClaim .actionResult .stationaryDensityAction .mainConclusion
      (originalPaper 999
        "theorem 3: the exact density is a stationary point of the density action"),
    paperClaim .orbitalSetup .effectiveOrbitalSetup .setupPremise
      (originalPaper 999
        "noninteracting action and exchange-correlation action definitions"),
    paperClaim .orbitalCalculation .effectiveOrbitalCalculation .intermediate
      (originalPaper 1000
        "equations (15)-(17) retain n=sum_j |phi_j|^2, i dt phi_j=(-laplacian/2+v_eff)phi_j, and v_eff=v+int(nw)+delta A_xc/delta n"
        .reconstructedStep),
    paperClaim .orbitalResult .timeDependentKohnSham .mainConclusion
      (originalPaper 1000
        "theorem 4: effective orbitals reproduce the exact time-dependent density"),
    paperClaim .schemeComparisonCalculation .exactSchemeComparisonCalculation
      .intermediate
      (originalPaper 1000
        "at the exact level the three schemes are completely equivalent"
        .reconstructedStep),
    paperClaim .schemeEquivalence .exactSchemeEquivalence .mainConclusion
      (originalPaper 1000
        "the three exact density-calculation schemes are completely equivalent"),
    paperClaim .groundStateExtensionSetup .groundStateExtensionSetup
      .setupPremise
      (originalPaper 1000
        "allow the initial state to vary over nondegenerate ground-state wave functions"),
    paperClaim .groundStateExtensionCalculation
      .groundStateExtensionCalculation .intermediate
      (originalPaper 1000
        "the extended map is invertible and the three later theorems retain their form"
        .reconstructedStep),
    paperClaim .stationaryLimit .groundStateExtension .mainConclusion
      (originalPaper 1000
        "the extended construction reduces to stationary Hohenberg-Kohn-Sham theory"),
    paperClaim .representableOnly .representableDomainOnly .setupPremise
      (originalPaper 1000
        "the exact functionals are defined only on v-representable densities"),
    paperClaim .openDomain .domainSizeOpen .mainConclusion
      (originalPaper 1000
        "the size of the v-representable time-dependent density domain is not known"),
    paperClaim .fixedInitialScope .fixedInitialStateScope .setupPremise
      (originalPaper 1000
        "all densities in the theorem share one arbitrary but fixed initial state and initial density"),
    paperClaim .interactionScope .interactionDependence .setupPremise
      (originalPaper 999
        "the universal functional is fixed only after selecting the particle-particle interaction"),
    paperClaim .practicalOpen .practicalFunctionalsOpen .mainConclusion
      (originalPaper 1000
        "practical schemes still require construction of reasonable approximations to the exact functionals"),
    paperClaim .scopeResult .qualifiedScope .mainConclusion
      (originalPaper 1000
        "representability, fixed-initial-state, interaction, stationary-limit, and practical scope"),
    paperClaim .completeResult .completeResult .mainConclusion
      (originalPaper 1000
        "four exact theorem routes together with their stated limitations")
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePotentialDomain, premises := [],
      conclusion := .potentialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGaugeCalculation, premises := [],
      conclusion := .gaugeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyTaylorCurrentCalculation, premises := [],
      conclusion := .taylorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyContinuityDensityCalculation, premises := [],
      conclusion := .continuityCalculation, inference := .transport,
      justification := .paperDerivation },
    { id := .supplyBoundaryReductio, premises := [],
      conclusion := .boundaryCalculation, inference := .obstruction,
      justification := .paperDerivation },
    { id := .retainPrintedEquationSixFormula,
      premises := [.potentialSetup, .taylorCalculation,
        .continuityCalculation, .boundaryCalculation],
      conclusion := .equationSixFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDensityFunctionalConsequences, premises := [],
      conclusion := .functionalConsequences,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveGaugeDetermination,
      premises := [.potentialSetup, .gaugeCalculation, .taylorCalculation,
        .continuityCalculation, .boundaryCalculation, .equationSixFormula,
        .functionalConsequences],
      conclusion := .determinationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHydrodynamicSetup,
      premises := [], conclusion := .hydroSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyHydrodynamicCalculation, premises := [],
      conclusion := .hydroCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveHydrodynamics,
      premises := [.determinationResult, .hydroSetup, .hydroCalculation],
      conclusion := .hydroResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDensityActionSetup,
      premises := [], conclusion := .actionSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyDensityActionCalculation, premises := [],
      conclusion := .actionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .stateNoMinimum, premises := [], conclusion := .noMinimum,
      inference := .obstruction, justification := .paperDerivation },
    { id := .deriveStationaryAction,
      premises := [.determinationResult, .actionSetup, .actionCalculation,
        .noMinimum],
      conclusion := .actionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateEffectiveOrbitalSetup,
      premises := [], conclusion := .orbitalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyEffectiveOrbitalCalculation, premises := [],
      conclusion := .orbitalCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveEffectiveOrbitals,
      premises := [.actionResult, .orbitalSetup, .orbitalCalculation],
      conclusion := .orbitalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyExactSchemeComparisonCalculation, premises := [],
      conclusion := .schemeComparisonCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExactSchemeEquivalence,
      premises := [.hydroResult, .actionResult, .orbitalResult,
        .schemeComparisonCalculation],
      conclusion := .schemeEquivalence, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateGroundStateExtensionSetup, premises := [],
      conclusion := .groundStateExtensionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGroundStateExtensionCalculation, premises := [],
      conclusion := .groundStateExtensionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveGroundStateExtension,
      premises := [.groundStateExtensionSetup,
        .groundStateExtensionCalculation],
      conclusion := .stationaryLimit, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRepresentableDomain, premises := [],
      conclusion := .representableOnly, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateOpenDomainSize, premises := [],
      conclusion := .openDomain, inference := .obstruction,
      justification := .openObligation },
    { id := .stateFixedInitialScope, premises := [],
      conclusion := .fixedInitialScope, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateInteractionDependence, premises := [],
      conclusion := .interactionScope, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .statePracticalOpenProblem, premises := [],
      conclusion := .practicalOpen,
      inference := .obstruction, justification := .openObligation },
    { id := .deriveQualifiedScope,
      premises := [.representableOnly, .openDomain, .fixedInitialScope,
        .interactionScope, .stationaryLimit, .schemeEquivalence,
        .practicalOpen],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .assembleCompleteResult,
      premises := [.determinationResult, .hydroResult, .actionResult,
        .orbitalResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSource : StepId → SourceRef
  | .statePotentialDomain => originalPaper 998 "theorem 1 domain"
  | .supplyGaugeCalculation => originalPaper 997 "time-only gauge discussion"
  | .supplyTaylorCurrentCalculation => originalPaper 998 "equations (3)-(5)"
  | .supplyContinuityDensityCalculation => originalPaper 998 "continuity equation and equation (6)"
  | .supplyBoundaryReductio => originalPaper 999 "boundary integration reductio"
  | .retainPrintedEquationSixFormula =>
      originalPaper 998 "equation (6) with p. 999 nonvanishing reductio"
  | .supplyDensityFunctionalConsequences => originalPaper 997 "phase cancellation in expectation values"
  | .deriveGaugeDetermination => originalPaper 998 "theorem 1"
  | .stateHydrodynamicSetup => originalPaper 999 "theorem 2 initial-value setup"
  | .supplyHydrodynamicCalculation => originalPaper 999 "equations (7)-(9)"
  | .deriveHydrodynamics => originalPaper 999 "theorem 2"
  | .stateDensityActionSetup => originalPaper 999 "gauge-fixed action setup"
  | .supplyDensityActionCalculation => originalPaper 999 "equations (10)-(12)"
  | .stateNoMinimum => originalPaper 997 "stationarity without minimum"
  | .deriveStationaryAction => originalPaper 999 "theorem 3"
  | .stateEffectiveOrbitalSetup => originalPaper 999 "equations (13)-(14)"
  | .supplyEffectiveOrbitalCalculation => originalPaper 1000 "equations (15)-(17)"
  | .deriveEffectiveOrbitals => originalPaper 1000 "theorem 4"
  | .supplyExactSchemeComparisonCalculation =>
      originalPaper 1000 "exact-level equivalence statement"
  | .deriveExactSchemeEquivalence =>
      originalPaper 1000 "complete equivalence of the exact schemes"
  | .stateGroundStateExtensionSetup =>
      originalPaper 1000 "nondegenerate ground-state initial domain"
  | .supplyGroundStateExtensionCalculation =>
      originalPaper 1000 "extended-map and stationary-limit calculation"
  | .deriveGroundStateExtension =>
      originalPaper 1000 "stationary Hohenberg-Kohn-Sham limit"
  | .stateRepresentableDomain => originalPaper 1000 "v-representability restriction"
  | .stateOpenDomainSize => originalPaper 1000 "unknown domain size"
  | .stateFixedInitialScope => originalPaper 1000 "fixed initial-state scope"
  | .stateInteractionDependence => originalPaper 999 "interaction dependence of universal functionals"
  | .statePracticalOpenProblem => originalPaper 1000 "approximations still required"
  | .deriveQualifiedScope => originalPaper 1000 "closing qualifications"
  | .assembleCompleteResult => originalPaper 997 "paper program and four theorems"

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := [stepSource step.id] }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Density-Functional Theory for Time-Dependent Systems (1984)"
    sources := [originalPaper 997 "complete original article, pp. 997-1000"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def determinationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaugeQualifiedDetermination,
    kind := .timeAnalyticDensityPotentialUniqueness,
    dependsOn := [],
    steps := [.statePotentialDomain, .supplyGaugeCalculation,
      .supplyTaylorCurrentCalculation, .supplyContinuityDensityCalculation,
      .supplyBoundaryReductio, .retainPrintedEquationSixFormula,
      .supplyDensityFunctionalConsequences,
      .deriveGaugeDetermination],
    outputs := [.equationSixFormula, .determinationResult] }

def hydrodynamicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityHydrodynamics,
    kind := .densityFunctionalHydrodynamicEquations,
    dependsOn := [.gaugeQualifiedDetermination],
    steps := [.stateHydrodynamicSetup, .supplyHydrodynamicCalculation,
      .deriveHydrodynamics],
    outputs := [.hydroResult] }

def actionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryDensityAction,
    kind := .stationaryDensityActionPrinciple,
    dependsOn := [.gaugeQualifiedDetermination],
    steps := [.stateDensityActionSetup, .supplyDensityActionCalculation,
      .stateNoMinimum, .deriveStationaryAction],
    outputs := [.actionResult] }

def orbitalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .effectiveOrbitalConstruction,
    kind := .exactTimeDependentKohnShamConstruction,
    dependsOn := [.stationaryDensityAction],
    steps := [.stateEffectiveOrbitalSetup,
      .supplyEffectiveOrbitalCalculation, .deriveEffectiveOrbitals],
    outputs := [.orbitalResult] }

def exactSchemeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSchemeComparison,
    kind := .exactSchemeEquivalenceAssessment,
    dependsOn := [.densityHydrodynamics, .stationaryDensityAction,
      .effectiveOrbitalConstruction],
    steps := [.supplyExactSchemeComparisonCalculation,
      .deriveExactSchemeEquivalence],
    outputs := [.schemeEquivalence] }

def groundStateExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .groundStateExtension,
    kind := .nondegenerateGroundStateExtension,
    dependsOn := [],
    steps := [.stateGroundStateExtensionSetup,
      .supplyGroundStateExtensionCalculation,
      .deriveGroundStateExtension],
    outputs := [.stationaryLimit] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment, kind := .representabilityAndPracticalScope,
    dependsOn := [.exactSchemeComparison, .groundStateExtension],
    steps := [.stateRepresentableDomain, .stateOpenDomainSize,
      .stateFixedInitialScope, .stateInteractionDependence,
      .statePracticalOpenProblem, .deriveQualifiedScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.gaugeQualifiedDetermination, .densityHydrodynamics,
      .stationaryDensityAction, .effectiveOrbitalConstruction,
      .exactSchemeComparison, .groundStateExtension, .scopeAssessment],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [determinationRoute, hydrodynamicRoute, actionRoute, orbitalRoute,
    exactSchemeRoute, groundStateExtensionRoute, scopeRoute, completeRoute]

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
    determinationRoute.dependsOn = [] ∧
      hydrodynamicRoute.dependsOn = [.gaugeQualifiedDetermination] ∧
      actionRoute.dependsOn = [.gaugeQualifiedDetermination] ∧
      orbitalRoute.dependsOn = [.stationaryDensityAction] ∧
      exactSchemeRoute.dependsOn =
        [.densityHydrodynamics, .stationaryDensityAction,
          .effectiveOrbitalConstruction] ∧
      groundStateExtensionRoute.dependsOn = [] ∧
      scopeRoute.dependsOn =
        [.exactSchemeComparison, .groundStateExtension] ∧
      completeRoute.dependsOn =
        [.gaugeQualifiedDetermination, .densityHydrodynamics,
          .stationaryDensityAction, .effectiveOrbitalConstruction,
          .exactSchemeComparison, .groundStateExtension,
          .scopeAssessment] := by
  native_decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .statePotentialDomain =
        some ([], .potentialSetup) ∧
      argument.stepRule? .stateHydrodynamicSetup =
        some ([], .hydroSetup) ∧
      argument.stepRule? .stateDensityActionSetup =
        some ([], .actionSetup) ∧
      argument.stepRule? .stateEffectiveOrbitalSetup =
        some ([], .orbitalSetup) ∧
      argument.stepRule? .stateGroundStateExtensionSetup =
        some ([], .groundStateExtensionSetup) := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGaugeCalculation =
        some ([], .gaugeCalculation) ∧
      argument.stepRule? .supplyTaylorCurrentCalculation =
        some ([], .taylorCalculation) ∧
      argument.stepRule? .supplyContinuityDensityCalculation =
        some ([], .continuityCalculation) ∧
      argument.stepRule? .supplyBoundaryReductio =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .supplyDensityFunctionalConsequences =
        some ([], .functionalConsequences) ∧
      argument.stepRule? .supplyHydrodynamicCalculation =
        some ([], .hydroCalculation) ∧
      argument.stepRule? .supplyDensityActionCalculation =
        some ([], .actionCalculation) ∧
      argument.stepRule? .supplyEffectiveOrbitalCalculation =
        some ([], .orbitalCalculation) ∧
      argument.stepRule? .supplyExactSchemeComparisonCalculation =
        some ([], .schemeComparisonCalculation) ∧
      argument.stepRule? .supplyGroundStateExtensionCalculation =
        some ([], .groundStateExtensionCalculation) := by
  decide

theorem equation_six_formula_is_retained_from_exact_taylor_continuity_boundary_inputs :
    argument.stepRule? .retainPrintedEquationSixFormula =
      some ([.potentialSetup, .taylorCalculation, .continuityCalculation,
        .boundaryCalculation], .equationSixFormula) := by
  decide

theorem scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateRepresentableDomain =
        some ([], .representableOnly) ∧
      argument.stepRule? .stateOpenDomainSize =
        some ([], .openDomain) ∧
      argument.stepRule? .stateFixedInitialScope =
        some ([], .fixedInitialScope) ∧
      argument.stepRule? .stateInteractionDependence =
        some ([], .interactionScope) ∧
      argument.stepRule? .statePracticalOpenProblem =
        some ([], .practicalOpen) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGaugeDetermination =
        some ([.potentialSetup, .gaugeCalculation, .taylorCalculation,
          .continuityCalculation, .boundaryCalculation,
          .equationSixFormula, .functionalConsequences],
          .determinationResult) ∧
      argument.stepRule? .deriveHydrodynamics =
        some ([.determinationResult, .hydroSetup, .hydroCalculation],
          .hydroResult) ∧
      argument.stepRule? .deriveStationaryAction =
        some ([.determinationResult, .actionSetup, .actionCalculation,
          .noMinimum], .actionResult) ∧
      argument.stepRule? .deriveEffectiveOrbitals =
        some ([.actionResult, .orbitalSetup, .orbitalCalculation],
          .orbitalResult) ∧
      argument.stepRule? .deriveExactSchemeEquivalence =
        some ([.hydroResult, .actionResult, .orbitalResult,
          .schemeComparisonCalculation], .schemeEquivalence) ∧
      argument.stepRule? .deriveGroundStateExtension =
        some ([.groundStateExtensionSetup,
          .groundStateExtensionCalculation], .stationaryLimit) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.representableOnly, .openDomain, .fixedInitialScope,
          .interactionScope, .stationaryLimit, .schemeEquivalence,
          .practicalOpen], .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult], .completeResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .hydroResult .deriveGaugeDetermination ∧
      argument.ClaimReliesOnStep
        .actionResult .deriveGaugeDetermination ∧
      argument.ClaimReliesOnStep
        .orbitalResult .deriveStationaryAction ∧
      argument.ClaimReliesOnStep
        .schemeEquivalence .deriveHydrodynamics ∧
      argument.ClaimReliesOnStep
        .schemeEquivalence .deriveStationaryAction ∧
      argument.ClaimReliesOnStep
        .schemeEquivalence .deriveEffectiveOrbitals ∧
      argument.ClaimReliesOnStep
        .scopeResult .deriveExactSchemeEquivalence ∧
      argument.ClaimReliesOnStep
        .scopeResult .deriveGroundStateExtension := by
  decide

theorem stationary_limit_retains_deferred_calculation_status :
    argument.ClaimReliesOnJustification
      .stationaryLimit .deferredCalculation := by
  decide

theorem scope_retains_open_domain_and_practical_obligations :
    argument.ClaimReliesOnJustification .scopeResult .openObligation := by
  decide

theorem complete_result_retains_physical_deferred_and_open_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
          .completeResult .deferredCalculation ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.RungeGross1984
