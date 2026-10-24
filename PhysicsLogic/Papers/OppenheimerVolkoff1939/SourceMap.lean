import PhysicsLogic.Logic.Route

/-!
# Source Map for Oppenheimer--Volkoff 1939

This auxiliary graph records the source order and epistemic provenance of the
original paper. The physical propositions interpreting these atoms live in
`OppenheimerVolkoff1939.lean` and `Coverage.lean`; this graph is not itself the
formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OppenheimerVolkoff1939

open PhysicsLogic.Logic

inductive Atom where
  | relativisticEquilibriumSetup
  | relativisticEquilibriumCalculation
  | relativisticEquilibriumSystem
  | relativisticHydrostaticFormulaPackage
  | coldNeutronIntegrationSetup
  | coldNeutronIntegrationCalculation
  | coldNeutronEquilibriumFamily
  | coldNeutronEquationOfStateFormulaPackage
  | coldNeutronVacuumSurface
  | equilibriumMassCurveCalculation
  | equilibriumMassCurve
  | gravitationalBindingMassAccounting
  | stabilitySetup
  | stabilityCalculation
  | stabilityClassification
  | tolmanComparisonSetup
  | tolmanComparisonCalculation
  | tolmanComparison
  | stellarMatterScopeSetup
  | stellarMatterScopeAssessment
  | importedStellarMassBounds
  | repulsiveForceFiniteBound
  | nonstaticEvolutionScope
  | contractionExpectation
  | qualifiedStellarMatterConclusion
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | equilibriumSetup
  | equilibriumCalculation
  | equilibriumResult
  | equilibriumFormula
  | neutronSetup
  | neutronCalculation
  | neutronResult
  | neutronFormula
  | neutronSurface
  | massCurveCalculation
  | massCurveResult
  | massBinding
  | stabilitySetup
  | stabilityCalculation
  | stabilityResult
  | tolmanSetup
  | tolmanCalculation
  | tolmanResult
  | scopeSetup
  | scopeAssessment
  | importedBounds
  | repulsiveBound
  | nonstaticScope
  | contractionExpectation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateEquilibriumSetup
  | supplyEquilibriumCalculation
  | deriveEquilibriumSystem
  | retainRelativisticHydrostaticFormula
  | stateNeutronSetup
  | supplyNeutronCalculation
  | deriveNeutronFamily
  | retainColdNeutronFormula
  | deriveColdNeutronVacuumSurface
  | supplyMassCurveCalculation
  | deriveMassCurve
  | retainGravitationalBindingMass
  | stateStabilitySetup
  | supplyStabilityCalculation
  | deriveStabilityClassification
  | stateTolmanSetup
  | supplyTolmanCalculation
  | deriveTolmanComparison
  | stateScopeSetup
  | supplyScopeAssessment
  | retainImportedBounds
  | retainRepulsiveBound
  | retainNonstaticScope
  | retainContractionExpectation
  | deriveQualifiedScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | relativisticEquilibrium
  | coldNeutronIntegration
  | equilibriumMassCurve
  | stabilityClassification
  | tolmanComparison
  | stellarMatterScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | staticSphericalEinsteinHydrostatics
  | coldFermiEquationOfStateAndNumericalFamily
  | numericalTurningPointAndStaticLimit
  | fixedParticleNumberFreeEnergyClassification
  | analyticSolutionComparison
  | qualifiedExtrapolationToStellarMatter
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. R. Oppenheimer and G. M. Volkoff, On Massive Neutron Cores, Physical Review 55 (1939) 374-381"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .equilibriumSetup .relativisticEquilibriumSetup .setupPremise
      [originalPaper 375
        "select the most general static spherical metric, matter without transverse stress or mass motion, and zero cosmological constant"
        .normalizedStatement],
    paperClaim .equilibriumCalculation .relativisticEquilibriumCalculation
      .intermediate
      [originalPaper 375
        "insert the metric and stress tensor into Einstein's equations and derive equations (3)-(5), including equation (5)'s pressure-gradient relation"
        .reconstructedStep,
       originalPaper 376
        "define the zero-pressure boundary, match to exterior Schwarzschild, and retain the distant-mass identification and separate central-condition input"
        .reconstructedStep],
    paperClaim .equilibriumResult .relativisticEquilibriumSystem
      .mainConclusion
      [originalPaper 376
        "define u(r)=r(1-exp(-lambda(r)))/2 and derive the actual regular-interior mass and pressure derivatives (9)-(10) from equations (3)-(5), with boundary value determining the distant mass"
        .normalizedStatement],
    paperClaim .equilibriumFormula
      .relativisticHydrostaticFormulaPackage .intermediate
      [originalPaper 375
        "retain equation (5)'s metric-potential pressure-gradient relation as a separate formula claim",
       originalPaper 376
        "retain the regular-interior coupled mass and pressure equations (9)-(10) as a separate formula claim"],

    paperClaim .neutronSetup .coldNeutronIntegrationSetup .setupPremise
      [originalPaper 374
        "study a nonradiating core with no energy generation",
       originalPaper 377
        "select particles of neutron rest mass obeying Fermi statistics while neglecting thermal energy and interparticle forces"
        .normalizedStatement],
    paperClaim .neutronCalculation .coldNeutronIntegrationCalculation
      .intermediate
      [originalPaper 377
        "retain the physical EOS and Fermi-parameter equations (11)-(15), their substitution outputs (16)-(17), and the representation of dimensional constants in G=c=1; the rescaled equations are derived separately, not supplied as raw calculation outputs"
        .reconstructedStep,
       originalPaper 378
        "numerically integrate from finite central pressure and construct the infinite-central-pressure limiting solution"
        .reconstructedStep],
    paperClaim .neutronResult .coldNeutronEquilibriumFamily .mainConclusion
      [originalPaper 377
        "derive the actual unit map and dimensionless equations from the represented constants and geometrized radial fields; this preserves the minus pressure sign of (12) and (17), not the plus sign printed in (19)"
        .reconstructedStep,
       originalPaper 378
        "retain the separate numerical equilibrium-family, singular-limit, finite-particle-number, mass, radius, and central-density inputs; the rescaling audit does not certify which sign was used in the reported numerical integration"
        .normalizedStatement],
    paperClaim .neutronFormula
      .coldNeutronEquationOfStateFormulaPackage .intermediate
      [originalPaper 377
        "retain (11)-(17), the actual unit choice and derived minus-sign dimensionless system; independently record the literal +8 sinh(t/2) formula of (19) and distinguish it from the actual derivative"
        .reconstructedStep],
    paperClaim .neutronSurface .coldNeutronVacuumSurface .intermediate
      [originalPaper 377
        "integrate to the surface value t_b = 0; equations (11)-(15) imply zero maximum Fermi momentum, energy density, pressure, and proper particle density, while equation (18) gives zero enclosed-mass derivative"
        .reconstructedStep,
       originalPaper 377
        "keep the endpoint distinct from equations (17) and (19), whose Fermi-factor denominator vanishes at t_b = 0"
        .reconstructedStep],

    paperClaim .massCurveCalculation .equilibriumMassCurveCalculation
      .intermediate
      [originalPaper 378
        "calculate Table I and Figure 1, following the mass as the central parameter increases and retaining the attained 0.71-solar-mass table maximum"
        .reconstructedStep],
    paperClaim .massCurveResult .equilibriumMassCurve .mainConclusion
      [originalPaper 378
        "find one low-mass equilibrium, two intermediate-mass equilibria, and an attained 0.71-solar-mass maximum bounding every supported cold-neutron static equilibrium"
        .normalizedStatement,
       originalPaper 380
        "distinguish the rounded approximately 0.7-solar-mass discussion from the 0.71-solar-mass maximum in Table I"
        .normalizedStatement],
    paperClaim .massBinding .gravitationalBindingMassAccounting
      .intermediate
      [originalPaper 378
        "retain the finite fixed particle number, proper neutron rest mass, and gravitational mass of the same selected cold-neutron equilibrium"
        .reconstructedStep,
       originalPaper 380
        "the fixed-particle-number rest mass exceeds the gravitational maximum by approximately ten percent; retain a positive binding deficit without promoting the source approximation to an exact equality"
        .normalizedStatement],

    paperClaim .stabilitySetup .stabilitySetup .setupPremise
      [originalPaper 378
        "select free energy at fixed particle number and retain the expected low-density match with the nonrelativistic polytrope analysis"
        .normalizedStatement],
    paperClaim .stabilityCalculation .stabilityCalculation .intermediate
      [originalPaper 378
        "compare compression and gravitational free energy",
       originalPaper 379
        "use the nonrelativistic minimum, continuity of fixed-particle-number free energy in t0, and the second equilibrium to classify that point as a maximum or inflection rather than a minimum"
        .reconstructedStep],
    paperClaim .stabilityResult .stabilityClassification .mainConclusion
      [originalPaper 379
        "classify the quasi-Newtonian branch as stable and the condensed and singular branches as unstable"
        .normalizedStatement],

    paperClaim .tolmanSetup .tolmanComparisonSetup .setupPremise
      [originalPaper 379
        "select Tolman's analytic solutions IV and VI for comparison"],
    paperClaim .tolmanCalculation .tolmanComparisonCalculation .intermediate
      [originalPaper 379
        "compare solution IV with the Fermi equation of state and its limiting mass",
       originalPaper 380
        "match solutions V-VI to the singular high-density behavior and mass scale"
        .reconstructedStep],
    paperClaim .tolmanResult .tolmanComparison .evidence
      [originalPaper 380
        "use the explicitly rough analytic comparisons to confirm the finite mass scale and singular unstable branch qualitatively"
        .normalizedStatement],

    paperClaim .scopeSetup .stellarMatterScopeSetup .setupPremise
      [originalPaper 380
        "select the high-density extrapolation scope locally; the mass curve, stability result, and analytic comparison are retained by predecessor routes"
        .reconstructedStep],
    paperClaim .scopeAssessment .stellarMatterScopeAssessment .intermediate
      [originalPaper 380
        "compare the ideal-core range with imported lower-core and ordinary-matter collapse scales",
       originalPaper 381
        "assess equation-of-state uncertainty, attractive and possible repulsive forces, and the limits of a static calculation"
        .reconstructedStep],
    paperClaim .importedBounds .importedStellarMassBounds .intermediate
      [originalPaper 375
        "import the approximately 0.1-solar-mass minimum neutron-core estimate and Landau's approximately 1.5-solar-mass ordinary-matter threshold",
       originalPaper 380
        "use those scales to delimit the ideal static-core application"
        .normalizedStatement],
    paperClaim .repulsiveBound .repulsiveForceFiniteBound .intermediate
      [originalPaper 381
        "allow extreme high-density repulsive forces to raise the ideal-gas limiting mass, but retain a finite upper mass under the paper's nonnegative energy-density-minus-three-pressure condition"
        .normalizedStatement],
    paperClaim .nonstaticScope .nonstaticEvolutionScope .intermediate
      [originalPaper 377
        "exclude nonstatic solutions from the calculation",
       originalPaper 381
        "state that nonstatic solutions are essential and under investigation; the paper does not establish a horizon or black-hole conclusion"
        .normalizedStatement],
    paperClaim .contractionExpectation .contractionExpectation .intermediate
      [originalPaper 381
        "expect sufficiently massive cores to continue contracting and argue that their evolution slows for a distant observer"
        .normalizedStatement],
    paperClaim .scopeResult .qualifiedStellarMatterConclusion .mainConclusion
      [originalPaper 380
        "deny that the ideal static neutron-core model closes the stellar-evolution question",
       originalPaper 381
        "give the equation-of-state-qualified and explicitly nonstatic contraction outlook"
        .normalizedStatement],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 374
        "cold-neutron general-relativistic equilibrium question",
       originalPaper 381
        "complete static calculation, stability and analytic checks, and qualified stellar-matter conclusion"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateEquilibriumSetup, premises := [],
      conclusion := .equilibriumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEquilibriumCalculation,
      premises := [],
      conclusion := .equilibriumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEquilibriumSystem,
      premises := [.equilibriumSetup, .equilibriumCalculation],
      conclusion := .equilibriumResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainRelativisticHydrostaticFormula,
      premises := [.equilibriumResult],
      conclusion := .equilibriumFormula,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateNeutronSetup, premises := [],
      conclusion := .neutronSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyNeutronCalculation,
      premises := [],
      conclusion := .neutronCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNeutronFamily,
      premises := [.equilibriumResult, .neutronSetup, .neutronCalculation],
      conclusion := .neutronResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainColdNeutronFormula,
      premises := [.neutronResult],
      conclusion := .neutronFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveColdNeutronVacuumSurface,
      premises := [.neutronResult],
      conclusion := .neutronSurface,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyMassCurveCalculation, premises := [],
      conclusion := .massCurveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMassCurve,
      premises := [.neutronResult, .massCurveCalculation],
      conclusion := .massCurveResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainGravitationalBindingMass,
      premises := [.massCurveResult],
      conclusion := .massBinding,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateStabilitySetup, premises := [],
      conclusion := .stabilitySetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyStabilityCalculation,
      premises := [],
      conclusion := .stabilityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveStabilityClassification,
      premises := [.massCurveResult, .stabilitySetup,
        .stabilityCalculation],
      conclusion := .stabilityResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateTolmanSetup, premises := [],
      conclusion := .tolmanSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyTolmanCalculation,
      premises := [],
      conclusion := .tolmanCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveTolmanComparison,
      premises := [.massCurveResult, .tolmanSetup, .tolmanCalculation],
      conclusion := .tolmanResult, inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyScopeAssessment,
      premises := [],
      conclusion := .scopeAssessment, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainImportedBounds,
      premises := [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment],
      conclusion := .importedBounds, inference := .logicalComposition,
      justification := .importedResult },
    { id := .retainRepulsiveBound,
      premises := [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment],
      conclusion := .repulsiveBound, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainNonstaticScope,
      premises := [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment],
      conclusion := .nonstaticScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .retainContractionExpectation,
      premises := [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment],
      conclusion := .contractionExpectation,
      inference := .logicalComposition, justification := .authorExpectation },
    { id := .deriveQualifiedScope,
      premises := [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment, .importedBounds, .repulsiveBound,
        .nonstaticScope, .contractionExpectation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .combineCompleteResult,
      premises := [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateEquilibriumSetup =>
      [originalPaper 375 "static spherical perfect-fluid GR setup"]
  | .supplyEquilibriumCalculation =>
      [originalPaper 375 "Einstein equations (3)-(5), including pressure equation (5)",
       originalPaper 376 "boundary matching, distant-mass identification, and central conditions"]
  | .deriveEquilibriumSystem =>
      [originalPaper 376 "equation (8)'s actual metric mass and the checked derivation of the coupled equations (9)-(10) from (3)-(5)"]
  | .retainRelativisticHydrostaticFormula =>
      [originalPaper 375 "retain equation (5)'s pressure-gradient formula",
       originalPaper 376 "retain the coupled equations (9)-(10)"]
  | .stateNeutronSetup =>
      [originalPaper 374 "nonradiating, non-generating core",
       originalPaper 377 "cold ideal neutron Fermi gas"]
  | .supplyNeutronCalculation =>
      [originalPaper 377 "equations (11)-(17) and representation of physical constants in geometrized units; no rescaled-system premise",
       originalPaper 378 "numerical and singular integrations"]
  | .deriveNeutronFamily =>
      [originalPaper 377 "actual change of length and mass units and the derived rescaling of (16)-(17)",
       originalPaper 378 "Table I and finite-particle-number family remain separate numerical inputs"]
  | .retainColdNeutronFormula =>
      [originalPaper 377 "retain the physical EOS and derived unit-rescaled system, without equating it to the conflicting plus sign printed in (19)"]
  | .deriveColdNeutronVacuumSurface =>
      [originalPaper 377
        "derive the t_b = 0 vacuum endpoint from equations (11)-(15) and (18), without treating the zero-denominator surface as an interior point"]
  | .supplyMassCurveCalculation =>
      [originalPaper 378 "Table I and Figure 1 mass curve"]
  | .deriveMassCurve =>
      [originalPaper 378 "one, two, or no static equilibria"]
  | .retainGravitationalBindingMass =>
      [originalPaper 378
        "retain finite proper particle number and the selected equilibrium's gravitational mass",
       originalPaper 380
        "derive a positive fixed-particle-number rest-mass excess while preserving the approximately ten-percent qualification"]
  | .stateStabilitySetup =>
      [originalPaper 378 "fixed-particle-number free energy"]
  | .supplyStabilityCalculation =>
      [originalPaper 378 "polytropic free-energy comparison",
       originalPaper 379 "schematic relativistic free-energy curves"]
  | .deriveStabilityClassification =>
      [originalPaper 379 "stable and unstable branch classification"]
  | .stateTolmanSetup =>
      [originalPaper 379 "Tolman solutions IV and VI"]
  | .supplyTolmanCalculation =>
      [originalPaper 379 "solution-IV comparison",
       originalPaper 380 "solutions V-VI comparison"]
  | .deriveTolmanComparison =>
      [originalPaper 380 "qualitative analytic confirmation"]
  | .stateScopeSetup =>
      [originalPaper 380 "application to stellar matter"]
  | .supplyScopeAssessment =>
      [originalPaper 380 "mass-range mismatch",
       originalPaper 381 "high-density forces and static scope"]
  | .retainImportedBounds =>
      [originalPaper 375 "imported minimum-core and Landau limits",
       originalPaper 380 "application of those limits"]
  | .retainRepulsiveBound =>
      [originalPaper 381
        "extreme high-density repulsion can increase the limiting mass while the stated positive-energy pressure condition retains a finite upper mass"]
  | .retainNonstaticScope =>
      [originalPaper 377 "nonstatic solutions excluded",
       originalPaper 381 "nonstatic solutions required and left open"]
  | .retainContractionExpectation =>
      [originalPaper 381 "qualified contraction and distant-observer slowing"]
  | .deriveQualifiedScope =>
      [originalPaper 380 "unanswered final-state question",
       originalPaper 381 "qualified outlook"]
  | .combineCompleteResult =>
      [originalPaper 381 "end of the original paper"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Massive neutron-core equilibrium and its limits (1939)"
    sources := [originalPaper 374 "complete original paper, pp. 374-381"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def equilibriumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativisticEquilibrium,
    kind := .staticSphericalEinsteinHydrostatics,
    dependsOn := [],
    steps := [.stateEquilibriumSetup, .supplyEquilibriumCalculation,
      .deriveEquilibriumSystem, .retainRelativisticHydrostaticFormula],
    outputs := [.equilibriumFormula, .equilibriumResult] }

def neutronRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coldNeutronIntegration,
    kind := .coldFermiEquationOfStateAndNumericalFamily,
    dependsOn := [.relativisticEquilibrium],
    steps := [.stateNeutronSetup, .supplyNeutronCalculation,
      .deriveNeutronFamily, .retainColdNeutronFormula,
      .deriveColdNeutronVacuumSurface],
    outputs := [.neutronFormula, .neutronSurface, .neutronResult] }

def massCurveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumMassCurve,
    kind := .numericalTurningPointAndStaticLimit,
    dependsOn := [.coldNeutronIntegration],
    steps := [.supplyMassCurveCalculation, .deriveMassCurve,
      .retainGravitationalBindingMass],
    outputs := [.massCurveResult, .massBinding] }

def stabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stabilityClassification,
    kind := .fixedParticleNumberFreeEnergyClassification,
    dependsOn := [.equilibriumMassCurve],
    steps := [.stateStabilitySetup, .supplyStabilityCalculation,
      .deriveStabilityClassification],
    outputs := [.stabilityResult] }

def tolmanRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tolmanComparison,
    kind := .analyticSolutionComparison,
    dependsOn := [.equilibriumMassCurve],
    steps := [.stateTolmanSetup, .supplyTolmanCalculation,
      .deriveTolmanComparison],
    outputs := [.tolmanResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stellarMatterScope,
    kind := .qualifiedExtrapolationToStellarMatter,
    dependsOn := [.equilibriumMassCurve, .stabilityClassification,
      .tolmanComparison],
    steps := [.stateScopeSetup, .supplyScopeAssessment,
      .retainImportedBounds, .retainRepulsiveBound, .retainNonstaticScope,
      .retainContractionExpectation, .deriveQualifiedScope],
    outputs := [.repulsiveBound, .scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment,
    kind := .scopedSynthesis,
    dependsOn := [.relativisticEquilibrium, .coldNeutronIntegration,
      .equilibriumMassCurve, .stabilityClassification, .tolmanComparison,
      .stellarMatterScope],
    steps := [.combineCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [equilibriumRoute, neutronRoute, massCurveRoute, stabilityRoute,
    tolmanRoute, scopeRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem
    relativistic_equilibrium_route_exposes_equations_five_nine_and_ten_formula_package :
    equilibriumRoute.steps =
        [.stateEquilibriumSetup, .supplyEquilibriumCalculation,
          .deriveEquilibriumSystem, .retainRelativisticHydrostaticFormula] /\
      equilibriumRoute.outputs = [.equilibriumFormula, .equilibriumResult] /\
        argument.stepRule? .retainRelativisticHydrostaticFormula =
          some ([.equilibriumResult], .equilibriumFormula) := by
  native_decide

theorem cold_neutron_route_exposes_equations_eleven_through_nineteen_formula_package :
    neutronRoute.steps =
        [.stateNeutronSetup, .supplyNeutronCalculation,
          .deriveNeutronFamily, .retainColdNeutronFormula,
          .deriveColdNeutronVacuumSurface] /\
      neutronRoute.outputs =
          [.neutronFormula, .neutronSurface, .neutronResult] /\
        argument.stepRule? .retainColdNeutronFormula =
            some ([.neutronResult], .neutronFormula) /\
          argument.stepRule? .deriveColdNeutronVacuumSurface =
            some ([.neutronResult], .neutronSurface) := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    equilibriumRoute.dependsOn = [] ∧
      neutronRoute.dependsOn = [.relativisticEquilibrium] ∧
      massCurveRoute.dependsOn = [.coldNeutronIntegration] ∧
      stabilityRoute.dependsOn = [.equilibriumMassCurve] ∧
      tolmanRoute.dependsOn = [.equilibriumMassCurve] ∧
      scopeRoute.dependsOn =
        [.equilibriumMassCurve, .stabilityClassification,
          .tolmanComparison] ∧
      completeRoute.dependsOn =
        [.relativisticEquilibrium, .coldNeutronIntegration,
          .equilibriumMassCurve, .stabilityClassification,
          .tolmanComparison, .stellarMatterScope] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateEquilibriumSetup =
        some ([], .equilibriumSetup) ∧
      argument.stepRule? .stateNeutronSetup =
        some ([], .neutronSetup) ∧
      argument.stepRule? .stateStabilitySetup =
        some ([], .stabilitySetup) ∧
      argument.stepRule? .stateTolmanSetup =
        some ([], .tolmanSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) := by
  native_decide

theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyEquilibriumCalculation =
        some ([], .equilibriumCalculation) ∧
      argument.stepRule? .supplyNeutronCalculation =
        some ([], .neutronCalculation) ∧
      argument.stepRule? .supplyMassCurveCalculation =
        some ([], .massCurveCalculation) ∧
      argument.stepRule? .supplyStabilityCalculation =
        some ([], .stabilityCalculation) ∧
      argument.stepRule? .supplyTolmanCalculation =
        some ([], .tolmanCalculation) ∧
      argument.stepRule? .supplyScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

def equilibrium_to_mass_curve_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveEquilibriumSystem =
      some ([.equilibriumSetup, .equilibriumCalculation],
        .equilibriumResult) ∧
    argument.stepRule? .deriveNeutronFamily =
      some ([.equilibriumResult, .neutronSetup, .neutronCalculation],
        .neutronResult) ∧
    argument.stepRule? .deriveMassCurve =
      some ([.neutronResult, .massCurveCalculation],
        .massCurveResult)

def branch_and_scope_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveStabilityClassification =
      some ([.massCurveResult, .stabilitySetup,
        .stabilityCalculation], .stabilityResult) ∧
    argument.stepRule? .deriveTolmanComparison =
      some ([.massCurveResult, .tolmanSetup, .tolmanCalculation],
        .tolmanResult) ∧
    argument.stepRule? .retainImportedBounds =
      some ([.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment], .importedBounds) ∧
    argument.stepRule? .retainRepulsiveBound =
      some ([.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment], .repulsiveBound) ∧
    argument.stepRule? .retainNonstaticScope =
      some ([.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment], .nonstaticScope) ∧
    argument.stepRule? .retainContractionExpectation =
      some ([.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment], .contractionExpectation) ∧
    argument.stepRule? .deriveQualifiedScope =
      some ([.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment, .importedBounds, .repulsiveBound,
        .nonstaticScope, .contractionExpectation], .scopeResult)

def complete_step_names_inherited_outputs : Prop :=
  argument.stepRule? .combineCompleteResult =
    some ([.equilibriumResult, .neutronResult, .massCurveResult,
      .stabilityResult, .tolmanResult, .scopeResult],
      .completeResult)

private theorem equilibrium_to_mass_curve_steps_name_inherited_outputs_hold :
    equilibrium_to_mass_curve_steps_name_inherited_outputs := by
  unfold equilibrium_to_mass_curve_steps_name_inherited_outputs
  native_decide

private theorem branch_and_scope_steps_name_inherited_outputs_hold :
    branch_and_scope_steps_name_inherited_outputs := by
  unfold branch_and_scope_steps_name_inherited_outputs
  native_decide

private theorem complete_step_names_inherited_outputs_hold :
    complete_step_names_inherited_outputs := by
  unfold complete_step_names_inherited_outputs
  native_decide

theorem dependent_steps_name_inherited_outputs :
    equilibrium_to_mass_curve_steps_name_inherited_outputs ∧
      branch_and_scope_steps_name_inherited_outputs ∧
      complete_step_names_inherited_outputs := by
  exact
    ⟨equilibrium_to_mass_curve_steps_name_inherited_outputs_hold,
      branch_and_scope_steps_name_inherited_outputs_hold,
      complete_step_names_inherited_outputs_hold⟩

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveEquilibriumSystem =
        some ([.equilibriumSetup, .equilibriumCalculation],
          .equilibriumResult) ∧
      argument.stepRule? .deriveNeutronFamily =
        some ([.equilibriumResult, .neutronSetup, .neutronCalculation],
          .neutronResult) ∧
      argument.stepRule? .deriveMassCurve =
        some ([.neutronResult, .massCurveCalculation],
          .massCurveResult) ∧
      argument.stepRule? .deriveStabilityClassification =
        some ([.massCurveResult, .stabilitySetup,
          .stabilityCalculation], .stabilityResult) ∧
      argument.stepRule? .deriveTolmanComparison =
        some ([.massCurveResult, .tolmanSetup, .tolmanCalculation],
          .tolmanResult) ∧
      argument.stepRule? .retainImportedBounds =
        some ([.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment], .importedBounds) ∧
      argument.stepRule? .retainRepulsiveBound =
        some ([.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment], .repulsiveBound) ∧
      argument.stepRule? .retainNonstaticScope =
        some ([.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment], .nonstaticScope) ∧
      argument.stepRule? .retainContractionExpectation =
        some ([.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment], .contractionExpectation) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds, .repulsiveBound,
          .nonstaticScope, .contractionExpectation], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.equilibriumResult, .neutronResult, .massCurveResult,
          .stabilityResult, .tolmanResult, .scopeResult],
          .completeResult) := by
  native_decide

theorem mass_curve_route_consumes_certified_family_without_setup_wrapper :
    massCurveRoute.steps =
        [.supplyMassCurveCalculation, .deriveMassCurve,
          .retainGravitationalBindingMass] ∧
      argument.stepRule? .supplyMassCurveCalculation =
        some ([], .massCurveCalculation) ∧
      argument.stepRule? .deriveMassCurve =
        some ([.neutronResult, .massCurveCalculation],
          .massCurveResult) := by
  native_decide

theorem mass_curve_route_exposes_qualified_gravitational_binding_mass :
    argument.stepRule? .retainGravitationalBindingMass =
        some ([.massCurveResult], .massBinding) ∧
      massCurveRoute.outputs.contains .massBinding = true := by
  native_decide

def equilibrium_to_branch_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .neutronResult .deriveEquilibriumSystem ∧
    argument.ClaimReliesOnStep
      .massCurveResult .deriveNeutronFamily ∧
    argument.ClaimReliesOnStep
      .stabilityResult .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .tolmanResult .deriveMassCurve

def scope_route_consumes_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .importedBounds .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .importedBounds .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .importedBounds .deriveTolmanComparison ∧
    argument.ClaimReliesOnStep
      .repulsiveBound .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .repulsiveBound .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .repulsiveBound .deriveTolmanComparison ∧
    argument.ClaimReliesOnStep
      .nonstaticScope .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .nonstaticScope .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .nonstaticScope .deriveTolmanComparison ∧
    argument.ClaimReliesOnStep
      .contractionExpectation .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .contractionExpectation .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .contractionExpectation .deriveTolmanComparison ∧
    argument.ClaimReliesOnStep
      .scopeResult .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .scopeResult .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .scopeResult .deriveTolmanComparison

def complete_route_consumes_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .completeResult .deriveEquilibriumSystem ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveNeutronFamily ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveMassCurve ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveStabilityClassification ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveTolmanComparison ∧
    argument.ClaimReliesOnStep
      .completeResult .deriveQualifiedScope

private theorem equilibrium_to_branch_routes_consume_certified_outputs_hold :
    equilibrium_to_branch_routes_consume_certified_outputs := by
  unfold equilibrium_to_branch_routes_consume_certified_outputs
  native_decide

private theorem scope_route_consumes_certified_outputs_hold :
    scope_route_consumes_certified_outputs := by
  unfold scope_route_consumes_certified_outputs
  native_decide

private theorem complete_route_consumes_certified_outputs_hold :
    complete_route_consumes_certified_outputs := by
  unfold complete_route_consumes_certified_outputs
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    equilibrium_to_branch_routes_consume_certified_outputs ∧
      scope_route_consumes_certified_outputs ∧
      complete_route_consumes_certified_outputs := by
  exact
    ⟨equilibrium_to_branch_routes_consume_certified_outputs_hold,
      scope_route_consumes_certified_outputs_hold,
      complete_route_consumes_certified_outputs_hold⟩

theorem cold_neutron_family_retains_controlled_idealization :
    argument.ClaimReliesOnJustification
      .neutronResult .controlledApproximation := by
  decide

theorem stability_result_retains_controlled_free_energy_reasoning :
    argument.ClaimReliesOnJustification
      .stabilityResult .controlledApproximation := by
  decide

theorem tolman_comparison_retains_imported_and_approximate_status :
    argument.ClaimReliesOnJustification .tolmanResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .tolmanResult .controlledApproximation := by
  decide

theorem qualified_scope_retains_imported_open_and_expected_inputs :
    argument.ClaimReliesOnJustification .scopeResult .importedResult ∧
      argument.ClaimReliesOnJustification .scopeResult .openObligation ∧
        argument.ClaimReliesOnJustification
          .scopeResult .authorExpectation := by
  decide

theorem qualified_scope_retains_translated_bound_as_controlled_approximation :
    argument.ClaimReliesOnJustification
      .scopeResult .controlledApproximation := by
  decide

theorem complete_result_retains_idealized_approximate_open_and_expected_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
          .completeResult .openObligation ∧
        argument.ClaimReliesOnJustification
          .completeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.OppenheimerVolkoff1939
