import PhysicsLogic.Logic.Route

/-!
# Bernstein-Greene-Kruskal 1957 Source Map

Auxiliary provenance, paper order, and epistemic classification for *Exact
Non-Linear Plasma Oscillations*. Proposition-valued plasma physics lives in
`PhysicsLogic.Papers.BernsteinGreeneKruskal1957`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BernsteinGreeneKruskal1957

open PhysicsLogic.Logic

inductive Atom where
  | collisionlessWaveFrameSetup
  | printedStationaryEquationsOneThroughFour
  | orbitPopulationCalculation
  | orbitPopulationResult
  | directDistributionSetup
  | directPotentialCalculation
  | directPotentialEquationsSixThroughEight
  | directPotentialResult
  | inverseConstructionSetup
  | inversePopulationCalculation
  | inversePopulationEquationsNineThroughEleven
  | inverseSubstitutedEquationTwelve
  | endpointCompatibility
  | nonnegativeTrappedDistribution
  | legitimacyBridge
  | inverseConstructionResult
  | intervalConstructionSetup
  | arbitraryWaveformCalculation
  | nondissipativeFrontScope
  | dispersionInterpretation
  | arbitraryWaveformResult
  | smallAmplitudeSetup
  | smallAmplitudeCalculation
  | regularLinearizationAssessment
  | smallAmplitudeResult
  | momentSurrogateCalculation
  | singularSurrogateInterpretation
  | singularSurrogateResult
  | laboratoryFrameCalculation
  | physicalExistenceAssessment
  | laboratoryAndExistenceScopeResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | waveFrameSetup
  | waveFrameFormula
  | orbitCalculation
  | orbitResult
  | directSetup
  | directCalculation
  | directFormula
  | directResult
  | inverseSetup
  | inverseCalculation
  | inverseFormula
  | inverseEquationTwelve
  | endpointCondition
  | nonnegativeCondition
  | physicalLegitimacy
  | inverseResult
  | intervalSetup
  | arbitraryCalculation
  | frontScope
  | dispersionScope
  | arbitraryResult
  | smallSetup
  | smallCalculation
  | regularAssessment
  | smallResult
  | momentCalculation
  | singularInterpretation
  | singularResult
  | laboratoryCalculation
  | existenceAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateWaveFrameSetup
  | retainPrintedWaveFrameEquations
  | supplyOrbitCalculation
  | deriveOrbitResult
  | stateDirectSetup
  | supplyDirectCalculation
  | deriveDirectResult
  | retainDirectPotentialFormula
  | stateInverseSetup
  | supplyInverseCalculation
  | stateEndpointCompatibility
  | requireNonnegativeDistribution
  | supplyLegitimacyBridge
  | deriveInverseResult
  | retainInversePopulationFormula
  | retainInverseEquationTwelveFormula
  | stateIntervalSetup
  | supplyArbitraryCalculation
  | retainNondissipativeFrontScope
  | interpretDispersionFreedom
  | deriveArbitraryResult
  | stateSmallAmplitudeSetup
  | supplySmallAmplitudeCalculation
  | assessRegularLinearization
  | deriveSmallAmplitudeResult
  | supplyMomentCalculation
  | interpretSingularSurrogate
  | deriveSingularResult
  | transformToLaboratoryFrame
  | retainOpenPhysicalExistence
  | deriveScopeResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | orbitAndTrapping
  | directPotentialConstruction
  | inversePopulationConstruction
  | arbitraryWaveConstruction
  | smallAmplitudeObstruction
  | singularMomentSurrogate
  | laboratoryAndPhysicalScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | collisionlessEnergyOrbitPopulation
  | prescribedDistributionQuadrature
  | prescribedProfileTrappedPopulation
  | disconnectedRegionWaveformConstruction
  | halfIntegralLinearizationObstruction
  | momentMatchedSingularRepresentation
  | galileanTravelWithOpenExistence
  | completeScopedAssessment
deriving DecidableEq, Repr

def originalReport
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "I. B. Bernstein, J. M. Greene, and M. D. Kruskal, Exact Non-Linear Plasma Oscillations, Project Matterhorn report NYO-7898 (June 10, 1957)"
    locator := "NYO-7898 " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .waveFrameSetup .collisionlessWaveFrameSetup .setupPremise
      [originalReport "pp. 1-3, eqs. (1)-(5)"
        "select a one-dimensional collisionless electron-ion plasma, move to the stationary wave frame, and couple the Boltzmann and Poisson equations"],
    paperClaim .waveFrameFormula
      .printedStationaryEquationsOneThroughFour .intermediate
      [originalReport "p. 1, eqs. (1)-(4)"
        "retain the stationary ion/electron Boltzmann equations with actual distribution derivatives, the actual Poisson charge integrals, species energies, and energy-distribution form",
      originalReport "p. 2, immediately after eq. (4)"
        "the stationary energy-distribution solution holds independently of how particles of a given energy are partitioned between the two velocity directions"
        .directStatement],
    paperClaim .orbitCalculation .orbitPopulationCalculation .intermediate
      [originalReport "pp. 1-3, eqs. (3)-(5)"
        "solve the stationary Boltzmann equation by energy distributions and analyze trapped turning orbits and untrapped directional freedom"
        .reconstructedStep],
    paperClaim .orbitResult .orbitPopulationResult .mainConclusion
      [originalReport "pp. 1-3"
        "distinguish equal directional occupation in each trapped region, independence across disconnected trapped regions, and free directional partition for untrapped particles"
        .normalizedStatement,
      originalReport "pp. 2-3, trapped ion/electron orbit discussion"
        "reconstruct positive charge and species masses, opposite ion/electron trapping thresholds, zero-velocity turning roots, an inaccessible separating barrier, equal within-region occupation, independent disconnected populations, and arbitrary nonnegative passing-direction partitions"
        .reconstructedStep],

    paperClaim .directSetup .directDistributionSetup .setupPremise
      [originalReport "p. 4, before eq. (6)"
        "prescribe the ion and electron energy distributions"],
    paperClaim .directCalculation .directPotentialCalculation .intermediate
      [originalReport "p. 4, eqs. (6)-(8)"
        "reduce Poisson's equation to a nonlinear potential equation, integrate once, and solve by quadrature"
        .reconstructedStep],
    paperClaim .directFormula
      .directPotentialEquationsSixThroughEight .intermediate
      [originalReport "p. 4, eqs. (6)-(8)"
        "retain the printed first integral, effective-potential energy integrals, turning-point condition, and signed quadrature"
        .directStatement],
    paperClaim .directResult .directPotentialResult .mainConclusion
      [originalReport "p. 4"
        "construct periodic solutions when the effective potential has a well and retain the possibility of aperiodic solutions"],

    paperClaim .inverseSetup .inverseConstructionSetup .setupPremise
      [originalReport "pp. 5-6, eqs. (9)-(10)"
        "prescribe the potential profile, charge density, all ions, and the untrapped electrons"],
    paperClaim .inverseCalculation .inversePopulationCalculation .intermediate
      [originalReport "pp. 5-6, eqs. (9)-(12)"
        "treat Poisson's equation as an integral equation and invert it for the trapped-electron distribution"
        .reconstructedStep],
    paperClaim .inverseFormula
      .inversePopulationEquationsNineThroughEleven .intermediate
      [originalReport "p. 5, eqs. (9)-(11)"
        "retain the trapped-density convolution, known-density decomposition, below-threshold domain, and Laplace inversion"
        .directStatement,
      originalReport "p. 6, first paragraph"
        "retain the endpoint condition used to qualify the inversion"],
    paperClaim .inverseEquationTwelve
      .inverseSubstitutedEquationTwelve .intermediate
      [originalReport "p. 6, eq. (12)"
        "retain the substituted trapped-electron formula with separate net-density derivative, passing-electron, and ion-distribution derivative terms"
        .directStatement],
    paperClaim .endpointCondition .endpointCompatibility .setupPremise
      [originalReport "p. 6, first paragraph"
        "require the trapped-density endpoint condition"],
    paperClaim .nonnegativeCondition .nonnegativeTrappedDistribution
      .setupPremise
      [originalReport "p. 6, first paragraph"
        "require the calculated trapped distribution to be nonnegative in order to be legitimate"],
    paperClaim .physicalLegitimacy .legitimacyBridge .intermediate
      [originalReport "pp. 5-6, eqs. (9)-(12)"
        "assemble trapped, passing, and ion populations and substitute the inversion into the self-consistent equation subject to endpoint compatibility and nonnegativity"
        .reconstructedStep],
    paperClaim .inverseResult .inverseConstructionResult .mainConclusion
      [originalReport "pp. 5-6"
        "obtain a legitimate trapped population and exact self-consistent stationary wave for the prescribed profile under the stated weak restrictions"
        .normalizedStatement],

    paperClaim .intervalSetup .intervalConstructionSetup .setupPremise
      [originalReport "pp. 6-7"
        "partition the coordinate axis into intervals on which position is monotone in the potential, keep untrapped populations common, and vary isolated trapped populations"],
    paperClaim .arbitraryCalculation .arbitraryWaveformCalculation
      .intermediate
      [originalReport "pp. 6-8"
        "continue the inverse construction interval by interval, build pulses and fronts, and choose periodic wavelength, Galilean velocity, and laboratory mass velocity"
        .reconstructedStep],
    paperClaim .frontScope .nondissipativeFrontScope .intermediate
      [originalReport "p. 7"
        "call the sharp traveling front a shock wave only in quotation marks while explicitly retaining zero dissipation and either direction of travel"],
    paperClaim .dispersionScope .dispersionInterpretation .intermediate
      [originalReport "pp. 7-8"
        "infer that independently arbitrary wavelength and wave velocity do not define the usual one-to-one dispersion relation"
        .normalizedStatement],
    paperClaim .arbitraryResult .arbitraryWaveformResult .mainConclusion
      [originalReport "pp. 6-8"
        "construct essentially arbitrary qualified waveforms, isolated pulses, nondissipative fronts, and periodic waves without a usual dispersion relation"],

    paperClaim .smallSetup .smallAmplitudeSetup .setupPremise
      [originalReport "p. 9 and p. 19, note 7"
        "take potential-energy amplitude much smaller than mean particle energy, assume the passing distribution is analytic above threshold, and compare with the conventional amplitude-linear ansatz"],
    paperClaim .smallCalculation .smallAmplitudeCalculation .intermediate
      [originalReport "pp. 9-12, eqs. (13)-(20), and appendix"
        "expand the trapped distribution and evaluate its boundary behavior and moments"
        .reconstructedStep],
    paperClaim .regularAssessment .regularLinearizationAssessment
      .intermediate
      [originalReport "pp. 9-10"
        "compare the half-integral exact expansion with a regular first-order amplitude correction"
        .reconstructedStep],
    paperClaim .smallResult .smallAmplitudeResult .mainConclusion
      [originalReport "pp. 9-10"
        "find half-integral powers and no guarantee of boundary-derivative continuity, so the conventional regular linearization is inadequate for these stationary waves"],

    paperClaim .momentCalculation .momentSurrogateCalculation .intermediate
      [originalReport "pp. 10-13, eqs. (14)-(21)"
        "show that trapped particles alter only the density moment at first order, fix the Dirac-delta coefficient by that density defect, and thereby reproduce every moment"
        .reconstructedStep],
    paperClaim .singularInterpretation .singularSurrogateInterpretation
      .intermediate
      [originalReport "p. 13, following eq. (21)"
        "interpret the singular term as the linearized representation of trapped-particle effects while emphasizing that the exact distribution is well behaved"],
    paperClaim .singularResult .singularSurrogateResult .mainConclusion
      [originalReport "pp. 12-13, eq. (21)"
        "obtain a singular first-order moment surrogate, not a pointwise copy of the exact nonlinear distribution, and retain the absence of Landau damping only for this singular data class"],

    paperClaim .laboratoryCalculation .laboratoryFrameCalculation
      .intermediate
      [originalReport "p. 13"
        "replace position by x minus ut and velocity by v minus u to obtain a traveling laboratory-frame wave"
        .reconstructedStep],
    paperClaim .existenceAssessment .physicalExistenceAssessment
      .intermediate
      [originalReport "abstract and pp. 13-14"
        "state that existence in an actual plasma depends on ignored interparticle collisions and unresolved stability against perturbations"],
    paperClaim .scopeResult .laboratoryAndExistenceScopeResult
      .mainConclusion
      [originalReport "pp. 13-14"
        "retain laboratory-frame travel while withholding an unconditional actual-plasma existence claim"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalReport "abstract and pp. 1-14"
        "combine both construction routes, the small-amplitude analysis, the singular moment representation, and the stated physical-existence limitations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateWaveFrameSetup, premises := [],
      conclusion := .waveFrameSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainPrintedWaveFrameEquations,
      premises := [.waveFrameSetup],
      conclusion := .waveFrameFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyOrbitCalculation, premises := [],
      conclusion := .orbitCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOrbitResult,
      premises := [.waveFrameSetup, .waveFrameFormula, .orbitCalculation],
      conclusion := .orbitResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateDirectSetup, premises := [],
      conclusion := .directSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDirectCalculation, premises := [],
      conclusion := .directCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDirectResult,
      premises := [.orbitResult, .directSetup, .directCalculation],
      conclusion := .directResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .retainDirectPotentialFormula,
      premises := [.directResult],
      conclusion := .directFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInverseSetup, premises := [],
      conclusion := .inverseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyInverseCalculation, premises := [],
      conclusion := .inverseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEndpointCompatibility, premises := [],
      conclusion := .endpointCondition, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .requireNonnegativeDistribution, premises := [],
      conclusion := .nonnegativeCondition, inference := .obstruction,
      justification := .physicalPrinciple },
    { id := .supplyLegitimacyBridge, premises := [],
      conclusion := .physicalLegitimacy,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveInverseResult,
      premises := [.orbitResult, .inverseSetup, .inverseCalculation,
        .endpointCondition, .nonnegativeCondition, .physicalLegitimacy],
      conclusion := .inverseResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .retainInversePopulationFormula,
      premises := [.inverseResult],
      conclusion := .inverseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainInverseEquationTwelveFormula,
      premises := [.inverseResult],
      conclusion := .inverseEquationTwelve,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIntervalSetup, premises := [],
      conclusion := .intervalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyArbitraryCalculation, premises := [],
      conclusion := .arbitraryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainNondissipativeFrontScope,
      premises := [], conclusion := .frontScope,
      inference := .obstruction, justification := .physicalPrinciple },
    { id := .interpretDispersionFreedom,
      premises := [], conclusion := .dispersionScope,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveArbitraryResult,
      premises := [.inverseResult, .intervalSetup, .arbitraryCalculation,
        .frontScope, .dispersionScope],
      conclusion := .arbitraryResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateSmallAmplitudeSetup, premises := [],
      conclusion := .smallSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplySmallAmplitudeCalculation, premises := [],
      conclusion := .smallCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assessRegularLinearization, premises := [],
      conclusion := .regularAssessment, inference := .obstruction,
      justification := .controlledApproximation },
    { id := .deriveSmallAmplitudeResult,
      premises := [.inverseResult, .smallSetup, .smallCalculation,
        .regularAssessment],
      conclusion := .smallResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyMomentCalculation, premises := [],
      conclusion := .momentCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .interpretSingularSurrogate, premises := [],
      conclusion := .singularInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSingularResult,
      premises := [.smallResult, .momentCalculation,
        .singularInterpretation],
      conclusion := .singularResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .transformToLaboratoryFrame, premises := [],
      conclusion := .laboratoryCalculation, inference := .transport,
      justification := .paperDerivation },
    { id := .retainOpenPhysicalExistence, premises := [],
      conclusion := .existenceAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveScopeResult,
      premises := [.arbitraryResult, .singularResult,
        .laboratoryCalculation, .existenceAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.orbitResult, .directResult, .inverseResult,
        .arbitraryResult, .smallResult, .singularResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateWaveFrameSetup =>
      [originalReport "pp. 1-3, eqs. (1)-(5)"
        "state the collisionless wave-frame problem"]
  | .retainPrintedWaveFrameEquations =>
      [originalReport "p. 1, eqs. (1)-(4)" "printed stationary equations"]
  | .supplyOrbitCalculation =>
      [originalReport "pp. 1-3"
        "derive the energy-orbit and population rules" .reconstructedStep]
  | .deriveOrbitResult =>
      [originalReport "pp. 2-3"
        "separate trapped and untrapped population behavior"]
  | .stateDirectSetup =>
      [originalReport "p. 4" "prescribe both species distributions"]
  | .supplyDirectCalculation =>
      [originalReport "p. 4, eqs. (6)-(8)"
        "integrate the nonlinear potential equation" .reconstructedStep]
  | .deriveDirectResult =>
      [originalReport "p. 4" "obtain periodic and aperiodic branches"]
  | .retainDirectPotentialFormula =>
      [originalReport "p. 4, eqs. (6)-(8)"
        "retain the literal direct first-integral and quadrature formulas"]
  | .stateInverseSetup =>
      [originalReport "p. 5" "prescribe potential and passing populations"]
  | .supplyInverseCalculation =>
      [originalReport "pp. 5-6, eqs. (9)-(12)"
        "invert the trapped-population equation" .reconstructedStep]
  | .stateEndpointCompatibility =>
      [originalReport "p. 6" "retain the endpoint condition"]
  | .requireNonnegativeDistribution =>
      [originalReport "p. 6" "require a nonnegative distribution"]
  | .supplyLegitimacyBridge =>
      [originalReport "pp. 5-6"
        "connect the inversion to a legitimate self-consistent solution"
        .reconstructedStep]
  | .deriveInverseResult =>
      [originalReport "pp. 5-6" "state the qualified inverse construction"]
  | .retainInversePopulationFormula =>
      [originalReport "p. 5, eqs. (9)-(11)"
        "retain the literal trapped-density integral and inversion formulas",
      originalReport "p. 6, first paragraph"
        "retain the endpoint condition alongside the inversion formulas"]
  | .retainInverseEquationTwelveFormula =>
      [originalReport "p. 6, eq. (12)"
        "retain the literal substituted three-term inversion formula"]
  | .stateIntervalSetup =>
      [originalReport "pp. 6-7" "partition monotone potential intervals"]
  | .supplyArbitraryCalculation =>
      [originalReport "pp. 6-8"
        "extend distributions and construct profiles" .reconstructedStep]
  | .retainNondissipativeFrontScope =>
      [originalReport "p. 7" "retain the absence of dissipation"]
  | .interpretDispersionFreedom =>
      [originalReport "pp. 7-8" "infer absence of usual dispersion"]
  | .deriveArbitraryResult =>
      [originalReport "pp. 6-8" "assemble the qualified wave family"]
  | .stateSmallAmplitudeSetup =>
      [originalReport "p. 9 and p. 19, note 7"
        "select the small-amplitude regime and analytic passing distribution"]
  | .supplySmallAmplitudeCalculation =>
      [originalReport "pp. 9-12 and appendix"
        "derive the half-integral expansion" .reconstructedStep]
  | .assessRegularLinearization =>
      [originalReport "pp. 9-10"
        "compare exact and conventional expansions"]
  | .deriveSmallAmplitudeResult =>
      [originalReport "pp. 9-10" "state the linearization obstruction"]
  | .supplyMomentCalculation =>
      [originalReport "pp. 10-13, eqs. (14)-(21)"
        "retain the density-only trapped correction, density-fixed delta coefficient, and resulting first-order match of all moments"
        .reconstructedStep]
  | .interpretSingularSurrogate =>
      [originalReport "p. 13" "identify the trapped-particle source"]
  | .deriveSingularResult =>
      [originalReport "pp. 12-13" "retain representation and damping scope"]
  | .transformToLaboratoryFrame =>
      [originalReport "p. 13" "apply the Galilean replacement"]
  | .retainOpenPhysicalExistence =>
      [originalReport "abstract and pp. 13-14"
        "leave collisions and stability unresolved"]
  | .deriveScopeResult =>
      [originalReport "pp. 13-14"
        "separate laboratory travel from actual-plasma existence"]
  | .assembleCompleteResult =>
      [originalReport "abstract and pp. 1-14"
        "collect the paper routes without erasing restrictions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def orbitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .orbitAndTrapping, kind := .collisionlessEnergyOrbitPopulation,
    dependsOn := [],
    steps := [.stateWaveFrameSetup, .retainPrintedWaveFrameEquations,
      .supplyOrbitCalculation,
      .deriveOrbitResult],
    outputs := [.orbitResult] }

def directRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .directPotentialConstruction,
    kind := .prescribedDistributionQuadrature,
    dependsOn := [.orbitAndTrapping],
    steps := [.stateDirectSetup, .supplyDirectCalculation,
      .deriveDirectResult, .retainDirectPotentialFormula],
    outputs := [.directFormula, .directResult] }

def inverseRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .inversePopulationConstruction,
    kind := .prescribedProfileTrappedPopulation,
    dependsOn := [.orbitAndTrapping],
    steps := [.stateInverseSetup, .supplyInverseCalculation,
      .stateEndpointCompatibility, .requireNonnegativeDistribution,
      .supplyLegitimacyBridge, .deriveInverseResult,
      .retainInversePopulationFormula,
      .retainInverseEquationTwelveFormula],
    outputs := [.inverseFormula, .inverseEquationTwelve, .inverseResult] }

def arbitraryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .arbitraryWaveConstruction,
    kind := .disconnectedRegionWaveformConstruction,
    dependsOn := [.inversePopulationConstruction],
    steps := [.stateIntervalSetup, .supplyArbitraryCalculation,
      .retainNondissipativeFrontScope, .interpretDispersionFreedom,
      .deriveArbitraryResult],
    outputs := [.arbitraryResult] }

def smallRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .smallAmplitudeObstruction,
    kind := .halfIntegralLinearizationObstruction,
    dependsOn := [.inversePopulationConstruction],
    steps := [.stateSmallAmplitudeSetup,
      .supplySmallAmplitudeCalculation, .assessRegularLinearization,
      .deriveSmallAmplitudeResult],
    outputs := [.smallResult] }

def singularRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singularMomentSurrogate,
    kind := .momentMatchedSingularRepresentation,
    dependsOn := [.smallAmplitudeObstruction],
    steps := [.supplyMomentCalculation, .interpretSingularSurrogate,
      .deriveSingularResult],
    outputs := [.singularResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .laboratoryAndPhysicalScope,
    kind := .galileanTravelWithOpenExistence,
    dependsOn := [.arbitraryWaveConstruction, .singularMomentSurrogate],
    steps := [.transformToLaboratoryFrame,
      .retainOpenPhysicalExistence, .deriveScopeResult],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completeScopedAssessment,
    dependsOn := [.orbitAndTrapping, .directPotentialConstruction,
      .inversePopulationConstruction, .arbitraryWaveConstruction,
      .smallAmplitudeObstruction, .singularMomentSurrogate,
      .laboratoryAndPhysicalScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [orbitRoute, directRoute, inverseRoute, arbitraryRoute, smallRoute,
    singularRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Bernstein-Greene-Kruskal exact nonlinear plasma-wave argument (1957)"
    sources :=
      [originalReport "abstract and pp. 1-19"
        "complete original Project Matterhorn report"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    orbitRoute.dependsOn = [] ∧
      directRoute.dependsOn = [.orbitAndTrapping] ∧
      inverseRoute.dependsOn = [.orbitAndTrapping] ∧
      arbitraryRoute.dependsOn = [.inversePopulationConstruction] ∧
      smallRoute.dependsOn = [.inversePopulationConstruction] ∧
      singularRoute.dependsOn = [.smallAmplitudeObstruction] ∧
      scopeRoute.dependsOn =
        [.arbitraryWaveConstruction, .singularMomentSurrogate] ∧
      completeRoute.dependsOn =
        [.orbitAndTrapping, .directPotentialConstruction,
          .inversePopulationConstruction, .arbitraryWaveConstruction,
          .smallAmplitudeObstruction, .singularMomentSurrogate,
          .laboratoryAndPhysicalScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds orbitRoute = [] ∧
      routedArgument.routeDependencyIds directRoute =
        [.orbitAndTrapping] ∧
      routedArgument.routeDependencyIds inverseRoute =
        [.orbitAndTrapping] ∧
      routedArgument.routeDependencyIds arbitraryRoute =
        [.inversePopulationConstruction, .orbitAndTrapping] ∧
      routedArgument.routeDependencyIds smallRoute =
        [.inversePopulationConstruction, .orbitAndTrapping] ∧
      routedArgument.routeDependencyIds singularRoute =
        [.smallAmplitudeObstruction, .inversePopulationConstruction,
          .orbitAndTrapping] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.arbitraryWaveConstruction, .singularMomentSurrogate,
          .inversePopulationConstruction, .smallAmplitudeObstruction,
          .orbitAndTrapping] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.orbitAndTrapping, .directPotentialConstruction,
          .inversePopulationConstruction, .arbitraryWaveConstruction,
          .smallAmplitudeObstruction, .singularMomentSurrogate,
          .laboratoryAndPhysicalScope] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    orbitRoute.outputs = [.orbitResult] ∧
      directRoute.outputs = [.directFormula, .directResult] ∧
      inverseRoute.outputs =
        [.inverseFormula, .inverseEquationTwelve, .inverseResult] ∧
      arbitraryRoute.outputs = [.arbitraryResult] ∧
      smallRoute.outputs = [.smallResult] ∧
      singularRoute.outputs = [.singularResult] ∧
      scopeRoute.outputs = [.scopeResult] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateWaveFrameSetup =
        some ([], .waveFrameSetup) ∧
      argument.stepRule? .supplyOrbitCalculation =
        some ([], .orbitCalculation) ∧
      argument.stepRule? .stateDirectSetup =
        some ([], .directSetup) ∧
      argument.stepRule? .supplyDirectCalculation =
        some ([], .directCalculation) ∧
      argument.stepRule? .stateInverseSetup =
        some ([], .inverseSetup) ∧
      argument.stepRule? .supplyInverseCalculation =
        some ([], .inverseCalculation) ∧
      argument.stepRule? .stateEndpointCompatibility =
        some ([], .endpointCondition) ∧
      argument.stepRule? .requireNonnegativeDistribution =
        some ([], .nonnegativeCondition) ∧
      argument.stepRule? .supplyLegitimacyBridge =
        some ([], .physicalLegitimacy) ∧
      argument.stepRule? .stateIntervalSetup =
        some ([], .intervalSetup) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyArbitraryCalculation =
        some ([], .arbitraryCalculation) ∧
      argument.stepRule? .retainNondissipativeFrontScope =
        some ([], .frontScope) ∧
      argument.stepRule? .interpretDispersionFreedom =
        some ([], .dispersionScope) ∧
      argument.stepRule? .stateSmallAmplitudeSetup =
        some ([], .smallSetup) ∧
      argument.stepRule? .supplySmallAmplitudeCalculation =
        some ([], .smallCalculation) ∧
      argument.stepRule? .assessRegularLinearization =
        some ([], .regularAssessment) ∧
      argument.stepRule? .supplyMomentCalculation =
        some ([], .momentCalculation) ∧
      argument.stepRule? .interpretSingularSurrogate =
        some ([], .singularInterpretation) ∧
      argument.stepRule? .transformToLaboratoryFrame =
        some ([], .laboratoryCalculation) ∧
      argument.stepRule? .retainOpenPhysicalExistence =
        some ([], .existenceAssessment) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainPrintedWaveFrameEquations =
        some ([.waveFrameSetup], .waveFrameFormula) ∧
      argument.stepRule? .deriveOrbitResult =
        some ([.waveFrameSetup, .waveFrameFormula, .orbitCalculation],
          .orbitResult) ∧
      argument.stepRule? .deriveDirectResult =
        some ([.orbitResult, .directSetup, .directCalculation],
          .directResult) ∧
      argument.stepRule? .retainDirectPotentialFormula =
        some ([.directResult], .directFormula) ∧
      argument.stepRule? .deriveInverseResult =
        some ([.orbitResult, .inverseSetup, .inverseCalculation,
          .endpointCondition, .nonnegativeCondition,
          .physicalLegitimacy], .inverseResult) ∧
      argument.stepRule? .retainInversePopulationFormula =
        some ([.inverseResult], .inverseFormula) ∧
      argument.stepRule? .retainInverseEquationTwelveFormula =
        some ([.inverseResult], .inverseEquationTwelve) ∧
      argument.stepRule? .deriveArbitraryResult =
        some ([.inverseResult, .intervalSetup, .arbitraryCalculation,
          .frontScope, .dispersionScope], .arbitraryResult) ∧
      argument.stepRule? .deriveSmallAmplitudeResult =
        some ([.inverseResult, .smallSetup, .smallCalculation,
          .regularAssessment], .smallResult) ∧
      argument.stepRule? .deriveSingularResult =
        some ([.smallResult, .momentCalculation,
          .singularInterpretation], .singularResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.arbitraryResult, .singularResult,
          .laboratoryCalculation, .existenceAssessment], .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.orbitResult, .directResult, .inverseResult,
          .arbitraryResult, .smallResult, .singularResult,
          .scopeResult], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveDirectResult =
        some ([.orbitResult, .directSetup, .directCalculation],
          .directResult) ∧
      argument.stepRule? .deriveInverseResult =
        some ([.orbitResult, .inverseSetup, .inverseCalculation,
          .endpointCondition, .nonnegativeCondition,
          .physicalLegitimacy], .inverseResult) ∧
      argument.stepRule? .deriveArbitraryResult =
        some ([.inverseResult, .intervalSetup, .arbitraryCalculation,
          .frontScope, .dispersionScope], .arbitraryResult) ∧
      argument.stepRule? .deriveSmallAmplitudeResult =
        some ([.inverseResult, .smallSetup, .smallCalculation,
          .regularAssessment], .smallResult) ∧
      argument.stepRule? .deriveSingularResult =
        some ([.smallResult, .momentCalculation,
          .singularInterpretation], .singularResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.arbitraryResult, .singularResult,
          .laboratoryCalculation, .existenceAssessment],
          .scopeResult) := by
  native_decide

theorem inverse_result_retains_nonnegativity_requirement :
    argument.ClaimReliesOnJustification
      .inverseResult .physicalPrinciple := by
  decide

theorem arbitrary_result_retains_interpretive_dispersion_bridge :
    argument.ClaimReliesOnJustification
      .arbitraryResult .interpretiveInference := by
  decide

theorem singular_result_retains_controlled_approximation_and_interpretation :
    argument.ClaimReliesOnJustification
        .singularResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .singularResult .interpretiveInference := by
  decide

theorem scope_result_retains_open_physical_obligation :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

theorem complete_result_retains_physics_approximation_interpretation_and_open_scope :
    argument.ClaimReliesOnJustification
        .completeResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
            .completeResult .interpretiveInference ∧
          argument.ClaimReliesOnJustification
            .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.BernsteinGreeneKruskal1957
