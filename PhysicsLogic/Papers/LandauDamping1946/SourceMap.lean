import PhysicsLogic.Logic.Route

/-!
# Landau 1946 Source Map

Auxiliary provenance, paper order, and epistemic classification for Landau's
*On the Vibrations of the Electronic Plasma*. Proposition-valued plasma
physics lives in `PhysicsLogic.Papers.LandauDamping1946`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Logic

inductive Atom where
  | collisionlessSetup
  | normalModeAssessment
  | normalModeResult
  | laplaceCalculation
  | operationalTransformFormula
  | initialValueResult
  | entireDatumSetup
  | analyticContinuationCalculation
  | analyticContinuationResult
  | fieldDampingCalculation
  | fieldDampingResult
  | longWaveSetup
  | reusedVlasovFrequency
  | longWaveCalculation
  | longWaveResult
  | shortWaveSetup
  | shortWaveCalculation
  | shortWaveResult
  | regularityDistributionCalculation
  | regularityDistributionResult
  | fieldDistributionSeparation
  | halfSpaceSetup
  | causalHalfSpaceCalculation
  | causalHalfSpaceResult
  | penetrationCalculation
  | generalNumericalScope
  | externalPenetrationResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | collisionlessSetup
  | normalAssessment
  | normalResult
  | laplaceCalculation
  | operationalFormula
  | initialResult
  | entireDatum
  | analyticCalculation
  | analyticResult
  | dampingCalculation
  | dampingResult
  | longSetup
  | vlasovFrequency
  | longCalculation
  | longResult
  | shortSetup
  | shortCalculation
  | shortResult
  | regularityCalculation
  | regularityResult
  | separationResult
  | halfSpaceSetup
  | causalCalculation
  | causalResult
  | penetrationCalculation
  | numericalScope
  | penetrationResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateCollisionlessSetup
  | assessNormalModes
  | deriveNormalResult
  | supplyLaplaceCalculation
  | retainOperationalFormula
  | deriveInitialResult
  | stateEntireDatum
  | supplyAnalyticCalculation
  | deriveAnalyticResult
  | supplyDampingCalculation
  | deriveDampingResult
  | stateLongWaveSetup
  | importVlasovFrequency
  | supplyLongWaveCalculation
  | deriveLongWaveResult
  | stateShortWaveSetup
  | supplyShortWaveCalculation
  | deriveShortWaveResult
  | supplyRegularityCalculation
  | deriveRegularityResult
  | deriveFieldDistributionSeparation
  | stateHalfSpaceSetup
  | supplyCausalCalculation
  | deriveCausalResult
  | supplyPenetrationCalculation
  | retainGeneralNumericalScope
  | derivePenetrationResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | normalModeInsufficiency
  | initialValueSolution
  | analyticContinuation
  | collectiveFieldDamping
  | longWavelength
  | shortWavelength
  | regularityAndDistribution
  | causalHalfSpace
  | penetrationAsymptotics
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | collisionlessNormalModeCritique
  | laplaceInitialValueEvolution
  | complexContourDeformation
  | collectivePoleDamping
  | importedFrequencyLongWaveApproximation
  | shortWaveAsymptotics
  | regularityAndDynamicalLevelSeparation
  | causalBoundaryPrescription
  | spatialPenetrationAsymptotics
  | completeScopedAssessment
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "L. Landau, On the Vibrations of the Electronic Plasma, Journal of Physics (USSR) 10 (1946), 25-34"
    locator := "Journal of Physics " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .collisionlessSetup .collisionlessSetup .setupPremise
      [originalPaper "pp. 25-26, eqs. (1)-(5), (11)"
        "hold ions fixed, neglect electron collisions, linearize around the normalized homogeneous Maxwellian, retain the signed electron charge and actual kinetic and Poisson equations, and separate spatial Fourier components"],
    paperClaim .normalAssessment .normalModeAssessment .intermediate
      [originalPaper "pp. 25-26"
        "diagnose the divergent velocity integral, reject the arbitrary principal-value prescription, note nonuniqueness of frequency at fixed wave vector, and require arbitrary initial data"],
    paperClaim .normalResult .normalModeResult .mainConclusion
      [originalPaper "p. 26"
        "conclude that the normal-mode treatment is insufficient for the general initial-value problem"
        .normalizedStatement],

    paperClaim .laplaceCalculation .laplaceCalculation .intermediate
      [originalPaper "pp. 26-27, eqs. (4)-(10)"
        "apply the actual one-sided transform to the same initial Fourier datum and equilibrium, derive (8)-(9), and compare inverse limits on a common positive zero-free contour; the initial endpoint and retarded response remain explicit, separate conditions"
        .reconstructedStep],
    paperClaim .operationalFormula .operationalTransformFormula .intermediate
      [originalPaper "p. 26, eqs. (6)-(10)"
        "retain the one-sided transform, vertical inverse contour, transformed distribution, three-dimensional potential fraction, and longitudinal u = v_x reduction as displayed complex-valued equations in the raw right-half-plane domain",
       originalPaper "p. 26, eq. (7) and the initial-value definition above eq. (4)"
        "interpret the improper inverse as a limit of finite vertical contours at positive times, with integrability and prescribed initial data separate; an endpoint half-value rule is a diagnostic reconstruction, not a statement printed by Landau"
        .reconstructedStep],
    paperClaim .initialResult .initialValueResult .mainConclusion
      [originalPaper "p. 26, eqs. (8)-(10)"
        "derive a unique admissible selected Fourier-mode state and its actual electric field from the source equations and reconstruction domains, with an existence witness and retarded initial-data dependence; this is not global PDE well-posedness or determination of unrepresented spatial modes"
        .normalizedStatement],

    paperClaim .entireDatum .entireDatumSetup .setupPremise
      [originalPaper "pp. 26-27, following eq. (11)"
        "require an everywhere analytic complex extension of the actual transverse-integrated initial datum, with the operational reduced g equal to that marginal"
        .normalizedStatement],
    paperClaim .analyticCalculation .analyticContinuationCalculation
      .intermediate
      [originalPaper "pp. 26-27, eqs. (11)-(12)"
        "continue the transformed potential by deforming the velocity contour below the moving pole and shift the inverse-transform contour left"
        .reconstructedStep],
    paperClaim .analyticResult .analyticContinuationResult .mainConclusion
      [originalPaper "p. 27"
        "reduce late-time behavior to the singularity nearest the imaginary axis"
        .normalizedStatement],

    paperClaim .dampingCalculation .fieldDampingCalculation .intermediate
      [originalPaper "p. 27, eqs. (12)-(13)"
        "locate the relevant field poles in the left half-plane, retain the contour estimate and gamma = -Re(p), and derive decay of the actual Fourier potential and its electric-field gradient"
        .reconstructedStep],
    paperClaim .dampingResult .fieldDampingResult .mainConclusion
      [originalPaper "pp. 27-28"
        "find damping of the electric potential and field, in qualitative contrast with the principal-value normal-mode result"],

    paperClaim .longSetup .longWaveSetup .setupPremise
      [originalPaper "p. 28, eqs. (15)-(17)"
        "select the source's ka much less than one regime; the formal ka less than one branch selector is not an accuracy bound"
        .normalizedStatement],
    paperClaim .vlasovFrequency .reusedVlasovFrequency .intermediate
      [originalPaper "p. 28, following eq. (15)"
        "omit the detailed frequency calculation because it coincides with Vlasov's first-paper calculation while retaining value-level equation (16)"],
    paperClaim .longCalculation .longWaveCalculation .intermediate
      [originalPaper "p. 28, eqs. (15)-(17)"
        "calculate the value-level equation (17) decrement estimate with omega_0 and a fixed by n, e, m, and thermal energy; expose suppression of the actual real-k function at k tending to zero from above as an explicit mathematical input, not an exact target-field envelope"
        .reconstructedStep],
    paperClaim .longResult .longWaveResult .mainConclusion
      [originalPaper "p. 28"
        "retain the qualified long-wave frequency and decrement estimates, bind the selected values to actual real-k families, and derive small relative damping from suppression as k tends to zero from above; neither a global converse nor target-field error control follows"
        .normalizedStatement],

    paperClaim .shortSetup .shortWaveSetup .setupPremise
      [originalPaper "pp. 28-29"
        "pass separately to the opposite large-wave-number asymptotic regime"],
    paperClaim .shortCalculation .shortWaveCalculation .intermediate
      [originalPaper "pp. 28-29, eqs. (18)-(20)"
        "retain equation (19)'s xi definition and xi exp(xi^2/2) = (ka)^2/sqrt(2 pi); the complex phase admits all positive odd multiples of pi, while the source's separate nearest-root calculation selects pi and yields equation (20)'s omega = pi v_th k/xi and gamma = v_th k xi; expose auxiliary-function limits at fixed Maxwellian parameters as explicit mathematical inputs"
        .reconstructedStep],
    paperClaim .shortResult .shortWaveResult .mainConclusion
      [originalPaper "p. 29"
        "retain the explicit equation-(19) auxiliary parameter and equation-(20) frequency/decrement estimates as actual real-k families; derive growth, scaled limits, and eventual decrement dominance at k tending to infinity, not at every ka greater than one; the coefficient 4/pi refines the implicit approximate equation's logarithmic ratio and is not a literal source statement or an exact-root accuracy claim"
        .reconstructedStep],

    paperClaim .regularityCalculation .regularityDistributionCalculation
      .intermediate
      [originalPaper "p. 29, final paragraphs of section 1 and unnumbered marginal formulas"
        "separate the source's nonsmooth-data field claim from the actual transverse-integrated distribution's Laplace quotient and moving-pole asymptote; expose regular numerator, nonzero residue, and vanishing remainder conditions"
        .reconstructedStep],
    paperClaim .regularityResult .regularityDistributionResult
      .mainConclusion
      [originalPaper "p. 29"
        "retain independent regularity-sensitive field behavior and a persistent marginal phase when its coefficient is nonzero; a nonzero frequency is needed to call that phase an oscillation"
        .normalizedStatement],
    paperClaim .separationResult .fieldDistributionSeparation
      .mainConclusion
      [originalPaper "p. 29, unnumbered marginal formulas"
        "distinguish the actual decaying electric field from the nondecaying longitudinal marginal at a selected velocity with uncancelled residue"
        .normalizedStatement],

    paperClaim .halfSpaceSetup .halfSpaceSetup .setupPremise
      [originalPaper "pp. 30-31, eqs. (22)-(26)"
        "pose longitudinal monochromatic-field penetration with equation (24) epsilon = 1 - omega_0^2/omega^2, equation (25) E(infinity) = E_0/epsilon, the exact nonzero wall field, and equation (26) f(u,0) = f(-u,0) for an ideal reflecting wall"],
    paperClaim .causalCalculation .causalHalfSpaceCalculation .intermediate
      [originalPaper "pp. 31-32, eqs. (27)-(41)"
        "give frequency a positive imaginary part, retain equation (35)'s odd field correction away from its discontinuous wall, equation (37)'s Fourier integral, equation (39)'s below-pole contour for k > 0 and above-pole contour for k < 0, and equation (41) K_0 = 1 - epsilon"
        .reconstructedStep],
    paperClaim .causalResult .causalHalfSpaceResult .mainConclusion
      [originalPaper "p. 32, eqs. (35), (37), (39), and (41)"
        "obtain the source-exact odd extension, prescribed complex Fourier profile, sign-dependent resonant contour, and zero-wave-number dielectric identity"],

    paperClaim .penetrationCalculation .penetrationCalculation .intermediate
      [originalPaper "pp. 33-34, eqs. (44)-(46)"
        "retain equation (44)'s x^(2/3) stretched attenuation and complex periodic phase, equation (45)'s real negative-epsilon exponential profile below the plasma frequency, and equation (46)'s positive-epsilon oscillatory profile and exp(-3/(2 epsilon)) spatial decrement above the plasma frequency"
        .reconstructedStep],
    paperClaim .numericalScope .generalNumericalScope .intermediate
      [originalPaper "p. 33, following eq. (43)"
        "state that complete evaluation of the general field integral can only be carried out numerically"],
    paperClaim .penetrationResult .externalPenetrationResult
      .mainConclusion
      [originalPaper "pp. 33-34, eqs. (44)-(46)"
        "obtain the actual stretched-exponential far profile, separate sub- and super-plasma-frequency dielectric branches, monotone versus damped-oscillatory profiles, the positive spatial decrement, the explicitly incorrect approximate wall value, and deferred general numerical evaluation"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "pp. 25-34"
        "combine the collisionless initial-value, field-damping, regularity, and external-field penetration results with their stated qualifications"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateCollisionlessSetup, premises := [],
      conclusion := .collisionlessSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessNormalModes, premises := [],
      conclusion := .normalAssessment, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveNormalResult,
      premises := [.collisionlessSetup, .normalAssessment],
      conclusion := .normalResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyLaplaceCalculation, premises := [],
      conclusion := .laplaceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainOperationalFormula,
      premises := [.normalResult, .laplaceCalculation],
      conclusion := .operationalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveInitialResult,
      premises := [.normalResult, .laplaceCalculation],
      conclusion := .initialResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateEntireDatum, premises := [],
      conclusion := .entireDatum, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAnalyticCalculation,
      premises := [],
      conclusion := .analyticCalculation, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveAnalyticResult,
      premises := [.initialResult, .entireDatum, .analyticCalculation],
      conclusion := .analyticResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyDampingCalculation, premises := [],
      conclusion := .dampingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDampingResult,
      premises := [.analyticResult, .dampingCalculation],
      conclusion := .dampingResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateLongWaveSetup, premises := [],
      conclusion := .longSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .importVlasovFrequency, premises := [],
      conclusion := .vlasovFrequency, inference := .transport,
      justification := .importedResult },
    { id := .supplyLongWaveCalculation,
      premises := [],
      conclusion := .longCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveLongWaveResult,
      premises := [.dampingResult, .longSetup, .vlasovFrequency,
        .longCalculation],
      conclusion := .longResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateShortWaveSetup, premises := [],
      conclusion := .shortSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyShortWaveCalculation,
      premises := [],
      conclusion := .shortCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveShortWaveResult,
      premises := [.dampingResult, .shortSetup, .shortCalculation],
      conclusion := .shortResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyRegularityCalculation,
      premises := [],
      conclusion := .regularityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRegularityResult,
      premises := [.dampingResult, .initialResult, .regularityCalculation],
      conclusion := .regularityResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveFieldDistributionSeparation,
      premises := [.dampingResult, .regularityResult],
      conclusion := .separationResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateHalfSpaceSetup, premises := [],
      conclusion := .halfSpaceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCausalCalculation, premises := [],
      conclusion := .causalCalculation, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveCausalResult,
      premises := [.halfSpaceSetup, .causalCalculation],
      conclusion := .causalResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyPenetrationCalculation, premises := [],
      conclusion := .penetrationCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainGeneralNumericalScope, premises := [],
      conclusion := .numericalScope, inference := .obstruction,
      justification := .deferredCalculation },
    { id := .derivePenetrationResult,
      premises := [.causalResult, .penetrationCalculation, .numericalScope],
      conclusion := .penetrationResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.normalResult, .initialResult, .analyticResult,
        .dampingResult, .longResult, .shortResult, .regularityResult,
        .causalResult, .penetrationResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateCollisionlessSetup =>
      [originalPaper "pp. 25-26, eqs. (1)-(3)"
        "state the collisionless linearized Fourier-component problem"]
  | .assessNormalModes =>
      [originalPaper "pp. 25-26"
        "identify the normal-mode integral and initial-data defects"]
  | .deriveNormalResult =>
      [originalPaper "p. 26"
        "replace the normal-mode problem by the arbitrary initial-value problem"]
  | .supplyLaplaceCalculation =>
      [originalPaper "pp. 26-27, eqs. (4)-(10)"
        "supply the actual time transforms, integration-by-parts identity, integrated kinetic and Poisson equations, integrability domains, inverse-contour limit, and transverse reduction; derive the operational quotient formulas from these lower inputs" .reconstructedStep]
  | .retainOperationalFormula =>
      [originalPaper "p. 26, eqs. (6)-(10)"
        "retain the one-sided transform, inverse contour, transformed distribution, and both potential fractions from the checked initial-value calculation"]
  | .deriveInitialResult =>
      [originalPaper "p. 26, eqs. (8)-(10)"
        "read the distribution and potential from the transformed solution"]
  | .stateEntireDatum =>
      [originalPaper "pp. 26-27" "assume an entire extension of the actual reduced initial datum"
        .normalizedStatement]
  | .supplyAnalyticCalculation =>
      [originalPaper "pp. 27-28, eqs. (11)-(12)"
        "deform both velocity and inverse-transform contours"
        .reconstructedStep]
  | .deriveAnalyticResult =>
      [originalPaper "p. 28" "select the nearest late-time singularity"]
  | .supplyDampingCalculation =>
      [originalPaper "pp. 28-29, eqs. (13)-(14)"
        "locate the zeros and calculate the decrement" .reconstructedStep]
  | .deriveDampingResult =>
      [originalPaper "p. 29" "state the qualitatively new field damping"]
  | .stateLongWaveSetup =>
      [originalPaper "p. 28" "state the long-wave validity regime"]
  | .importVlasovFrequency =>
      [originalPaper "p. 28, following eq. (15)"
        "reuse Vlasov's frequency calculation and retain equation (16)"]
  | .supplyLongWaveCalculation =>
      [originalPaper "p. 28, eqs. (15)-(17)"
        "calculate the equation (17) long-wave decrement and expose suppression of its actual k-dependent family as a mathematical input"
        .reconstructedStep]
  | .deriveLongWaveResult =>
      [originalPaper "p. 28"
        "combine frequency, decrement, and validity, deriving actual small-k limits without a converse from small damping to validity" .reconstructedStep]
  | .stateShortWaveSetup =>
      [originalPaper "pp. 28-29" "select the large-wave-number regime"]
  | .supplyShortWaveCalculation =>
      [originalPaper "pp. 28-29, eqs. (18)-(20)"
        "calculate equation (19)'s implicit xi relation and its auxiliary asymptotics, retaining the separate nearest-root selection of the first odd phase" .reconstructedStep]
  | .deriveShortWaveResult =>
      [originalPaper "p. 29"
        "derive equation (20) from equation (19) and the selected principal phase, then derive eventual large-k decrement dominance and actual observable limits from the auxiliary-function analysis" .reconstructedStep]
  | .supplyRegularityCalculation =>
      [originalPaper "p. 29, final paragraphs of section 1 and unnumbered marginal formulas"
        "supply independent initial-singularity and moving-pole calculations"
        .reconstructedStep]
  | .deriveRegularityResult =>
      [originalPaper "p. 30"
        "retain regularity-sensitive field behavior separately from persistent velocity-space oscillation"]
  | .deriveFieldDistributionSeparation =>
      [originalPaper "p. 30, eq. (21)"
        "separate collective damping from distribution damping"
        .reconstructedStep]
  | .stateHalfSpaceSetup =>
      [originalPaper "pp. 30-31, eqs. (22)-(26)"
        "state the longitudinal half-space boundary problem"]
  | .supplyCausalCalculation =>
      [originalPaper "pp. 31-32, eqs. (27)-(34)"
        "use the positive-imaginary-frequency prescription and Fourier solution"
        .reconstructedStep]
  | .deriveCausalResult =>
      [originalPaper "p. 32" "fix the resonant contour and finite solution"]
  | .supplyPenetrationCalculation =>
      [originalPaper "pp. 32-34, eqs. (35)-(44)"
        "derive far and near-resonance asymptotics" .reconstructedStep]
  | .retainGeneralNumericalScope =>
      [originalPaper "p. 32" "retain the need for general numerical evaluation"]
  | .derivePenetrationResult =>
      [originalPaper "pp. 32-34" "combine the distinct spatial regimes"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 25-34"
        "collect both sections without erasing their qualifications"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def normalModeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .normalModeInsufficiency,
    kind := .collisionlessNormalModeCritique,
    dependsOn := [],
    steps := [.stateCollisionlessSetup, .assessNormalModes,
      .deriveNormalResult],
    outputs := [.normalResult] }

def initialValueRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .initialValueSolution, kind := .laplaceInitialValueEvolution,
    dependsOn := [.normalModeInsufficiency],
    steps := [.supplyLaplaceCalculation, .retainOperationalFormula,
      .deriveInitialResult],
    outputs := [.operationalFormula, .initialResult] }

def analyticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .analyticContinuation, kind := .complexContourDeformation,
    dependsOn := [.initialValueSolution],
    steps := [.stateEntireDatum, .supplyAnalyticCalculation,
      .deriveAnalyticResult],
    outputs := [.analyticResult] }

def dampingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .collectiveFieldDamping, kind := .collectivePoleDamping,
    dependsOn := [.analyticContinuation],
    steps := [.supplyDampingCalculation, .deriveDampingResult],
    outputs := [.dampingResult] }

def longWaveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .longWavelength,
    kind := .importedFrequencyLongWaveApproximation,
    dependsOn := [.collectiveFieldDamping],
    steps := [.stateLongWaveSetup, .importVlasovFrequency,
      .supplyLongWaveCalculation, .deriveLongWaveResult],
    outputs := [.longResult] }

def shortWaveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .shortWavelength, kind := .shortWaveAsymptotics,
    dependsOn := [.collectiveFieldDamping],
    steps := [.stateShortWaveSetup, .supplyShortWaveCalculation,
      .deriveShortWaveResult],
    outputs := [.shortResult] }

def regularityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regularityAndDistribution,
    kind := .regularityAndDynamicalLevelSeparation,
    dependsOn := [.collectiveFieldDamping, .initialValueSolution],
    steps := [.supplyRegularityCalculation, .deriveRegularityResult,
      .deriveFieldDistributionSeparation],
    outputs := [.regularityResult, .separationResult] }

def halfSpaceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .causalHalfSpace, kind := .causalBoundaryPrescription,
    dependsOn := [],
    steps := [.stateHalfSpaceSetup, .supplyCausalCalculation,
      .deriveCausalResult],
    outputs := [.causalResult] }

def penetrationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .penetrationAsymptotics,
    kind := .spatialPenetrationAsymptotics,
    dependsOn := [.causalHalfSpace],
    steps := [.supplyPenetrationCalculation, .retainGeneralNumericalScope,
      .derivePenetrationResult],
    outputs := [.penetrationResult, .numericalScope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completeScopedAssessment,
    dependsOn := [.normalModeInsufficiency, .initialValueSolution,
      .analyticContinuation, .collectiveFieldDamping, .longWavelength,
      .shortWavelength, .regularityAndDistribution, .causalHalfSpace,
      .penetrationAsymptotics],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [normalModeRoute, initialValueRoute, analyticRoute, dampingRoute,
    longWaveRoute, shortWaveRoute, regularityRoute, halfSpaceRoute,
    penetrationRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Landau's collisionless plasma initial-value argument (1946)"
    sources :=
      [originalPaper "pp. 25-34" "complete original paper"]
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
    normalModeRoute.dependsOn = [] ∧
      initialValueRoute.dependsOn = [.normalModeInsufficiency] ∧
      analyticRoute.dependsOn = [.initialValueSolution] ∧
      dampingRoute.dependsOn = [.analyticContinuation] ∧
      longWaveRoute.dependsOn = [.collectiveFieldDamping] ∧
      shortWaveRoute.dependsOn = [.collectiveFieldDamping] ∧
      regularityRoute.dependsOn =
        [.collectiveFieldDamping, .initialValueSolution] ∧
      halfSpaceRoute.dependsOn = [] ∧
      penetrationRoute.dependsOn = [.causalHalfSpace] ∧
      completeRoute.dependsOn =
        [.normalModeInsufficiency, .initialValueSolution,
          .analyticContinuation, .collectiveFieldDamping,
          .longWavelength, .shortWavelength,
          .regularityAndDistribution, .causalHalfSpace,
          .penetrationAsymptotics] := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .assessNormalModes =
        some ([], .normalAssessment) ∧
      argument.stepRule? .supplyLaplaceCalculation =
        some ([], .laplaceCalculation) ∧
      argument.stepRule? .supplyAnalyticCalculation =
        some ([], .analyticCalculation) ∧
      argument.stepRule? .supplyDampingCalculation =
        some ([], .dampingCalculation) ∧
      argument.stepRule? .supplyLongWaveCalculation =
        some ([], .longCalculation) ∧
      argument.stepRule? .supplyShortWaveCalculation =
        some ([], .shortCalculation) ∧
      argument.stepRule? .supplyRegularityCalculation =
        some ([], .regularityCalculation) ∧
      argument.stepRule? .supplyCausalCalculation =
        some ([], .causalCalculation) ∧
      argument.stepRule? .supplyPenetrationCalculation =
        some ([], .penetrationCalculation) := by
  native_decide

/-- The printed equations (6)-(10) are retained from the checked normal-mode
result and one-sided transform calculation, not introduced as an unearned
operational-formula label. -/
theorem operational_formula_claim_depends_on_laplace_calculation :
    argument.stepRule? .retainOperationalFormula =
        some ([.normalResult, .laplaceCalculation], .operationalFormula) ∧
      argument.ClaimReliesOnStep
        .operationalFormula .supplyLaplaceCalculation := by
  native_decide

theorem local_setups_imports_and_scope_are_independent_hypotheses :
    argument.stepRule? .stateCollisionlessSetup =
        some ([], .collisionlessSetup) ∧
      argument.stepRule? .stateEntireDatum =
        some ([], .entireDatum) ∧
      argument.stepRule? .stateLongWaveSetup =
        some ([], .longSetup) ∧
      argument.stepRule? .importVlasovFrequency =
        some ([], .vlasovFrequency) ∧
      argument.stepRule? .stateShortWaveSetup =
        some ([], .shortSetup) ∧
      argument.stepRule? .stateHalfSpaceSetup =
        some ([], .halfSpaceSetup) ∧
      argument.stepRule? .retainGeneralNumericalScope =
        some ([], .numericalScope) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveNormalResult =
        some
          ([.collisionlessSetup, .normalAssessment], .normalResult) ∧
      argument.stepRule? .deriveInitialResult =
        some
          ([.normalResult, .laplaceCalculation], .initialResult) ∧
      argument.stepRule? .deriveAnalyticResult =
        some
          ([.initialResult, .entireDatum, .analyticCalculation],
            .analyticResult) ∧
      argument.stepRule? .deriveDampingResult =
        some
          ([.analyticResult, .dampingCalculation], .dampingResult) ∧
      argument.stepRule? .deriveLongWaveResult =
        some
          ([.dampingResult, .longSetup, .vlasovFrequency,
            .longCalculation],
            .longResult) ∧
      argument.stepRule? .deriveShortWaveResult =
        some
          ([.dampingResult, .shortSetup, .shortCalculation],
            .shortResult) ∧
      argument.stepRule? .deriveRegularityResult =
        some
          ([.dampingResult, .initialResult, .regularityCalculation],
            .regularityResult) ∧
      argument.stepRule? .deriveFieldDistributionSeparation =
        some
          ([.dampingResult, .regularityResult],
            .separationResult) ∧
      argument.stepRule? .deriveCausalResult =
        some
          ([.halfSpaceSetup, .causalCalculation], .causalResult) ∧
      argument.stepRule? .derivePenetrationResult =
        some
          ([.causalResult, .penetrationCalculation, .numericalScope],
            .penetrationResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some
          ([.normalResult, .initialResult, .analyticResult,
            .dampingResult, .longResult, .shortResult,
            .regularityResult, .causalResult, .penetrationResult],
            .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .initialResult .deriveNormalResult ∧
      argument.ClaimReliesOnStep
        .analyticResult .deriveInitialResult ∧
      argument.ClaimReliesOnStep
        .dampingResult .deriveAnalyticResult ∧
      argument.ClaimReliesOnStep
        .longResult .deriveDampingResult ∧
      argument.ClaimReliesOnStep
        .shortResult .deriveDampingResult ∧
      argument.ClaimReliesOnStep
        .regularityResult .deriveDampingResult ∧
      argument.ClaimReliesOnStep
        .regularityResult .deriveInitialResult ∧
      argument.ClaimReliesOnStep
        .separationResult .deriveRegularityResult ∧
      argument.ClaimReliesOnStep
        .penetrationResult .deriveCausalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .derivePenetrationResult := by
  native_decide

theorem long_wave_result_retains_imported_frequency :
    argument.ClaimReliesOnJustification
      .longResult .importedResult := by
  decide

theorem long_wave_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .longResult .controlledApproximation := by
  decide

theorem causal_result_retains_deformation_argument :
    argument.ClaimReliesOnJustification
      .causalResult .deformationArgument := by
  decide

theorem penetration_result_retains_deferred_numerical_evaluation :
    argument.ClaimReliesOnJustification
      .penetrationResult .deferredCalculation := by
  decide

theorem complete_result_retains_imported_approximate_deformation_and_deferred_scope :
    argument.ClaimReliesOnJustification
        .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
            .completeResult .deformationArgument ∧
          argument.ClaimReliesOnJustification
            .completeResult .deferredCalculation := by
  decide

end PhysicsLogic.Papers.LandauDamping1946
