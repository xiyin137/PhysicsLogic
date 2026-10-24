import PhysicsLogic.Logic.Route

/-!
# Anderson Localization 1958 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonLocalization1958

open PhysicsLogic.Logic

inductive Atom where
  | randomLatticeLocalSetup
  | equationOneAmplitudeEvolution
  | singleSiteInitialAmplitude
  | randomLatticeSetup
  | shortRangeFirstOrderLocalSetup
  | shortRangeFirstOrderSetup
  | firstOrderLocatorCalculation
  | firstOrderLocatorSourceFormula
  | firstOrderProbabilitySourceFormula
  | establishedTypicalFirstOrderNontransport
  | interactionRangeLocalSetup
  | interactionRangeSetup
  | interactionRangeCalculation
  | establishedShortRangeBoundary
  | highOrderPathLocalSetup
  | highOrderPathSetup
  | coherentReturnSeparationCalculation
  | multipleScatteringPathCalculation
  | establishedHighOrderPathConvergence
  | localizationInterpretationLocalSetup
  | localizationInterpretationSetup
  | localizationInterpretationCalculation
  | establishedProbabilisticLocalization
  | noDiffusionInterpretationCalculation
  | establishedShortRangeNoDiffusion
  | inverseCubeBoundaryLocalSetup
  | inverseCubeBoundarySetup
  | inverseCubeBoundaryCalculation
  | establishedInverseCubeQualifiedTransport
  | scopeAssessment
  | establishedQualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | localSetup
  | equationOne
  | singleSiteInitialAmplitude
  | setup
  | shortRangeLocalSetup
  | shortRangeSetup
  | firstOrderCalculation
  | firstOrderLocatorSourceFormula
  | firstOrderProbabilitySourceFormula
  | firstOrderResult
  | rangeLocalSetup
  | rangeSetup
  | rangeCalculation
  | rangeBoundary
  | highOrderLocalSetup
  | highOrderSetup
  | coherentSeparationCalculation
  | highOrderCalculation
  | highOrderResult
  | localizationLocalSetup
  | localizationSetup
  | localizationCalculation
  | localizationResult
  | noDiffusionCalculation
  | noDiffusionResult
  | inverseCubeLocalSetup
  | inverseCubeSetup
  | inverseCubeCalculation
  | inverseCubeResult
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | selectRandomLatticeLocalSetup
  | stateEquationOneAmplitudeEvolution
  | stateSingleSiteInitialAmplitude
  | assembleRandomLatticeSetup
  | selectShortRangeFirstOrderLocalSetup
  | assembleShortRangeFirstOrderSetup
  | calculateFirstOrderLocatorDistribution
  | retainFirstOrderLocatorSourceFormula
  | retainFirstOrderProbabilitySourceFormula
  | deriveTypicalFirstOrderNontransport
  | selectInteractionRangeLocalSetup
  | assembleInteractionRangeSetup
  | calculateInteractionRangeBoundary
  | deriveShortRangeBoundary
  | selectHighOrderPathLocalSetup
  | assembleHighOrderPathSetup
  | separateCoherentReturnsFromRealTransitions
  | calculateMultipleScatteringPaths
  | deriveHighOrderConvergence
  | selectLocalizationInterpretationLocalSetup
  | assembleLocalizationInterpretationSetup
  | interpretGreenFunctionConvergence
  | deriveProbabilisticLocalization
  | interpretLocalizationAsNoDiffusion
  | deriveShortRangeNoDiffusion
  | selectInverseCubeBoundaryLocalSetup
  | assembleInverseCubeBoundarySetup
  | calculateInverseCubeBoundary
  | deriveInverseCubeTransport
  | assessBathDensityAndCriterionScope
  | deriveQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | randomLatticeSetup
  | shortRangeRegimeSetup
  | typicalFirstOrderNontransport
  | interactionRangeBoundary
  | highOrderPathConvergence
  | probabilisticLocalization
  | shortRangeNoDiffusion
  | inverseCubeQualifiedTransport
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | isolatedRandomSiteModel
  | shortRangeInteractionRegime
  | locatorDistributionAndRareResonances
  | powerLawRangeThreshold
  | resummedNonrepeatingPathConvergence
  | greenFunctionLocalizationInterpretation
  | localizedStateToNoDiffusion
  | inverseCubeSlowTransport
  | modelAndApproximationScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "P. W. Anderson, Absence of Diffusion in Certain Random Lattices, Physical Review 109 (1958) 1492-1505"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .localSetup .randomLatticeLocalSetup .setupPremise
      [originalPaper "pp. 1492-1494, Secs. I-II"
        "select a three-dimensional site family whose positions may be regular or random, independent random site energies, a specified density, a single initially localized excitation, transfer matrix elements, and no external thermal reservoir",
       originalPaper "p. 1493, orthogonal site basis and Eq. (1)"
        "retain Hermitian transfer entries as explicit closed-Hamiltonian realization compatibility, not as an additional printed equation" .reconstructedStep],
    paperClaim .equationOne .equationOneAmplitudeEvolution .setupPremise
      [originalPaper "p. 1493, Sec. II, Eq. (1)"
        "state the frequency-unit site-amplitude dynamics i da_j/dt = E_j a_j + sum_(k != j) V_jk a_k for the actual amplitude after its preparation, retaining the mathematical domain of the hopping sum"],
    paperClaim .singleSiteInitialAmplitude .singleSiteInitialAmplitude
      .setupPremise
      [originalPaper "p. 1494, Sec. II, after Eq. (3)"
        "place one excitation on the selected site at t = 0, with a_0(0) = 1 and all other site amplitudes absent"
        .normalizedStatement],
    paperClaim .setup .randomLatticeSetup .intermediate
      [originalPaper "pp. 1492-1494, Secs. I-II"
        "attach equation (1) and the single-site initial datum to the selected random-lattice model"
        .reconstructedStep],
    paperClaim .shortRangeLocalSetup .shortRangeFirstOrderLocalSetup
      .setupPremise
      [originalPaper "pp. 1493-1495, Secs. I-II"
        "supply the short-range coupling tail and faster-than-inverse-cube condition independently of the already selected random lattice"],
    paperClaim .shortRangeSetup .shortRangeFirstOrderSetup .intermediate
      [originalPaper "pp. 1493-1495, Secs. I-II"
        "combine the selected random lattice with the faster-than-inverse-cube short-range regime"
        .reconstructedStep],

    paperClaim .firstOrderCalculation .firstOrderLocatorCalculation
      .intermediate
      [originalPaper "pp. 1494-1499, Secs. II-III, Eqs. (2)-(36)"
        "Laplace transform the amplitude equation, expand the self-energy, and calculate the first locator distribution"],
    paperClaim .firstOrderLocatorSourceFormula
      .firstOrderLocatorSourceFormula .intermediate
      [originalPaper "pp. 1495 and 1498, Secs. II-III, Eqs. (9), (11), and (28)"
        "retain Im V_0(s) = -s X(s) and X(s) = sum_(j != 0) |V_0j|^2 / (s^2 + E_j^2) before importing the probability distribution"
        .directStatement],
    paperClaim .firstOrderProbabilitySourceFormula
      .firstOrderProbabilitySourceFormula .intermediate
      [originalPaper "pp. 1498-1499, Sec. III, Eqs. (29)-(33)"
        "retain the Fourier density, characteristic-function exponent, radial-energy integral, small-x approximation, and large-X heavy-tail density before using finite typical behavior and divergent mean"
        .directStatement,
       originalPaper "p. 1498, Sec. III, Eqs. (32)-(33)"
        "retain the fixed Gamma(1/2) = sqrt(pi) coefficient in both the small-x exponent and the large-X rare-resonance suppression"
        .normalizedStatement],
    paperClaim .firstOrderResult
      .establishedTypicalFirstOrderNontransport .mainConclusion
      [originalPaper "pp. 1495-1499"
        "distinguish the finite typical locator and vanishing first-order decay from the divergent mean caused by rare resonances"
        .reconstructedStep],

    paperClaim .rangeLocalSetup .interactionRangeLocalSetup .setupPremise
      [originalPaper "pp. 1493-1497, Secs. I-II"
        "supply the all-orders interaction-tail test without assuming in advance which power-law exponent is convergent"],
    paperClaim .rangeSetup .interactionRangeSetup .intermediate
      [originalPaper "pp. 1493-1497, Secs. I-II"
        "combine the selected random lattice with the all-orders interaction-tail test"
        .reconstructedStep],
    paperClaim .rangeCalculation .interactionRangeCalculation .intermediate
      [originalPaper "pp. 1497-1503, Eqs. (66)-(81)"
        "use the random-distance power-law model to locate the inverse-cube range boundary while noting the ignored nonrepeating-path correlations"
        .normalizedStatement],
    paperClaim .rangeBoundary .establishedShortRangeBoundary .mainConclusion
      [originalPaper "pp. 1497-1503"
        "retain decay faster than inverse cube as the range condition without treating the random-distance estimate as a quantitative critical ratio"
        .reconstructedStep],

    paperClaim .highOrderLocalSetup .highOrderPathLocalSetup .setupPremise
      [originalPaper "pp. 1495-1497 and 1500-1504"
        "supply sufficiently low density, dominant disorder, faster-than-inverse-cube decay, and the need to resum repeated indices"],
    paperClaim .highOrderSetup .highOrderPathSetup .intermediate
      [originalPaper "pp. 1495-1497 and 1500-1504"
        "combine first-order nondecay, the short-range boundary, and the independent high-order local conditions"
        .reconstructedStep],
    paperClaim .coherentSeparationCalculation
      .coherentReturnSeparationCalculation .intermediate
      [originalPaper "p. 1499, Sec. IV, Eqs. (37)-(43)"
        "separate coherent virtual returns to the initial state from real transitions, resum the former into a diagonal wave matrix, and retain the latter in the model operator"
        .reconstructedStep],
    paperClaim .highOrderCalculation .multipleScatteringPathCalculation
      .intermediate
      [originalPaper "pp. 1495-1504, Secs. II and IV, Eqs. (13)-(27), (37)-(85)"
        "resum repeated indices, retain nonrepeating paths, calculate their product distribution, and estimate the finite-connectivity critical disorder ratio",
       originalPaper "p. 1497, Sec. II, Eq. (19)"
        "use the normalized finite-width disorder density P(E) = 1/W for |E| < W/2 and P(E) = 0 for |E| >= W/2"
        .directStatement],
    paperClaim .highOrderResult .establishedHighOrderPathConvergence
      .mainConclusion
      [originalPaper "pp. 1497-1504"
        "show that above the selected disorder criterion the high-order terms are exponentially small with exponentially high probability"
        .reconstructedStep],

    paperClaim .localizationLocalSetup
      .localizationInterpretationLocalSetup .setupPremise
      [originalPaper "pp. 1504-1505, Sec. V"
        "choose an energy independently and select a finite random lattice for the spectral interpretation"],
    paperClaim .localizationSetup .localizationInterpretationSetup
      .intermediate
      [originalPaper "pp. 1504-1505, Sec. V"
        "combine high-order convergence with the independent energy and finite-lattice interpretation choices"
        .reconstructedStep],
    paperClaim .localizationCalculation
      .localizationInterpretationCalculation .intermediate
      [originalPaper "pp. 1504-1505, Sec. V, Eqs. (86)-(95)"
        "retain fixed-energy probability statements; supply the selected finite-cutoff diagonal resolvent, pole extraction, imaginary-part limiting reduction, and finite normalized locator limit; derive each pole weight as 1/(1+X), with separate distance-decay and probabilistic-localization inputs"],
    paperClaim .localizationResult .establishedProbabilisticLocalization
      .mainConclusion
      [originalPaper "pp. 1504-1505"
        "conclude that a typical perturbed state is localized with probability unity without a global site-to-eigenstate correspondence"
        .reconstructedStep],

    paperClaim .noDiffusionCalculation
      .noDiffusionInterpretationCalculation .intermediate
      [originalPaper "pp. 1492-1495 and 1504-1505"
        "supply the separate uniform dynamical reading of an arbitrarily small late-time complex-amplitude tail on genuinely unbounded site distances; supply a uniform normalized-locator bound and convergence of the tracked pole weight; the transport interpretation remains a conditional bridge, not an assigned zero rate"
        .reconstructedStep],
    paperClaim .noDiffusionResult .establishedShortRangeNoDiffusion
      .mainConclusion
      [originalPaper "abstract; pp. 1492-1495; Sec. V"
        "derive a strictly positive bounded infinite-volume spectral pole weight and apply the explicit dynamical transport bridge; retain zero numerical transport rate only for the isolated short-range low-density model, without a positive instantaneous-return lower bound"
        .reconstructedStep],

    paperClaim .inverseCubeLocalSetup .inverseCubeBoundaryLocalSetup
      .setupPremise
      [originalPaper "pp. 1493 and 1495"
        "supply the inverse-cube coupling and marginal interaction-range condition"],
    paperClaim .inverseCubeSetup .inverseCubeBoundarySetup .intermediate
      [originalPaper "pp. 1493 and 1495"
        "combine the selected random lattice with the marginal inverse-cube coupling"
        .reconstructedStep],
    paperClaim .inverseCubeCalculation .inverseCubeBoundaryCalculation
      .intermediate
      [originalPaper "pp. 1493, 1495, and 1498, Eqs. (12), (34)-(36)"
        "treat the dipolar inverse-cube case, its logarithmic locator divergence, finite self-energy, long-jump transport theory, slower-than-exponential decay, and rough exponentially suppressed rate estimate"],
    paperClaim .inverseCubeResult
      .establishedInverseCubeQualifiedTransport .mainConclusion
      [originalPaper "pp. 1495 and 1498"
        "retain the rough estimate of extremely slow, nonexponential inverse-cube transport as a boundary case rather than part of the no-diffusion theorem"
        .reconstructedStep],

    paperClaim .scopeCalculation .scopeAssessment .intermediate
      [originalPaper "pp. 1492-1495, 1503-1505"
        "separate the isolated model from the spin-diffusion and impurity-band systems it is meant to approximate, reservoir-controlled transport, high density, strong coupling, long-path transport, and an exact universal threshold"],
    paperClaim .scopeResult .establishedQualifiedScope .mainConclusion
      [originalPaper "pp. 1492-1495 and 1504-1505"
        "retain all model, approximation, and spectral-labeling qualifications"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 1492-1505"
        "assemble the typical first-order, range, high-order, localization, no-diffusion, inverse-cube, and scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .selectRandomLatticeLocalSetup, premises := [],
      conclusion := .localSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateEquationOneAmplitudeEvolution, premises := [],
      conclusion := .equationOne, inference := .introduce,
      justification := .definition },
    { id := .stateSingleSiteInitialAmplitude, premises := [],
      conclusion := .singleSiteInitialAmplitude, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleRandomLatticeSetup,
      premises := [.localSetup, .equationOne, .singleSiteInitialAmplitude],
      conclusion := .setup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .selectShortRangeFirstOrderLocalSetup, premises := [],
      conclusion := .shortRangeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleShortRangeFirstOrderSetup,
      premises := [.setup, .shortRangeLocalSetup],
      conclusion := .shortRangeSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },

    { id := .calculateFirstOrderLocatorDistribution,
      premises := [], conclusion := .firstOrderCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .retainFirstOrderLocatorSourceFormula,
      premises := [.firstOrderCalculation],
      conclusion := .firstOrderLocatorSourceFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainFirstOrderProbabilitySourceFormula,
      premises := [.firstOrderCalculation],
      conclusion := .firstOrderProbabilitySourceFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveTypicalFirstOrderNontransport,
      premises := [.shortRangeSetup, .firstOrderCalculation],
      conclusion := .firstOrderResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .selectInteractionRangeLocalSetup,
      premises := [], conclusion := .rangeLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assembleInteractionRangeSetup,
      premises := [.setup, .rangeLocalSetup], conclusion := .rangeSetup,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .calculateInteractionRangeBoundary,
      premises := [], conclusion := .rangeCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveShortRangeBoundary,
      premises := [.rangeSetup, .rangeCalculation],
      conclusion := .rangeBoundary,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .selectHighOrderPathLocalSetup, premises := [],
      conclusion := .highOrderLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleHighOrderPathSetup,
      premises := [.firstOrderResult, .rangeBoundary, .highOrderLocalSetup],
      conclusion := .highOrderSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .separateCoherentReturnsFromRealTransitions,
      premises := [],
      conclusion := .coherentSeparationCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .calculateMultipleScatteringPaths,
      premises := [],
      conclusion := .highOrderCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveHighOrderConvergence,
      premises := [.highOrderSetup, .coherentSeparationCalculation,
        .highOrderCalculation],
      conclusion := .highOrderResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .selectLocalizationInterpretationLocalSetup, premises := [],
      conclusion := .localizationLocalSetup, inference := .introduce,
      justification := .interpretiveInference },
    { id := .assembleLocalizationInterpretationSetup,
      premises := [.highOrderResult, .localizationLocalSetup],
      conclusion := .localizationSetup, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .interpretGreenFunctionConvergence,
      premises := [],
      conclusion := .localizationCalculation,
      inference := .computation,
      justification := .interpretiveInference },
    { id := .deriveProbabilisticLocalization,
      premises := [.localizationSetup, .localizationCalculation],
      conclusion := .localizationResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .interpretLocalizationAsNoDiffusion,
      premises := [],
      conclusion := .noDiffusionCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveShortRangeNoDiffusion,
      premises := [.setup, .firstOrderResult, .highOrderResult,
        .localizationResult, .noDiffusionCalculation],
      conclusion := .noDiffusionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .selectInverseCubeBoundaryLocalSetup,
      premises := [], conclusion := .inverseCubeLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assembleInverseCubeBoundarySetup,
      premises := [.setup, .inverseCubeLocalSetup],
      conclusion := .inverseCubeSetup,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .calculateInverseCubeBoundary,
      premises := [], conclusion := .inverseCubeCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveInverseCubeTransport,
      premises := [.inverseCubeSetup, .inverseCubeCalculation],
      conclusion := .inverseCubeResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assessBathDensityAndCriterionScope,
      premises := [],
      conclusion := .scopeCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveQualifiedScope,
      premises := [.noDiffusionResult, .inverseCubeResult,
        .scopeCalculation],
      conclusion := .scopeResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .assembleCompleteResult,
      premises := [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult],
      conclusion := .completeResult,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .selectRandomLatticeLocalSetup =>
      [originalPaper "pp. 1492-1494"
        "define the isolated lattice model with random site energies"]
  | .stateEquationOneAmplitudeEvolution =>
      [originalPaper "p. 1493, Eq. (1)"
        "state the future-time off-diagonal evolution of the actual site amplitudes, with a defined hopping sum"]
  | .stateSingleSiteInitialAmplitude =>
      [originalPaper "p. 1494, after Eq. (3)"
        "select unit initial amplitude on one site and no amplitude elsewhere"
        .normalizedStatement]
  | .assembleRandomLatticeSetup =>
      [originalPaper "pp. 1492-1494"
        "combine the selected lattice, equation (1), and single-site initial datum"
        .reconstructedStep]
  | .selectShortRangeFirstOrderLocalSetup =>
      [originalPaper "pp. 1493-1495"
        "supply the faster-than-inverse-cube short-range conditions"]
  | .assembleShortRangeFirstOrderSetup =>
      [originalPaper "pp. 1493-1495"
        "combine the selected lattice with the short-range conditions"
        .reconstructedStep]
  | .calculateFirstOrderLocatorDistribution =>
      [originalPaper "pp. 1494-1499" "calculate the first locator distribution"]
  | .retainFirstOrderLocatorSourceFormula =>
      [originalPaper "pp. 1495 and 1498, Eqs. (9), (11), and (28)"
        "retain the literal first-order locator sum and imaginary-self-energy relation before using the distribution output"
        .directStatement]
  | .retainFirstOrderProbabilitySourceFormula =>
      [originalPaper "pp. 1498-1499, Eqs. (29)-(33)"
        "retain the literal Fourier, characteristic-function, exponent-integral, approximation, large-X density, and Gamma(1/2) = sqrt(pi) relations"
        .directStatement]
  | .deriveTypicalFirstOrderNontransport =>
      [originalPaper "pp. 1495-1499"
        "infer typical nondecay while rejecting the divergent mean as a transport diagnostic"
        .reconstructedStep]
  | .selectInteractionRangeLocalSetup =>
      [originalPaper "pp. 1493-1497"
        "supply a power-law interaction-tail test without presupposing the inverse-cube boundary"]
  | .assembleInteractionRangeSetup =>
      [originalPaper "pp. 1493-1497"
        "combine the selected lattice with the range-test conditions"
        .reconstructedStep]
  | .calculateInteractionRangeBoundary =>
      [originalPaper "pp. 1502-1503"
        "test the large-distance power-law range with deliberately overcounted paths"]
  | .deriveShortRangeBoundary =>
      [originalPaper "p. 1502"
        "identify faster-than-inverse-cube decay as the convergence range"
        .reconstructedStep]
  | .selectHighOrderPathLocalSetup =>
      [originalPaper "pp. 1495-1497 and 1500-1504"
        "state the local disorder, density, tail, and repeated-index premises for the all-orders route"]
  | .assembleHighOrderPathSetup =>
      [originalPaper "pp. 1495-1497 and 1500-1504"
        "combine first-order and range outputs with the local all-orders premises"
        .reconstructedStep]
  | .separateCoherentReturnsFromRealTransitions =>
      [originalPaper "p. 1499"
        "separate diagonal coherent virtual returns from model-operator real transitions"
        .reconstructedStep]
  | .calculateMultipleScatteringPaths =>
      [originalPaper "pp. 1495-1504"
        "resum repeated indices and calculate the nonrepeating-path distribution"]
  | .deriveHighOrderConvergence =>
      [originalPaper "pp. 1497-1504"
        "derive exponentially probable high-order suppression"
        .reconstructedStep]
  | .selectLocalizationInterpretationLocalSetup =>
      [originalPaper "pp. 1504-1505"
        "supply the independent energy and finite-lattice spectral choices"]
  | .assembleLocalizationInterpretationSetup =>
      [originalPaper "pp. 1504-1505"
        "combine high-order convergence with the spectral choices"
        .reconstructedStep]
  | .interpretGreenFunctionConvergence =>
      [originalPaper "pp. 1504-1505"
        "interpret convergent self-energies and Green functions spectrally"]
  | .deriveProbabilisticLocalization =>
      [originalPaper "p. 1504"
        "state localization of a typical perturbed state with probability unity"
        .reconstructedStep]
  | .interpretLocalizationAsNoDiffusion =>
      [originalPaper "pp. 1492-1495 and 1504-1505"
        "connect localized amplitudes in the isolated model to no diffusion"
        .reconstructedStep]
  | .deriveShortRangeNoDiffusion =>
      [originalPaper "abstract and pp. 1492-1495"
        "state the conditional no-diffusion theorem"]
  | .selectInverseCubeBoundaryLocalSetup =>
      [originalPaper "pp. 1493 and 1495"
        "supply the marginal inverse-cube interaction conditions"]
  | .assembleInverseCubeBoundarySetup =>
      [originalPaper "pp. 1493 and 1495"
        "combine the selected lattice with the inverse-cube conditions"
        .reconstructedStep]
  | .calculateInverseCubeBoundary =>
      [originalPaper "pp. 1495 and 1498"
        "calculate the logarithmic divergence and roughly estimate the exceptional inverse-cube transport time"]
  | .deriveInverseCubeTransport =>
      [originalPaper "p. 1495"
        "infer very slow nonexponential transport from long jumps"
        .reconstructedStep]
  | .assessBathDensityAndCriterionScope =>
      [originalPaper "pp. 1492-1495 and 1503-1505"
        "state the bath, density, coupling, threshold, and labeling limits"]
  | .deriveQualifiedScope =>
      [originalPaper "pp. 1492-1505"
        "retain the qualifications in the final assessment"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "pp. 1492-1505"
        "assemble the complete scoped argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def setupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .randomLatticeSetup, kind := .isolatedRandomSiteModel,
    dependsOn := [],
    steps := [.selectRandomLatticeLocalSetup,
      .stateEquationOneAmplitudeEvolution,
      .stateSingleSiteInitialAmplitude, .assembleRandomLatticeSetup],
    outputs := [.setup] }

def shortRangeSetupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .shortRangeRegimeSetup, kind := .shortRangeInteractionRegime,
    dependsOn := [.randomLatticeSetup],
    steps := [.selectShortRangeFirstOrderLocalSetup,
      .assembleShortRangeFirstOrderSetup],
    outputs := [.shortRangeSetup] }

def firstOrderRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .typicalFirstOrderNontransport,
    kind := .locatorDistributionAndRareResonances,
    dependsOn := [.shortRangeRegimeSetup],
    steps := [.calculateFirstOrderLocatorDistribution,
      .retainFirstOrderLocatorSourceFormula,
      .retainFirstOrderProbabilitySourceFormula,
      .deriveTypicalFirstOrderNontransport],
    outputs := [.firstOrderLocatorSourceFormula,
      .firstOrderProbabilitySourceFormula, .firstOrderResult] }

def rangeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interactionRangeBoundary, kind := .powerLawRangeThreshold,
    dependsOn := [.randomLatticeSetup],
    steps := [.selectInteractionRangeLocalSetup,
      .assembleInteractionRangeSetup,
      .calculateInteractionRangeBoundary, .deriveShortRangeBoundary],
    outputs := [.rangeBoundary] }

def highOrderRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .highOrderPathConvergence,
    kind := .resummedNonrepeatingPathConvergence,
    dependsOn := [.typicalFirstOrderNontransport,
      .interactionRangeBoundary],
    steps := [.selectHighOrderPathLocalSetup,
      .assembleHighOrderPathSetup,
      .separateCoherentReturnsFromRealTransitions,
      .calculateMultipleScatteringPaths,
      .deriveHighOrderConvergence],
    outputs := [.highOrderResult] }

def localizationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .probabilisticLocalization,
    kind := .greenFunctionLocalizationInterpretation,
    dependsOn := [.highOrderPathConvergence],
    steps := [.selectLocalizationInterpretationLocalSetup,
      .assembleLocalizationInterpretationSetup,
      .interpretGreenFunctionConvergence,
      .deriveProbabilisticLocalization],
    outputs := [.localizationResult] }

def noDiffusionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .shortRangeNoDiffusion, kind := .localizedStateToNoDiffusion,
    dependsOn := [.randomLatticeSetup, .typicalFirstOrderNontransport,
      .highOrderPathConvergence, .probabilisticLocalization],
    steps := [.interpretLocalizationAsNoDiffusion,
      .deriveShortRangeNoDiffusion],
    outputs := [.noDiffusionResult] }

def inverseCubeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .inverseCubeQualifiedTransport, kind := .inverseCubeSlowTransport,
    dependsOn := [.randomLatticeSetup],
    steps := [.selectInverseCubeBoundaryLocalSetup,
      .assembleInverseCubeBoundarySetup, .calculateInverseCubeBoundary,
      .deriveInverseCubeTransport],
    outputs := [.inverseCubeResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .modelAndApproximationScope,
    dependsOn := [.shortRangeNoDiffusion, .inverseCubeQualifiedTransport],
    steps := [.assessBathDensityAndCriterionScope, .deriveQualifiedScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.typicalFirstOrderNontransport,
      .interactionRangeBoundary, .highOrderPathConvergence,
      .probabilisticLocalization, .shortRangeNoDiffusion,
      .inverseCubeQualifiedTransport, .qualifiedScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [setupRoute, shortRangeSetupRoute, firstOrderRoute, rangeRoute, highOrderRoute,
    localizationRoute, noDiffusionRoute, inverseCubeRoute, scopeRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Anderson absence of diffusion in random lattices (1958)"
    sources := [originalPaper "pp. 1492-1505" "complete original article"]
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
    setupRoute.dependsOn = [] ∧
      shortRangeSetupRoute.dependsOn = [.randomLatticeSetup] ∧
      firstOrderRoute.dependsOn = [.shortRangeRegimeSetup] ∧
      rangeRoute.dependsOn = [.randomLatticeSetup] ∧
      highOrderRoute.dependsOn =
        [.typicalFirstOrderNontransport, .interactionRangeBoundary] ∧
      localizationRoute.dependsOn = [.highOrderPathConvergence] ∧
      noDiffusionRoute.dependsOn =
        [.randomLatticeSetup, .typicalFirstOrderNontransport,
          .highOrderPathConvergence, .probabilisticLocalization] ∧
      inverseCubeRoute.dependsOn = [.randomLatticeSetup] ∧
      scopeRoute.dependsOn =
        [.shortRangeNoDiffusion, .inverseCubeQualifiedTransport] ∧
      completeRoute.dependsOn =
        [.typicalFirstOrderNontransport, .interactionRangeBoundary,
          .highOrderPathConvergence, .probabilisticLocalization,
          .shortRangeNoDiffusion, .inverseCubeQualifiedTransport,
          .qualifiedScope] := by
  native_decide

-- The local conditions and implication-valued calculations are source
-- contracts. They are not manufactured by the antecedents that later apply
-- them to a selected lattice, regime, or predecessor result.
theorem local_setup_contracts_are_premise_free :
    argument.stepRule? .selectRandomLatticeLocalSetup =
        some ([], .localSetup) ∧
      argument.stepRule? .stateEquationOneAmplitudeEvolution =
        some ([], .equationOne) ∧
      argument.stepRule? .stateSingleSiteInitialAmplitude =
        some ([], .singleSiteInitialAmplitude) ∧
      argument.stepRule? .selectShortRangeFirstOrderLocalSetup =
        some ([], .shortRangeLocalSetup) ∧
      argument.stepRule? .selectInteractionRangeLocalSetup =
        some ([], .rangeLocalSetup) ∧
      argument.stepRule? .selectHighOrderPathLocalSetup =
        some ([], .highOrderLocalSetup) ∧
      argument.stepRule? .selectLocalizationInterpretationLocalSetup =
        some ([], .localizationLocalSetup) ∧
      argument.stepRule? .selectInverseCubeBoundaryLocalSetup =
        some ([], .inverseCubeLocalSetup) := by
  native_decide

theorem calculation_contracts_are_premise_free :
    argument.stepRule? .calculateFirstOrderLocatorDistribution =
        some ([], .firstOrderCalculation) ∧
      argument.stepRule? .calculateInteractionRangeBoundary =
        some ([], .rangeCalculation) ∧
      argument.stepRule? .separateCoherentReturnsFromRealTransitions =
        some ([], .coherentSeparationCalculation) ∧
      argument.stepRule? .calculateMultipleScatteringPaths =
        some ([], .highOrderCalculation) ∧
      argument.stepRule? .interpretGreenFunctionConvergence =
        some ([], .localizationCalculation) ∧
      argument.stepRule? .interpretLocalizationAsNoDiffusion =
        some ([], .noDiffusionCalculation) ∧
      argument.stepRule? .calculateInverseCubeBoundary =
        some ([], .inverseCubeCalculation) ∧
      argument.stepRule? .assessBathDensityAndCriterionScope =
        some ([], .scopeCalculation) := by
  native_decide

theorem setup_assembly_steps_apply_exact_semantic_inputs :
    argument.stepRule? .assembleRandomLatticeSetup =
        some ([.localSetup, .equationOne, .singleSiteInitialAmplitude],
          .setup) ∧
      argument.stepRule? .assembleShortRangeFirstOrderSetup =
        some ([.setup, .shortRangeLocalSetup], .shortRangeSetup) ∧
      argument.stepRule? .assembleInteractionRangeSetup =
        some ([.setup, .rangeLocalSetup], .rangeSetup) ∧
      argument.stepRule? .assembleHighOrderPathSetup =
        some ([.firstOrderResult, .rangeBoundary, .highOrderLocalSetup],
          .highOrderSetup) ∧
      argument.stepRule? .assembleLocalizationInterpretationSetup =
        some ([.highOrderResult, .localizationLocalSetup],
          .localizationSetup) ∧
      argument.stepRule? .assembleInverseCubeBoundarySetup =
        some ([.setup, .inverseCubeLocalSetup], .inverseCubeSetup) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainFirstOrderLocatorSourceFormula =
        some ([.firstOrderCalculation], .firstOrderLocatorSourceFormula) ∧
      argument.stepRule? .retainFirstOrderProbabilitySourceFormula =
        some ([.firstOrderCalculation],
          .firstOrderProbabilitySourceFormula) ∧
      argument.stepRule? .deriveTypicalFirstOrderNontransport =
        some ([.shortRangeSetup, .firstOrderCalculation],
          .firstOrderResult) ∧
      argument.stepRule? .deriveShortRangeBoundary =
        some ([.rangeSetup, .rangeCalculation], .rangeBoundary) ∧
      argument.stepRule? .deriveHighOrderConvergence =
        some ([.highOrderSetup, .coherentSeparationCalculation,
          .highOrderCalculation], .highOrderResult) ∧
      argument.stepRule? .deriveProbabilisticLocalization =
        some ([.localizationSetup, .localizationCalculation],
          .localizationResult) ∧
      argument.stepRule? .deriveShortRangeNoDiffusion =
        some ([.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation],
          .noDiffusionResult) ∧
      argument.stepRule? .deriveInverseCubeTransport =
        some ([.inverseCubeSetup, .inverseCubeCalculation],
          .inverseCubeResult) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.noDiffusionResult, .inverseCubeResult, .scopeCalculation],
          .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.firstOrderResult, .rangeBoundary, .highOrderResult,
          .localizationResult, .noDiffusionResult, .inverseCubeResult,
          .scopeResult], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .shortRangeSetup .assembleRandomLatticeSetup ∧
      argument.ClaimReliesOnStep
        .firstOrderResult .assembleShortRangeFirstOrderSetup ∧
      argument.ClaimReliesOnStep
        .rangeBoundary .assembleRandomLatticeSetup ∧
      argument.ClaimReliesOnStep
        .highOrderResult .deriveTypicalFirstOrderNontransport ∧
      argument.ClaimReliesOnStep
        .highOrderResult .deriveShortRangeBoundary ∧
      argument.ClaimReliesOnStep
        .localizationResult .deriveHighOrderConvergence ∧
      argument.ClaimReliesOnStep
        .noDiffusionResult .deriveProbabilisticLocalization ∧
      argument.ClaimReliesOnStep
        .inverseCubeResult .assembleRandomLatticeSetup ∧
      argument.ClaimReliesOnStep
        .scopeResult .deriveShortRangeNoDiffusion ∧
      argument.ClaimReliesOnStep
        .scopeResult .deriveInverseCubeTransport ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedScope := by
  native_decide

theorem setup_route_retains_equation_one_and_initial_amplitudes :
    argument.ClaimReliesOnStep
        .setup .stateEquationOneAmplitudeEvolution ∧
      argument.ClaimReliesOnStep
        .setup .stateSingleSiteInitialAmplitude := by
  native_decide

theorem first_order_result_retains_typical_distribution_derivation :
    argument.ClaimReliesOnJustification
      .firstOrderResult .paperDerivation := by
  decide

theorem first_order_route_retains_locator_source_formula :
    argument.ClaimReliesOnStep
      .firstOrderLocatorSourceFormula
        .calculateFirstOrderLocatorDistribution ∧
      argument.ClaimReliesOnStep
        .firstOrderResult .calculateFirstOrderLocatorDistribution := by
  decide

theorem first_order_route_retains_probability_source_formula :
    argument.ClaimReliesOnStep
      .firstOrderProbabilitySourceFormula
        .calculateFirstOrderLocatorDistribution ∧
      argument.ClaimReliesOnStep
        .firstOrderResult .calculateFirstOrderLocatorDistribution := by
  decide

theorem range_boundary_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .rangeBoundary .controlledApproximation := by
  decide

theorem high_order_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .highOrderResult .controlledApproximation := by
  decide

theorem high_order_result_retains_coherent_return_separation :
    argument.ClaimReliesOnStep
      .highOrderResult .separateCoherentReturnsFromRealTransitions := by
  decide

theorem inverse_cube_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .inverseCubeResult .controlledApproximation := by
  decide

theorem localization_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .localizationResult .interpretiveInference := by
  decide

theorem scope_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .scopeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.AndersonLocalization1958
