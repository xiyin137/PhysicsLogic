import PhysicsLogic.Logic.Route

/-!
# Bogoliubov 1947 Source Map

Source provenance, route order, and epistemic classification for the
paper-local proposition-valued formalization. The route graph follows the
order of Bogoliubov's original calculation rather than treating equations
(1)-(34) as one spectrum assumption.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BogoliubovSuperfluidity1947

open PhysicsLogic.Logic

inductive Atom where
  | microscopicSetup
  | interactionStabilityCalculation
  | establishedInteractionStability
  | linearizedDynamicsCalculation
  | printedCollectiveSpectrumFormula
  | establishedLinearizedDynamics
  | canonicalDiagonalizationCalculation
  | establishedCanonicalDiagonalization
  | spectralAsymptoticsCalculation
  | establishedQuasiparticleSpectrum
  | equilibriumThresholdCalculation
  | establishedEquilibriumThreshold
  | frictionlessMotionCalculation
  | establishedFrictionlessMotion
  | molecularMomentumDistributionCalculation
  | establishedMolecularMomentumDistribution
  | approximationScopeCalculation
  | approximationScope
  | binaryCollisionExtensionCalculation
  | establishedBinaryCollisionExtension
  | hardCoreInteractionCalculation
  | establishedHardCoreInteractionAssessment
  | realLiquidScopeAssessment
  | qualifiedRealLiquidScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | microscopicSetup
  | interactionStabilityCalculation
  | interactionStabilityResult
  | linearizedDynamicsCalculation
  | collectiveSpectrumFormula
  | linearizedDynamicsResult
  | canonicalDiagonalizationCalculation
  | canonicalDiagonalizationResult
  | spectralAsymptoticsCalculation
  | spectrumResult
  | thresholdCalculation
  | thresholdResult
  | motionCalculation
  | motionResult
  | momentumDistributionCalculation
  | momentumDistributionResult
  | approximationScopeCalculation
  | approximationScopeResult
  | binaryCollisionExtensionCalculation
  | binaryCollisionExtensionResult
  | hardCoreInteractionCalculation
  | hardCoreInteractionResult
  | realLiquidScopeAssessment
  | realLiquidScopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMicroscopicSetup
  | calculateInteractionStability
  | deriveInteractionStability
  | calculateLinearizedDynamics
  | deriveLinearizedDynamics
  | retainPrintedCollectiveSpectrumFormula
  | calculateCanonicalDiagonalization
  | deriveCanonicalDiagonalization
  | calculateSpectralAsymptotics
  | deriveQuasiparticleSpectrum
  | calculateEquilibriumThreshold
  | deriveEquilibriumThreshold
  | calculateFrictionlessMotion
  | deriveFrictionlessMotion
  | calculateMolecularMomentumDistribution
  | deriveMolecularMomentumDistribution
  | calculateApproximationScope
  | deriveApproximationScope
  | calculateBinaryCollisionExtension
  | deriveBinaryCollisionExtension
  | calculateHardCoreInteractionAssessment
  | deriveHardCoreInteractionAssessment
  | assessRealLiquidScope
  | deriveQualifiedRealLiquidScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | microscopicSetup
  | interactionStability
  | linearizedDynamics
  | canonicalDiagonalization
  | spectralAsymptotics
  | equilibriumThreshold
  | frictionlessMotion
  | molecularMomentumDistribution
  | approximationScope
  | binaryCollisionExtension
  | hardCoreInteractionAssessment
  | realLiquidScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | exactManyBodyStartingPoint
  | zeroModeInteractionStability
  | weakExcitationLinearization
  | canonicalQuasiparticleDiagonalization
  | phononToMoleculeSpectralAsymptotics
  | equilibriumOccupationVelocityBound
  | stationaryCondensateQuasiparticleRelativeMotion
  | molecularMomentumAndDepletionCalculation
  | approximationValidityAssessment
  | exactPairScatteringLowDensityExtension
  | hardCoreAndAttractionForceAssessment
  | semiPhenomenologicalRealLiquidAssessment
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. Bogolubov, On the Theory of Superfluidity, Journal of Physics USSR 11 (1947) 23-32"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .microscopicSetup .microscopicSetup .setupPremise
      [originalPaper "p. 24, equation (1)"
        "specify identical bosons, the exact pair-potential Hamiltonian and its second-quantized form, the fixed-density thermodynamic limit, condensate rest frame, macroscopic zero-momentum occupation, weak interaction, and weak excitation"],

    paperClaim .interactionStabilityCalculation
      .interactionStabilityCalculation .intermediate
      [originalPaper "pp. 25-26, equations (6)-(7)"
        "analyze the sign of the zero-momentum interaction transform in the excitation-frequency formula"
        .reconstructedStep],
    paperClaim .interactionStabilityResult
      .establishedInteractionStability .intermediate
      [originalPaper "pp. 25-26, equations (7)-(9)"
        "select positive zero-mode interaction as the real-spectrum stability condition, exclude the negative-sign long-wavelength instability, and identify the thermodynamic-stability condition"],

    paperClaim .linearizedDynamicsCalculation
      .linearizedDynamicsCalculation .intermediate
      [originalPaper "pp. 24-26, equations (2)-(6)"
        "split condensate and fluctuation fields, replace macroscopic condensate operators by numbers, discard second and higher fluctuation powers, and solve the retained linear equations"
        .reconstructedStep],
    paperClaim .collectiveSpectrumFormula
      .printedCollectiveSpectrumFormula .intermediate
      [originalPaper "p. 26, equation (6 prime)"
        "retain E(f) as the positive square root of 2 T(f) (N0/V) v(f) plus T(f) squared, with T(f) equal to momentum squared over 2m"],
    paperClaim .linearizedDynamicsResult .establishedLinearizedDynamics
      .intermediate
      [originalPaper "pp. 25-26, equations (5)-(6)"
        "obtain the collective positive excitation-frequency branch in the weak-excitation approximation"],

    paperClaim .canonicalDiagonalizationCalculation
      .canonicalDiagonalizationCalculation .intermediate
      [originalPaper "pp. 26-27, equations (10)-(14)"
        "choose the linear canonical transformation, retain its commutation constraint, and transform the quadratic Hamiltonian"
        .reconstructedStep],
    paperClaim .canonicalDiagonalizationResult
      .establishedCanonicalDiagonalization .intermediate
      [originalPaper "pp. 27-28, equations (15)-(16)"
        "express the energy as a ground-state term plus independent bosonic quasiparticle excitations, with noninteraction caused by the discarded higher-order terms"],

    paperClaim .spectralAsymptoticsCalculation
      .spectralAsymptoticsCalculation .intermediate
      [originalPaper "p. 26, equations (8)-(9), and p. 29"
        "take the low- and high-momentum limits and follow the continuous excitation branch"
        .reconstructedStep],
    paperClaim .spectrumResult .establishedQuasiparticleSpectrum
      .mainConclusion
      [originalPaper "pp. 26-29"
        "identify collective quasiparticles with a sound-like phonon limit, a molecular-kinetic high-momentum limit, and no separate phonon-roton species division"],

    paperClaim .thresholdCalculation .equilibriumThresholdCalculation
      .intermediate
      [originalPaper "pp. 28-29, equations (17)-(18)"
        "use equality and conservation of total momentum, nonconservation of quasiparticle number, equilibrium occupations, and positivity to calculate the minimum energy-per-momentum bound"
        .reconstructedStep],
    paperClaim .thresholdResult .establishedEquilibriumThreshold
      .mainConclusion
      [originalPaper "pp. 28-29, equation (18)"
        "establish a strictly positive upper bound on relative velocity inside the selected weak-excitation equilibrium description"],

    paperClaim .motionCalculation .frictionlessMotionCalculation
      .intermediate
      [originalPaper "p. 29"
        "change between condensate and quasiparticle-gas rest frames and apply the subthreshold moving-energy condition"
        .reconstructedStep],
    paperClaim .motionResult .establishedFrictionlessMotion .mainConclusion
      [originalPaper "p. 29"
        "conclude that sufficiently slow relative motion is stationary in equilibrium, needs no external force, and is frictionless for the selected excitation channel"],

    paperClaim .momentumDistributionCalculation
      .molecularMomentumDistributionCalculation .intermediate
      [originalPaper "pp. 29-30, equations (19)-(28)"
        "normalize the molecular momentum distribution, compare molecular and quasiparticle expectation values through the inverse transformation, and calculate the zero-temperature depletion"
        .reconstructedStep],
    paperClaim .momentumDistributionResult
      .establishedMolecularMomentumDistribution .mainConclusion
      [originalPaper "pp. 29-30, equations (24)-(28)"
        "obtain a zero-momentum condensate delta weight plus a continuous nonzero-momentum component and identify the latter with condensate depletion"],

    paperClaim .approximationScopeCalculation
      .approximationScopeCalculation .intermediate
      [originalPaper "p. 30, equation (29)"
        "translate small depletion into weak-coupling inequalities and assess finite-temperature and short-range validity"
        .reconstructedStep],
    paperClaim .approximationScopeResult .approximationScope .intermediate
      [originalPaper "pp. 27 and 30, equation (29)"
        "retain weak excitation, small depletion, low temperature, and exclusion of hard short-range repulsion as limits of the original approximation"],

    paperClaim .binaryCollisionExtensionCalculation
      .binaryCollisionExtensionCalculation .intermediate
      [originalPaper "pp. 30-31, equations (30)-(34)"
        "identify the Born kernel, replace it by the exact zero-density two-body scattering solution, and calculate the leading free-energy and virial-pressure expressions"
        .reconstructedStep],
    paperClaim .binaryCollisionExtensionResult
      .establishedBinaryCollisionExtension .mainConclusion
      [originalPaper "pp. 30-31, equations (31)-(34)"
        "propose the finite-radius dilute-gas extension, recover a linear low-momentum spectrum, and re-establish equivalence of the superfluid and thermodynamic-stability conditions"],

    paperClaim .hardCoreInteractionCalculation
      .hardCoreInteractionCalculation .intermediate
      [originalPaper "pp. 31-32"
        "evaluate the hard-sphere model and its weak attractive correction"
        .reconstructedStep],
    paperClaim .hardCoreInteractionResult
      .establishedHardCoreInteractionAssessment .mainConclusion
      [originalPaper "p. 32"
        "find a positive hard-core contribution, a lowering by weak attraction, and the corresponding encouraging-versus-hindering force assessment"],

    paperClaim .realLiquidScopeAssessment .realLiquidScopeAssessment
      .intermediate
      [originalPaper "p. 32"
        "assess what additional conception would be required to extend the dilute-gas theory to a real liquid"],
    paperClaim .realLiquidScopeResult .qualifiedRealLiquidScope .intermediate
      [originalPaper "p. 32"
        "qualify the proposed real-liquid extension as dependent on semi-phenomenological free energies of slightly nonequilibrium states"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 23-32"
        "assemble the microscopic, stability, quasiparticle, threshold, motion, distribution, validity, exact-collision, force-model, and qualified real-liquid branches"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMicroscopicSetup, premises := [],
      conclusion := .microscopicSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateInteractionStability, premises := [],
      conclusion := .interactionStabilityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveInteractionStability,
      premises := [.microscopicSetup, .interactionStabilityCalculation],
      conclusion := .interactionStabilityResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .calculateLinearizedDynamics, premises := [],
      conclusion := .linearizedDynamicsCalculation,
      inference := .computation, justification := .controlledApproximation },
    { id := .deriveLinearizedDynamics,
      premises := [.interactionStabilityResult,
        .linearizedDynamicsCalculation],
      conclusion := .linearizedDynamicsResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainPrintedCollectiveSpectrumFormula,
      premises := [.interactionStabilityResult,
        .linearizedDynamicsCalculation],
      conclusion := .collectiveSpectrumFormula,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateCanonicalDiagonalization, premises := [],
      conclusion := .canonicalDiagonalizationCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveCanonicalDiagonalization,
      premises := [.linearizedDynamicsResult,
        .canonicalDiagonalizationCalculation],
      conclusion := .canonicalDiagonalizationResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .calculateSpectralAsymptotics, premises := [],
      conclusion := .spectralAsymptoticsCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveQuasiparticleSpectrum,
      premises := [.canonicalDiagonalizationResult,
        .spectralAsymptoticsCalculation],
      conclusion := .spectrumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateEquilibriumThreshold, premises := [],
      conclusion := .thresholdCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEquilibriumThreshold,
      premises := [.spectrumResult, .thresholdCalculation],
      conclusion := .thresholdResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateFrictionlessMotion, premises := [],
      conclusion := .motionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFrictionlessMotion,
      premises := [.thresholdResult, .motionCalculation],
      conclusion := .motionResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateMolecularMomentumDistribution, premises := [],
      conclusion := .momentumDistributionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveMolecularMomentumDistribution,
      premises := [.thresholdResult, .momentumDistributionCalculation],
      conclusion := .momentumDistributionResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .calculateApproximationScope, premises := [],
      conclusion := .approximationScopeCalculation,
      inference := .computation, justification := .controlledApproximation },
    { id := .deriveApproximationScope,
      premises := [.momentumDistributionResult,
        .approximationScopeCalculation],
      conclusion := .approximationScopeResult,
      inference := .logicalComposition, justification := .openObligation },

    { id := .calculateBinaryCollisionExtension, premises := [],
      conclusion := .binaryCollisionExtensionCalculation,
      inference := .computation, justification := .authorExpectation },
    { id := .deriveBinaryCollisionExtension,
      premises := [.interactionStabilityResult, .approximationScopeResult,
        .binaryCollisionExtensionCalculation],
      conclusion := .binaryCollisionExtensionResult,
      inference := .logicalComposition, justification := .authorExpectation },

    { id := .calculateHardCoreInteractionAssessment, premises := [],
      conclusion := .hardCoreInteractionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveHardCoreInteractionAssessment,
      premises := [.binaryCollisionExtensionResult,
        .hardCoreInteractionCalculation],
      conclusion := .hardCoreInteractionResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .assessRealLiquidScope, premises := [],
      conclusion := .realLiquidScopeAssessment,
      inference := .introduce, justification := .authorExpectation },
    { id := .deriveQualifiedRealLiquidScope,
      premises := [.binaryCollisionExtensionResult,
        .realLiquidScopeAssessment],
      conclusion := .realLiquidScopeResult,
      inference := .logicalComposition, justification := .authorExpectation },

    { id := .assembleCompleteResult,
      premises := [.motionResult, .approximationScopeResult,
        .hardCoreInteractionResult, .realLiquidScopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateMicroscopicSetup =>
      [originalPaper "p. 24, equation (1)"
        "state the exact many-body problem and weak-condensate setup"]
  | .calculateInteractionStability =>
      [originalPaper "pp. 25-26, equations (6)-(7)"
        "analyze positive and negative zero-mode interaction transforms"
        .reconstructedStep]
  | .deriveInteractionStability =>
      [originalPaper "pp. 25-26, equations (7)-(9)"
        "retain the stable interaction class and thermodynamic equivalence"]
  | .calculateLinearizedDynamics =>
      [originalPaper "pp. 24-26, equations (2)-(6)"
        "perform condensate replacement and weak-fluctuation truncation"
        .reconstructedStep]
  | .deriveLinearizedDynamics =>
      [originalPaper "pp. 25-26, equations (5)-(6)"
        "obtain the positive collective excitation branch"]
  | .retainPrintedCollectiveSpectrumFormula =>
      [originalPaper "p. 26, equation (6 prime)"
        "retain the printed positive collective square-root spectrum"]
  | .calculateCanonicalDiagonalization =>
      [originalPaper "pp. 26-27, equations (10)-(14)"
        "perform the commutation-preserving canonical transformation"
        .reconstructedStep]
  | .deriveCanonicalDiagonalization =>
      [originalPaper "pp. 27-28, equations (15)-(16)"
        "diagonalize the retained energy into quasiparticle modes"]
  | .calculateSpectralAsymptotics =>
      [originalPaper "p. 26, equations (8)-(9), and p. 29"
        "evaluate both momentum limits and continuity"
        .reconstructedStep]
  | .deriveQuasiparticleSpectrum =>
      [originalPaper "pp. 26-29"
        "identify the continuous collective phonon-to-molecule branch"]
  | .calculateEquilibriumThreshold =>
      [originalPaper "pp. 28-29, equations (17)-(18)"
        "calculate equilibrium occupations and the positive velocity bound"
        .reconstructedStep]
  | .deriveEquilibriumThreshold =>
      [originalPaper "pp. 28-29, equation (18)"
        "retain the positive minimum of energy per momentum"]
  | .calculateFrictionlessMotion =>
      [originalPaper "p. 29"
        "analyze condensate and quasiparticle-gas relative motion"
        .reconstructedStep]
  | .deriveFrictionlessMotion =>
      [originalPaper "p. 29"
        "identify stationary force-free relative motion as frictionless"]
  | .calculateMolecularMomentumDistribution =>
      [originalPaper "pp. 29-30, equations (19)-(28)"
        "derive the molecular distribution and zero-temperature depletion"
        .reconstructedStep]
  | .deriveMolecularMomentumDistribution =>
      [originalPaper "pp. 29-30, equations (24)-(28)"
        "separate condensate delta weight from the continuous component"]
  | .calculateApproximationScope =>
      [originalPaper "p. 30, equation (29)"
        "derive weak-coupling and temperature validity conditions"
        .reconstructedStep]
  | .deriveApproximationScope =>
      [originalPaper "pp. 27 and 30"
        "retain the approximation's open validity obligations"]
  | .calculateBinaryCollisionExtension =>
      [originalPaper "pp. 30-31, equations (30)-(34)"
        "replace the Born kernel and calculate dilute-gas thermodynamics"
        .reconstructedStep]
  | .deriveBinaryCollisionExtension =>
      [originalPaper "pp. 30-31, equations (31)-(34)"
        "retain the proposed finite-radius extension and stability result"]
  | .calculateHardCoreInteractionAssessment =>
      [originalPaper "pp. 31-32"
        "calculate hard-sphere and weak-attraction corrections"
        .reconstructedStep]
  | .deriveHardCoreInteractionAssessment =>
      [originalPaper "p. 32"
        "separate the effects of repulsion and attraction"]
  | .assessRealLiquidScope =>
      [originalPaper "p. 32"
        "assess the status of extension to a real liquid"]
  | .deriveQualifiedRealLiquidScope =>
      [originalPaper "p. 32"
        "retain the explicit semi-phenomenological qualification"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 23-32"
        "assemble the complete qualified argument" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def microscopicSetupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .microscopicSetup, kind := .exactManyBodyStartingPoint,
    dependsOn := [], steps := [.stateMicroscopicSetup],
    outputs := [.microscopicSetup] }

def interactionStabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interactionStability, kind := .zeroModeInteractionStability,
    dependsOn := [.microscopicSetup],
    steps := [.calculateInteractionStability, .deriveInteractionStability],
    outputs := [.interactionStabilityResult] }

def linearizedDynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearizedDynamics, kind := .weakExcitationLinearization,
    dependsOn := [.interactionStability],
    steps := [.calculateLinearizedDynamics, .deriveLinearizedDynamics,
      .retainPrintedCollectiveSpectrumFormula],
    outputs := [.linearizedDynamicsResult, .collectiveSpectrumFormula] }

def canonicalDiagonalizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalDiagonalization,
    kind := .canonicalQuasiparticleDiagonalization,
    dependsOn := [.linearizedDynamics],
    steps := [.calculateCanonicalDiagonalization,
      .deriveCanonicalDiagonalization],
    outputs := [.canonicalDiagonalizationResult] }

def spectralAsymptoticsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectralAsymptotics,
    kind := .phononToMoleculeSpectralAsymptotics,
    dependsOn := [.canonicalDiagonalization],
    steps := [.calculateSpectralAsymptotics, .deriveQuasiparticleSpectrum],
    outputs := [.spectrumResult] }

def thresholdRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumThreshold, kind := .equilibriumOccupationVelocityBound,
    dependsOn := [.spectralAsymptotics],
    steps := [.calculateEquilibriumThreshold, .deriveEquilibriumThreshold],
    outputs := [.thresholdResult] }

def motionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .frictionlessMotion,
    kind := .stationaryCondensateQuasiparticleRelativeMotion,
    dependsOn := [.equilibriumThreshold],
    steps := [.calculateFrictionlessMotion, .deriveFrictionlessMotion],
    outputs := [.motionResult] }

def momentumDistributionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .molecularMomentumDistribution,
    kind := .molecularMomentumAndDepletionCalculation,
    dependsOn := [.equilibriumThreshold],
    steps := [.calculateMolecularMomentumDistribution,
      .deriveMolecularMomentumDistribution],
    outputs := [.momentumDistributionResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .approximationScope, kind := .approximationValidityAssessment,
    dependsOn := [.molecularMomentumDistribution],
    steps := [.calculateApproximationScope, .deriveApproximationScope],
    outputs := [.approximationScopeResult] }

def binaryCollisionExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .binaryCollisionExtension,
    kind := .exactPairScatteringLowDensityExtension,
    dependsOn := [.interactionStability, .approximationScope],
    steps := [.calculateBinaryCollisionExtension,
      .deriveBinaryCollisionExtension],
    outputs := [.binaryCollisionExtensionResult] }

def hardCoreInteractionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hardCoreInteractionAssessment,
    kind := .hardCoreAndAttractionForceAssessment,
    dependsOn := [.binaryCollisionExtension],
    steps := [.calculateHardCoreInteractionAssessment,
      .deriveHardCoreInteractionAssessment],
    outputs := [.hardCoreInteractionResult] }

def realLiquidScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .realLiquidScope,
    kind := .semiPhenomenologicalRealLiquidAssessment,
    dependsOn := [.binaryCollisionExtension],
    steps := [.assessRealLiquidScope, .deriveQualifiedRealLiquidScope],
    outputs := [.realLiquidScopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.frictionlessMotion, .approximationScope,
      .hardCoreInteractionAssessment, .realLiquidScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [microscopicSetupRoute, interactionStabilityRoute,
    linearizedDynamicsRoute, canonicalDiagonalizationRoute,
    spectralAsymptoticsRoute, thresholdRoute, motionRoute,
    momentumDistributionRoute, scopeRoute, binaryCollisionExtensionRoute,
    hardCoreInteractionRoute, realLiquidScopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bogoliubov theory of superfluidity (1947)"
    sources := [originalPaper "pp. 23-32" "complete original article"]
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
    microscopicSetupRoute.dependsOn = [] ∧
      interactionStabilityRoute.dependsOn = [.microscopicSetup] ∧
      linearizedDynamicsRoute.dependsOn = [.interactionStability] ∧
      canonicalDiagonalizationRoute.dependsOn = [.linearizedDynamics] ∧
      spectralAsymptoticsRoute.dependsOn = [.canonicalDiagonalization] ∧
      thresholdRoute.dependsOn = [.spectralAsymptotics] ∧
      motionRoute.dependsOn = [.equilibriumThreshold] ∧
      momentumDistributionRoute.dependsOn = [.equilibriumThreshold] ∧
      scopeRoute.dependsOn = [.molecularMomentumDistribution] ∧
      binaryCollisionExtensionRoute.dependsOn =
        [.interactionStability, .approximationScope] ∧
      hardCoreInteractionRoute.dependsOn = [.binaryCollisionExtension] ∧
      realLiquidScopeRoute.dependsOn = [.binaryCollisionExtension] ∧
      completeRoute.dependsOn =
        [.frictionlessMotion, .approximationScope,
          .hardCoreInteractionAssessment, .realLiquidScope] := by
  native_decide

-- Implication-shaped calculations are independent hypotheses. Result steps,
-- not declarations, apply them to certified predecessor outputs.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateInteractionStability =
        some ([], .interactionStabilityCalculation) ∧
      argument.stepRule? .calculateLinearizedDynamics =
        some ([], .linearizedDynamicsCalculation) ∧
      argument.stepRule? .calculateCanonicalDiagonalization =
        some ([], .canonicalDiagonalizationCalculation) ∧
      argument.stepRule? .calculateSpectralAsymptotics =
        some ([], .spectralAsymptoticsCalculation) ∧
      argument.stepRule? .calculateEquilibriumThreshold =
        some ([], .thresholdCalculation) ∧
      argument.stepRule? .calculateFrictionlessMotion =
        some ([], .motionCalculation) ∧
      argument.stepRule? .calculateMolecularMomentumDistribution =
        some ([], .momentumDistributionCalculation) ∧
      argument.stepRule? .calculateApproximationScope =
        some ([], .approximationScopeCalculation) ∧
      argument.stepRule? .calculateBinaryCollisionExtension =
        some ([], .binaryCollisionExtensionCalculation) ∧
      argument.stepRule? .calculateHardCoreInteractionAssessment =
        some ([], .hardCoreInteractionCalculation) ∧
      argument.stepRule? .assessRealLiquidScope =
        some ([], .realLiquidScopeAssessment) := by
  decide

theorem microscopic_setup_is_an_independent_hypothesis :
    argument.stepRule? .stateMicroscopicSetup =
      some ([], .microscopicSetup) := by
  decide

theorem derived_results_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveInteractionStability =
        some ([.microscopicSetup, .interactionStabilityCalculation],
          .interactionStabilityResult) ∧
      argument.stepRule? .deriveLinearizedDynamics =
        some ([.interactionStabilityResult,
          .linearizedDynamicsCalculation], .linearizedDynamicsResult) ∧
      argument.stepRule? .retainPrintedCollectiveSpectrumFormula =
        some ([.interactionStabilityResult,
          .linearizedDynamicsCalculation], .collectiveSpectrumFormula) ∧
      argument.stepRule? .deriveCanonicalDiagonalization =
        some ([.linearizedDynamicsResult,
          .canonicalDiagonalizationCalculation],
            .canonicalDiagonalizationResult) ∧
      argument.stepRule? .deriveQuasiparticleSpectrum =
        some ([.canonicalDiagonalizationResult,
          .spectralAsymptoticsCalculation], .spectrumResult) ∧
      argument.stepRule? .deriveEquilibriumThreshold =
        some ([.spectrumResult, .thresholdCalculation],
          .thresholdResult) ∧
      argument.stepRule? .deriveFrictionlessMotion =
        some ([.thresholdResult, .motionCalculation], .motionResult) ∧
      argument.stepRule? .deriveMolecularMomentumDistribution =
        some ([.thresholdResult, .momentumDistributionCalculation],
          .momentumDistributionResult) ∧
      argument.stepRule? .deriveApproximationScope =
        some ([.momentumDistributionResult,
          .approximationScopeCalculation], .approximationScopeResult) ∧
      argument.stepRule? .deriveBinaryCollisionExtension =
        some ([.interactionStabilityResult, .approximationScopeResult,
          .binaryCollisionExtensionCalculation],
            .binaryCollisionExtensionResult) ∧
      argument.stepRule? .deriveHardCoreInteractionAssessment =
        some ([.binaryCollisionExtensionResult,
          .hardCoreInteractionCalculation], .hardCoreInteractionResult) ∧
      argument.stepRule? .deriveQualifiedRealLiquidScope =
        some ([.binaryCollisionExtensionResult, .realLiquidScopeAssessment],
          .realLiquidScopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.motionResult, .approximationScopeResult,
          .hardCoreInteractionResult, .realLiquidScopeResult],
            .completeResult) := by
  repeat' constructor <;> native_decide

theorem collective_spectrum_formula_is_retained_from_linearization_inputs :
    argument.stepRule? .retainPrintedCollectiveSpectrumFormula =
        some ([.interactionStabilityResult,
          .linearizedDynamicsCalculation], .collectiveSpectrumFormula) ∧
      argument.ClaimReliesOnStep
        .collectiveSpectrumFormula
          .retainPrintedCollectiveSpectrumFormula := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .interactionStabilityResult .stateMicroscopicSetup ∧
      argument.ClaimReliesOnStep
        .linearizedDynamicsResult .deriveInteractionStability ∧
      argument.ClaimReliesOnStep
        .canonicalDiagonalizationResult .deriveLinearizedDynamics ∧
      argument.ClaimReliesOnStep
        .spectrumResult .deriveCanonicalDiagonalization ∧
      argument.ClaimReliesOnStep
        .thresholdResult .deriveQuasiparticleSpectrum ∧
      argument.ClaimReliesOnStep
        .motionResult .deriveEquilibriumThreshold ∧
      argument.ClaimReliesOnStep
        .momentumDistributionResult .deriveEquilibriumThreshold ∧
      argument.ClaimReliesOnStep
        .approximationScopeResult .deriveMolecularMomentumDistribution ∧
      argument.ClaimReliesOnStep
        .binaryCollisionExtensionResult .deriveInteractionStability ∧
      argument.ClaimReliesOnStep
        .binaryCollisionExtensionResult .deriveApproximationScope ∧
      argument.ClaimReliesOnStep
        .hardCoreInteractionResult .deriveBinaryCollisionExtension ∧
      argument.ClaimReliesOnStep
        .realLiquidScopeResult .deriveBinaryCollisionExtension ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFrictionlessMotion ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveApproximationScope ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveHardCoreInteractionAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedRealLiquidScope := by
  decide

theorem linearized_dynamics_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .linearizedDynamicsResult .controlledApproximation := by
  decide

theorem motion_retains_interpretive_identification :
    argument.ClaimReliesOnJustification
      .motionResult .interpretiveInference := by
  decide

theorem binary_extension_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .binaryCollisionExtensionResult .authorExpectation := by
  decide

theorem real_liquid_scope_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .realLiquidScopeResult .authorExpectation := by
  decide

theorem complete_result_retains_open_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.BogoliubovSuperfluidity1947
