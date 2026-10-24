import PhysicsLogic.Logic.Route

/-!
# Smoluchowski 1906 Brownian-Motion Source Map

This auxiliary module records the order, provenance, and epistemic status of
Smoluchowski's original argument. The proposition-valued physical semantics
are in `PhysicsLogic.Papers.SmoluchowskiBrownian1906`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SmoluchowskiBrownian1906

open PhysicsLogic.Logic

inductive Atom where
  | experimentalRecord
  | externalCauseAssessment
  | namedMacroscopicCausesExcluded
  | kineticImpulseConditions
  | kineticImpulseSetup
  | binomialExcessBranchingSetup
  | binomialPositiveSupportCalculation
  | predictiveCollisionExcessBranching
  | randomExcessEquipartitionCalculation
  | kineticVisibleMotionResult
  | smallParticleConditions
  | smallParticleSetup
  | persistentPathCalculation
  | smallParticleSpreadResult
  | controlledSmallAngleTruncationGap
  | foundationalControlledSmallAngleApproximation
  | largeParticleConditions
  | largeParticleSetup
  | relaxationDragCalculation
  | largeParticleSpreadResult
  | correctedRelaxationApproximation
  | spreadRegimeBridge
  | diffusionConditions
  | diffusionSetup
  | diffusionCalculation
  | diffusionResult
  | diffusionToSuspensionBridge
  | suspensionConditions
  | suspensionSetup
  | suspensionCalculation
  | stabilityResult
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | experimentalRecord
  | causeAssessment
  | exclusionResult
  | kineticConditions
  | kineticSetup
  | binomialSetup
  | binomialCalculation
  | predictiveBranching
  | kineticCalculation
  | kineticResult
  | smallConditions
  | smallSetup
  | persistentCalculation
  | smallSpread
  | smallAngleTruncationGap
  | foundationalApproximation
  | largeConditions
  | largeSetup
  | dragCalculation
  | largeSpread
  | correctedRelaxationFactor
  | spreadBridge
  | diffusionConditions
  | diffusionSetup
  | diffusionCalculation
  | diffusionResult
  | suspensionBridge
  | suspensionConditions
  | suspensionSetup
  | suspensionCalculation
  | stabilityResult
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateExperimentalRecord
  | assessExternalCauses
  | deriveNamedExclusions
  | stateKineticConditions
  | stateKineticSetup
  | stateBinomialSetup
  | supplyBinomialSupport
  | derivePredictiveBranching
  | supplyRandomExcessCalculation
  | deriveKineticVisibleMotion
  | stateSmallParticleConditions
  | stateSmallParticleSetup
  | supplyPersistentPathCalculation
  | deriveSmallParticleSpread
  | deriveSmallAngleTruncationGap
  | deriveFoundationalSmallAngleApproximation
  | stateLargeParticleConditions
  | stateLargeParticleSetup
  | supplyRelaxationDragCalculation
  | deriveLargeParticleSpread
  | deriveCorrectedRelaxationFactor
  | stateSpreadBridge
  | stateDiffusionConditions
  | stateDiffusionSetup
  | supplyDiffusionCalculation
  | deriveDiffusion
  | stateSuspensionBridge
  | stateSuspensionConditions
  | stateSuspensionSetup
  | supplySuspensionCalculation
  | deriveStabilityResult
  | stateScopeAssessment
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | experimentalExclusions
  | kineticImpulses
  | probabilityBranching
  | smallParticlePersistence
  | largeParticleDrag
  | diffusion
  | suspensionStability
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | empiricalGeneralityAndExclusion
  | collisionImbalanceAndEquipartition
  | equiprobableBinomialExcess
  | persistentDirectionRandomFlight
  | relaxationAndStokesResistance
  | gasKineticDiffusionAnalogy
  | gravityDiffusionStability
  | approximationAndVerificationAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. von Smoluchowski, Zur kinetischen Theorie der Brownschen Molekularbewegung und der Suspensionen, Annalen der Physik 326, 756-780 (1906)"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .experimentalRecord .experimentalRecord .setupPremise
      [originalPaper "pp. 757-760, §§2-4"
        "generality, size and viscosity dependence, persistence, and insensitivity to controlled external changes"],
    paperClaim .causeAssessment .externalCauseAssessment .intermediate
      [originalPaper "pp. 759-761, §§4-6"
        "critical assessment of convection, illumination, capillarity, and related proposed causes"
        .reconstructedStep],
    paperClaim .exclusionResult .namedMacroscopicCausesExcluded
      .mainConclusion
      [originalPaper "pp. 759-761, §§4-6"
        "the named macroscopic causes are excluded without claiming an exhaustive causal survey"],

    paperClaim .kineticConditions .kineticImpulseConditions .setupPremise
      [originalPaper "pp. 761-763, §§7-8"
        "local molecular-impact regime, tiny individual impulses, and statistical directional balance"],
    paperClaim .kineticSetup .kineticImpulseSetup .setupPremise
      [originalPaper "pp. 761-763, §§7-8"
        "combine the excluded named macroscopic causes with the local molecular-impact conditions"
        .reconstructedStep],
    paperClaim .binomialSetup .binomialExcessBranchingSetup .setupPremise
      [originalPaper "pp. 762-763, §§8-9"
        "positive and negative finite collision excesses are treated as distinct equiprobable alternatives"],
    paperClaim .binomialCalculation .binomialPositiveSupportCalculation
      .intermediate
      [originalPaper "pp. 762-763, §§8-9"
        "the binomial model assigns positive support to both excess directions"
        .reconstructedStep],
    paperClaim .predictiveBranching
      .predictiveCollisionExcessBranching .mainConclusion
      [originalPaper "pp. 762-763, §§8-9"
        "the stochastic collision model predictively branches without asserting ontic completeness"
        .reconstructedStep],
    paperClaim .kineticCalculation .randomExcessEquipartitionCalculation
      .intermediate
      [originalPaper "pp. 762-764, §§8-9"
        "binomial random-excess estimate, Maxwell-Boltzmann equipartition, and observational averaging"
        .reconstructedStep],
    paperClaim .kineticResult .kineticVisibleMotionResult .mainConclusion
      [originalPaper "pp. 762-764, §§8-9"
        "finite impulses do not cancel exactly, equipartition prevents unlimited speed growth, and the microscope tracks an averaged projected position"],

    paperClaim .smallConditions .smallParticleConditions .setupPremise
      [originalPaper "pp. 764-766, §§10-11"
        "local small-particle geometry, independent collisions, isotropic collision planes, nearly constant speed, and persistent direction"],
    paperClaim .smallSetup .smallParticleSetup .setupPremise
      [originalPaper "pp. 764-766, §§10-11"
        "combine the local small-particle conditions with inherited equipartition"
        .reconstructedStep],
    paperClaim .persistentCalculation .persistentPathCalculation
      .intermediate
      [originalPaper "pp. 765-770, §§11-13, equations (5)-(15)"
        "the uniform independent azimuth law and fixed-angle equal-segment geometry retain the equation-(5) angular projection as a mathematical input, retaining equations (12)-(15) at value level as distinct large-count and small-angle estimates"
        .reconstructedStep],
    paperClaim .smallSpread .smallParticleSpreadResult .mainConclusion
      [originalPaper "pp. 766-770, §§11-13, equations (5)-(15)"
        "the actual finite-path mean square in equations (6)-(8) is derived from angular projection before the large-n-delta displacement, bounded small-angle, mass-cancellation, and one-second approximations"],
    paperClaim .smallAngleTruncationGap
      .controlledSmallAngleTruncationGap .mainConclusion
      [originalPaper "pp. 767 and 769, exact cosine loss and equation (13)"
        "the exact nonzero deflection cosine loss is strictly smaller than its controlled quadratic approximation and is never identified with it"],
    paperClaim .foundationalApproximation
      .foundationalControlledSmallAngleApproximation .mainConclusion
      [originalPaper "pp. 767 and 769, exact cosine loss and controlled equation-(13) approximation"
        "the selected physical regime, actual cosine-loss prediction, and bounded quadratic error instantiate nonvacuous controlled approximation rather than exact agreement"
        .reconstructedStep],

    paperClaim .largeConditions .largeParticleConditions .setupPremise
      [originalPaper "pp. 770-771, §14"
        "local large-particle regime and neighboring-medium response"],
    paperClaim .largeSetup .largeParticleSetup .setupPremise
      [originalPaper "pp. 770-771, §14"
        "combine the local large-particle conditions with inherited equipartition"
        .reconstructedStep],
    paperClaim .dragCalculation .relaxationDragCalculation .intermediate
      [originalPaper "pp. 770-773, §§14-16, equations (16)-(25)"
        "replace the path by an effective random flight, calculate relaxation and resistance, and apply Stokes drag while retaining equations (16)-(18) and (23)-(25) as distinct preliminary and corrected approximations"
        .reconstructedStep],
    paperClaim .largeSpread .largeParticleSpreadResult .mainConclusion
      [originalPaper "pp. 772-773, §16"
        "the relaxation, effective-free-path, preliminary equation-(18), distinct improved-prefactor, and Stokes-substitution formulas are retained before the near-but-nonexact Einstein comparison"],
    paperClaim .correctedRelaxationFactor
      .correctedRelaxationApproximation .mainConclusion
      [originalPaper "pp. 771-772, preliminary equation (18) and corrected equation (23)"
        "the corrected displacement exceeds the preliminary random-flight prediction by the strict factor 8 / (3 sqrt 3)"],

    paperClaim .spreadBridge .spreadRegimeBridge .setupPremise
      [originalPaper "pp. 768-769 and 778-779, §§12 and 21"
        "carry the small-particle large-step stochastic spread into the gas-kinetic diffusion analogy"
        .reconstructedStep],
    paperClaim .diffusionConditions .diffusionConditions .setupPremise
      [originalPaper "p. 778, §21"
        "local validity of the diffusion description and gas-molecule analogy"],
    paperClaim .diffusionSetup .diffusionSetup .setupPremise
      [originalPaper "pp. 768-769 and 778-779, §§12 and 21"
        "combine inherited linear stochastic spread with the local gas-molecule analogy"
        .reconstructedStep],
    paperClaim .diffusionCalculation .diffusionCalculation .intermediate
      [originalPaper "pp. 778-779, §21"
        "use the gas-kinetic diffusion relation to calculate the suspended-particle diffusion coefficient"
        .reconstructedStep],
    paperClaim .diffusionResult .diffusionResult .mainConclusion
      [originalPaper "pp. 778-779, §21"
        "suspended particles diffuse through the medium, with observational and osmotic consequences"],

    paperClaim .suspensionBridge .diffusionToSuspensionBridge .setupPremise
      [originalPaper "pp. 779-780, §22"
        "apply the diffusion result in the gravitational suspension regime"
        .reconstructedStep],
    paperClaim .suspensionConditions .suspensionConditions .setupPremise
      [originalPaper "pp. 779-780, §22"
        "local validity of the suspension regime and action of gravity"],
    paperClaim .suspensionSetup .suspensionSetup .setupPremise
      [originalPaper "pp. 779-780, §22"
        "combine inherited suspension diffusion with the local gravity conditions"
        .reconstructedStep],
    paperClaim .suspensionCalculation .suspensionCalculation .intermediate
      [originalPaper "pp. 779-780, §22"
        "calculate the stationary profile and compare true stability with viscosity-hidden settling"
        .reconstructedStep],
    paperClaim .stabilityResult .stabilityResult .mainConclusion
      [originalPaper "pp. 779-780, §22"
        "real stability is limited for visible particles, apparent stability can arise from slow settling, and aggregation remains unresolved"],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper "pp. 756, 773, 775-776, and 780, §§1, 16, 18, and 22"
        "retain absent direct verification, liquid-model approximations, coefficient discrepancy, and unresolved aggregation"],
    paperClaim .qualifiedConclusion .qualifiedConclusion .mainConclusion
      [originalPaper "pp. 756-780"
        "the kinetic interpretation is strongly supported while its calculations and explanatory reach remain explicitly qualified"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExperimentalRecord, premises := [],
      conclusion := .experimentalRecord, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessExternalCauses, premises := [],
      conclusion := .causeAssessment, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNamedExclusions,
      premises := [.experimentalRecord, .causeAssessment],
      conclusion := .exclusionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateKineticConditions, premises := [],
      conclusion := .kineticConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateKineticSetup,
      premises := [.exclusionResult, .kineticConditions],
      conclusion := .kineticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateBinomialSetup, premises := [],
      conclusion := .binomialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBinomialSupport, premises := [],
      conclusion := .binomialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePredictiveBranching,
      premises := [.binomialSetup, .binomialCalculation],
      conclusion := .predictiveBranching,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyRandomExcessCalculation, premises := [],
      conclusion := .kineticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveKineticVisibleMotion,
      premises := [.kineticSetup, .kineticCalculation],
      conclusion := .kineticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSmallParticleConditions, premises := [],
      conclusion := .smallConditions, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateSmallParticleSetup,
      premises := [.kineticResult, .smallConditions],
      conclusion := .smallSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyPersistentPathCalculation, premises := [],
      conclusion := .persistentCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSmallParticleSpread,
      premises := [.smallSetup, .persistentCalculation],
      conclusion := .smallSpread, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSmallAngleTruncationGap,
      premises := [.smallSpread],
      conclusion := .smallAngleTruncationGap,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFoundationalSmallAngleApproximation,
      premises := [.smallAngleTruncationGap, .smallSetup],
      conclusion := .foundationalApproximation,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLargeParticleConditions, premises := [],
      conclusion := .largeConditions, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateLargeParticleSetup,
      premises := [.kineticResult, .largeConditions],
      conclusion := .largeSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyRelaxationDragCalculation, premises := [],
      conclusion := .dragCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveLargeParticleSpread,
      premises := [.largeSetup, .dragCalculation],
      conclusion := .largeSpread, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCorrectedRelaxationFactor,
      premises := [.largeSpread],
      conclusion := .correctedRelaxationFactor,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSpreadBridge,
      premises := [],
      conclusion := .spreadBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateDiffusionConditions, premises := [],
      conclusion := .diffusionConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateDiffusionSetup,
      premises := [.smallSpread, .spreadBridge, .diffusionConditions],
      conclusion := .diffusionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDiffusionCalculation, premises := [],
      conclusion := .diffusionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveDiffusion,
      premises := [.diffusionSetup, .diffusionCalculation],
      conclusion := .diffusionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSuspensionBridge, premises := [],
      conclusion := .suspensionBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateSuspensionConditions, premises := [],
      conclusion := .suspensionConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSuspensionSetup,
      premises := [.diffusionResult, .suspensionBridge,
        .suspensionConditions],
      conclusion := .suspensionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySuspensionCalculation, premises := [],
      conclusion := .suspensionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveStabilityResult,
      premises := [.suspensionSetup, .suspensionCalculation],
      conclusion := .stabilityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.exclusionResult, .kineticResult, .smallSpread,
        .largeSpread, .diffusionResult, .stabilityResult,
        .predictiveBranching, .scopeAssessment],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateExperimentalRecord =>
      [originalPaper "pp. 757-760" "state the established experimental regularities"]
  | .assessExternalCauses =>
      [originalPaper "pp. 759-761" "compare the regularities with proposed macroscopic causes"
        .reconstructedStep]
  | .deriveNamedExclusions =>
      [originalPaper "pp. 759-761" "exclude convection, illumination, and capillarity"]
  | .stateKineticConditions =>
      [originalPaper "pp. 761-763"
        "state the local molecular-impact regime and collision conditions"]
  | .stateKineticSetup =>
      [originalPaper "pp. 761-763"
        "combine named exclusions with the local molecular-impact conditions"
        .reconstructedStep]
  | .stateBinomialSetup =>
      [originalPaper "pp. 762-763"
        "state distinct equiprobable positive and negative collision excesses"]
  | .supplyBinomialSupport =>
      [originalPaper "pp. 762-763"
        "extract positive support for both excess directions from the binomial model"
        .reconstructedStep]
  | .derivePredictiveBranching =>
      [originalPaper "pp. 762-763"
        "derive predictive branching over the two collision-excess outcomes"
        .reconstructedStep]
  | .supplyRandomExcessCalculation =>
      [originalPaper "pp. 762-764" "calculate finite collision excess and stationary energy"
        .reconstructedStep]
  | .deriveKineticVisibleMotion =>
      [originalPaper "pp. 763-764" "distinguish instantaneous motion from visible averaged displacement"]
  | .stateSmallParticleConditions =>
      [originalPaper "pp. 764-766"
        "state the local small-particle persistent-direction conditions"]
  | .stateSmallParticleSetup =>
      [originalPaper "pp. 764-766"
        "combine local persistent-direction conditions with inherited equipartition"
        .reconstructedStep]
  | .supplyPersistentPathCalculation =>
      [originalPaper "pp. 765-770" "perform angular averaging and the many-step limit"
        .reconstructedStep]
  | .deriveSmallParticleSpread =>
      [originalPaper "pp. 768-770"
        "retain equations (12)-(15), square-root spread, and mass cancellation"]
  | .deriveSmallAngleTruncationGap =>
      [originalPaper "pp. 767 and 769, exact cosine loss and equation (13)"
        "distinguish the exact cosine loss from its controlled quadratic small-angle approximation"]
  | .deriveFoundationalSmallAngleApproximation =>
      [originalPaper "pp. 767 and 769, exact cosine loss and controlled equation-(13) approximation"
        "use the actual selected observable, valid regime, and bounded predictive error to realize controlled approximation"
        .reconstructedStep]
  | .stateLargeParticleConditions =>
      [originalPaper "p. 770"
        "state the local large-particle and neighboring-medium conditions"]
  | .stateLargeParticleSetup =>
      [originalPaper "p. 770"
        "combine local large-particle conditions with inherited equipartition"
        .reconstructedStep]
  | .supplyRelaxationDragCalculation =>
      [originalPaper "pp. 770-773" "calculate relaxation, effective path, and Stokes resistance"
        .reconstructedStep]
  | .deriveLargeParticleSpread =>
      [originalPaper "pp. 772-773"
        "retain equations (23)-(25) and compare with Einstein's coefficient"]
  | .deriveCorrectedRelaxationFactor =>
      [originalPaper "pp. 771-772, preliminary equation (18) and corrected equation (23)"
        "derive the strict corrected-to-preliminary random-flight displacement factor"]
  | .stateSpreadBridge =>
      [originalPaper "pp. 768-769 and 778" "interpret the random path as a diffusion basis"
        .reconstructedStep]
  | .stateDiffusionConditions =>
      [originalPaper "p. 778"
        "state diffusion-regime validity and the gas-molecule analogy"]
  | .stateDiffusionSetup =>
      [originalPaper "p. 778"
        "combine inherited stochastic spread with the local gas-molecule analogy"
        .reconstructedStep]
  | .supplyDiffusionCalculation =>
      [originalPaper "pp. 778-779" "calculate the diffusion coefficient"
        .reconstructedStep]
  | .deriveDiffusion =>
      [originalPaper "p. 779" "infer diffusion and osmotic consequences"]
  | .stateSuspensionBridge =>
      [originalPaper "p. 779" "carry diffusion into the gravity problem"
        .reconstructedStep]
  | .stateSuspensionConditions =>
      [originalPaper "pp. 779-780"
        "state suspension-regime validity and the action of gravity"]
  | .stateSuspensionSetup =>
      [originalPaper "p. 779"
        "combine inherited suspension diffusion with the local gravity conditions"
        .reconstructedStep]
  | .supplySuspensionCalculation =>
      [originalPaper "pp. 779-780" "calculate profile and settling scales"
        .reconstructedStep]
  | .deriveStabilityResult =>
      [originalPaper "p. 780" "distinguish real and apparent stability and defer aggregation"]
  | .stateScopeAssessment =>
      [originalPaper "pp. 756, 773, 775-776, and 780"
        "retain verification, approximation, and explanatory limitations"]
  | .retainQualifiedConclusion =>
      [originalPaper "pp. 756-780" "combine the supported mechanism with its stated limits"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def experimentalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentalExclusions,
    kind := .empiricalGeneralityAndExclusion,
    dependsOn := [],
    steps := [.stateExperimentalRecord, .assessExternalCauses,
      .deriveNamedExclusions],
    outputs := [.exclusionResult] }

def kineticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kineticImpulses,
    kind := .collisionImbalanceAndEquipartition,
    dependsOn := [.experimentalExclusions],
    steps := [.stateKineticConditions, .stateKineticSetup,
      .supplyRandomExcessCalculation,
      .deriveKineticVisibleMotion],
    outputs := [.kineticResult] }

def probabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .probabilityBranching,
    kind := .equiprobableBinomialExcess,
    dependsOn := [],
    steps := [.stateBinomialSetup, .supplyBinomialSupport,
      .derivePredictiveBranching],
    outputs := [.predictiveBranching] }

def smallRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .smallParticlePersistence,
    kind := .persistentDirectionRandomFlight,
    dependsOn := [.kineticImpulses],
    steps := [.stateSmallParticleConditions, .stateSmallParticleSetup,
      .supplyPersistentPathCalculation,
      .deriveSmallParticleSpread, .deriveSmallAngleTruncationGap,
      .deriveFoundationalSmallAngleApproximation],
    outputs := [.smallSpread, .smallAngleTruncationGap,
      .foundationalApproximation] }

def largeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .largeParticleDrag,
    kind := .relaxationAndStokesResistance,
    dependsOn := [.kineticImpulses],
    steps := [.stateLargeParticleConditions, .stateLargeParticleSetup,
      .supplyRelaxationDragCalculation,
      .deriveLargeParticleSpread, .deriveCorrectedRelaxationFactor],
    outputs := [.largeSpread, .correctedRelaxationFactor] }

def diffusionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .diffusion, kind := .gasKineticDiffusionAnalogy,
    dependsOn := [.smallParticlePersistence],
    steps := [.stateSpreadBridge, .stateDiffusionConditions,
      .stateDiffusionSetup,
      .supplyDiffusionCalculation, .deriveDiffusion],
    outputs := [.diffusionResult] }

def stabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .suspensionStability, kind := .gravityDiffusionStability,
    dependsOn := [.diffusion],
    steps := [.stateSuspensionBridge, .stateSuspensionConditions,
      .stateSuspensionSetup,
      .supplySuspensionCalculation, .deriveStabilityResult],
    outputs := [.stabilityResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .approximationAndVerificationAssessment,
    dependsOn := [.experimentalExclusions, .kineticImpulses,
      .probabilityBranching, .smallParticlePersistence,
      .largeParticleDrag, .diffusion, .suspensionStability],
    steps := [.stateScopeAssessment, .retainQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [experimentalRoute, kineticRoute, probabilityRoute, smallRoute,
    largeRoute, diffusionRoute, stabilityRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Smoluchowski kinetic theory of Brownian motion (1906)"
    sources :=
      [originalPaper "pp. 756-780" "complete original journal article"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedConclusion }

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
    experimentalRoute.dependsOn = [] ∧
      kineticRoute.dependsOn = [.experimentalExclusions] ∧
      probabilityRoute.dependsOn = [] ∧
      smallRoute.dependsOn = [.kineticImpulses] ∧
      largeRoute.dependsOn = [.kineticImpulses] ∧
      diffusionRoute.dependsOn = [.smallParticlePersistence] ∧
      stabilityRoute.dependsOn = [.diffusion] ∧
      scopeRoute.dependsOn =
        [.experimentalExclusions, .kineticImpulses,
          .probabilityBranching, .smallParticlePersistence,
          .largeParticleDrag, .diffusion, .suspensionStability] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds experimentalRoute = [] ∧
      routedArgument.routeDependencyIds kineticRoute =
        [.experimentalExclusions] ∧
      routedArgument.routeDependencyIds probabilityRoute = [] ∧
      routedArgument.routeDependencyIds smallRoute =
        [.kineticImpulses, .experimentalExclusions] ∧
      routedArgument.routeDependencyIds largeRoute =
        [.kineticImpulses, .experimentalExclusions] ∧
      routedArgument.routeDependencyIds diffusionRoute =
        [.smallParticlePersistence, .kineticImpulses,
          .experimentalExclusions] ∧
      routedArgument.routeDependencyIds stabilityRoute =
        [.diffusion, .smallParticlePersistence, .kineticImpulses,
          .experimentalExclusions] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.experimentalExclusions, .kineticImpulses,
          .probabilityBranching, .smallParticlePersistence,
          .largeParticleDrag, .diffusion, .suspensionStability] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    experimentalRoute.outputs = [.exclusionResult] ∧
      kineticRoute.outputs = [.kineticResult] ∧
      probabilityRoute.outputs = [.predictiveBranching] ∧
      smallRoute.outputs = [.smallSpread, .smallAngleTruncationGap,
        .foundationalApproximation] ∧
      largeRoute.outputs = [.largeSpread, .correctedRelaxationFactor] ∧
      diffusionRoute.outputs = [.diffusionResult] ∧
      stabilityRoute.outputs = [.stabilityResult] ∧
      scopeRoute.outputs = [.qualifiedConclusion] := by
  native_decide

-- These are the paper-local physical conditions introduced independently of
-- the earlier route outputs with which later setup steps combine them.
theorem local_condition_steps_are_independent_hypotheses :
    argument.stepRule? .stateKineticConditions =
        some ([], .kineticConditions) ∧
      argument.stepRule? .stateSmallParticleConditions =
        some ([], .smallConditions) ∧
      argument.stepRule? .stateLargeParticleConditions =
        some ([], .largeConditions) ∧
      argument.stepRule? .stateDiffusionConditions =
        some ([], .diffusionConditions) ∧
      argument.stepRule? .stateSuspensionConditions =
        some ([], .suspensionConditions) := by
  native_decide

-- These atoms are implication-valued source contracts. The result steps
-- below apply them to selected setups; the setup does not manufacture its
-- own calculation or interpretive bridge.
theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .assessExternalCauses =
        some ([], .causeAssessment) ∧
      argument.stepRule? .supplyBinomialSupport =
        some ([], .binomialCalculation) ∧
      argument.stepRule? .supplyRandomExcessCalculation =
        some ([], .kineticCalculation) ∧
      argument.stepRule? .supplyPersistentPathCalculation =
        some ([], .persistentCalculation) ∧
      argument.stepRule? .supplyRelaxationDragCalculation =
        some ([], .dragCalculation) ∧
      argument.stepRule? .stateSpreadBridge =
        some ([], .spreadBridge) ∧
      argument.stepRule? .supplyDiffusionCalculation =
        some ([], .diffusionCalculation) ∧
      argument.stepRule? .stateSuspensionBridge =
        some ([], .suspensionBridge) ∧
      argument.stepRule? .supplySuspensionCalculation =
        some ([], .suspensionCalculation) := by
  native_decide

theorem dependent_setup_steps_apply_local_and_certified_inputs :
    argument.stepRule? .stateKineticSetup =
        some ([.exclusionResult, .kineticConditions], .kineticSetup) ∧
      argument.stepRule? .stateSmallParticleSetup =
        some ([.kineticResult, .smallConditions], .smallSetup) ∧
      argument.stepRule? .stateLargeParticleSetup =
        some ([.kineticResult, .largeConditions], .largeSetup) ∧
      argument.stepRule? .stateDiffusionSetup =
        some ([.smallSpread, .spreadBridge, .diffusionConditions],
          .diffusionSetup) ∧
      argument.stepRule? .stateSuspensionSetup =
        some ([.diffusionResult, .suspensionBridge,
          .suspensionConditions],
          .suspensionSetup) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveNamedExclusions =
        some ([.experimentalRecord, .causeAssessment],
          .exclusionResult) ∧
      argument.stepRule? .derivePredictiveBranching =
        some ([.binomialSetup, .binomialCalculation],
          .predictiveBranching) ∧
      argument.stepRule? .deriveKineticVisibleMotion =
        some ([.kineticSetup, .kineticCalculation], .kineticResult) ∧
      argument.stepRule? .deriveSmallParticleSpread =
        some ([.smallSetup, .persistentCalculation], .smallSpread) ∧
      argument.stepRule? .deriveSmallAngleTruncationGap =
        some ([.smallSpread], .smallAngleTruncationGap) ∧
      argument.stepRule? .deriveFoundationalSmallAngleApproximation =
        some ([.smallAngleTruncationGap, .smallSetup],
          .foundationalApproximation) ∧
      argument.stepRule? .deriveLargeParticleSpread =
        some ([.largeSetup, .dragCalculation], .largeSpread) ∧
      argument.stepRule? .deriveCorrectedRelaxationFactor =
        some ([.largeSpread], .correctedRelaxationFactor) ∧
      argument.stepRule? .deriveDiffusion =
        some ([.diffusionSetup, .diffusionCalculation],
          .diffusionResult) ∧
      argument.stepRule? .deriveStabilityResult =
        some ([.suspensionSetup, .suspensionCalculation],
          .stabilityResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.exclusionResult, .kineticResult, .smallSpread,
          .largeSpread, .diffusionResult, .stabilityResult,
          .predictiveBranching, .scopeAssessment],
          .qualifiedConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .stateKineticSetup =
        some ([.exclusionResult, .kineticConditions], .kineticSetup) ∧
      argument.stepRule? .stateSmallParticleSetup =
        some ([.kineticResult, .smallConditions], .smallSetup) ∧
      argument.stepRule? .stateLargeParticleSetup =
        some ([.kineticResult, .largeConditions], .largeSetup) ∧
      argument.stepRule? .stateDiffusionSetup =
        some ([.smallSpread, .spreadBridge, .diffusionConditions],
          .diffusionSetup) ∧
      argument.stepRule? .stateSuspensionSetup =
        some ([.diffusionResult, .suspensionBridge,
          .suspensionConditions],
          .suspensionSetup) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.exclusionResult, .kineticResult, .smallSpread,
          .largeSpread, .diffusionResult, .stabilityResult,
          .predictiveBranching, .scopeAssessment],
          .qualifiedConclusion) := by
  native_decide

theorem persistent_path_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .smallSpread .controlledApproximation := by
  decide

theorem large_particle_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .largeSpread .controlledApproximation := by
  decide

theorem diffusion_retains_explicit_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .diffusionResult .interpretiveInference := by
  decide

theorem final_scope_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.SmoluchowskiBrownian1906
