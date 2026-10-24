import PhysicsLogic.Logic.Route

/-!
# Linde-Linde-Mezhlumian 1993 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The physical semantics are in
`PhysicsLogic.Papers.LindeLindeMezhlumian1993`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LindeLindeMezhlumian1993

open PhysicsLogic.Logic

inductive Atom where
  | ordinaryDiffusionSetup
  | brownianStepSpreadCalculation
  | linearFieldVariance
  | rootTimeFieldSpread
  | comovingDiffusionCalculation
  | comovingFormula
  | ordinaryComovingDiffusion
  | selfReproductionSetup
  | microstationarityCalculation
  | independentDaughterDomains
  | localStationarity
  | expectedVolumeMeaning
  | firstOrderExpansionSplit
  | generatorIdentification
  | expectedVolumeCalculation
  | expectedVolumeEquation
  | densityDerivative
  | adjointOperators
  | kolmogorovCalculation
  | branchingFormula
  | backwardBranchingEquation
  | forwardBranchingEquation
  | boundaryControlledSetup
  | solvedStationaryModelClass
  | stationaryVolumeCalculation
  | clockSelectedDistributions
  | physicalVolumeStationarity
  | comovingNonstationarity
  | distinctMeasureStatus
  | clockDependenceCalculation
  | clockRobustSensitiveStationarity
  | highFieldDistributionFeedsPostInflation
  | inheritanceCalculation
  | postInflationaryStationarity
  | runawaySetup
  | runawayCalculation
  | noUniversalGlobalStationarity
  | paperScopeAssessment
  | unresolvedInvariantScope
deriving DecidableEq, Repr

inductive ClaimId where
  | ordinaryDiffusionSetup
  | brownianStepSpreadCalculation
  | linearFieldVariance
  | rootTimeFieldSpread
  | comovingDiffusionCalculation
  | comovingFormula
  | ordinaryComovingDiffusion
  | selfReproductionSetup
  | microstationarityCalculation
  | independentDaughterDomains
  | localStationarity
  | expectedVolumeMeaning
  | firstOrderExpansionSplit
  | generatorIdentification
  | expectedVolumeCalculation
  | expectedVolumeEquation
  | densityDerivative
  | adjointOperators
  | kolmogorovCalculation
  | branchingFormula
  | backwardBranchingEquation
  | forwardBranchingEquation
  | boundaryControlledSetup
  | solvedStationaryModelClass
  | stationaryVolumeCalculation
  | clockSelectedDistributions
  | physicalVolumeStationarity
  | comovingNonstationarity
  | distinctMeasureStatus
  | clockDependenceCalculation
  | clockRobustSensitiveStationarity
  | highFieldDistributionFeedsPostInflation
  | inheritanceCalculation
  | postInflationaryStationarity
  | runawaySetup
  | runawayCalculation
  | noUniversalGlobalStationarity
  | paperScopeAssessment
  | unresolvedInvariantScope
deriving DecidableEq, Repr

inductive StepId where
  | stateOrdinaryDiffusionSetup
  | supplyBrownianStepSpreadCalculation
  | deriveLinearFieldVariance
  | deriveRootTimeFieldSpread
  | supplyComovingDiffusionCalculation
  | retainComovingFormula
  | deriveOrdinaryComovingDiffusion
  | stateSelfReproductionSetup
  | supplyMicrostationarityCalculation
  | deriveIndependentDaughters
  | deriveLocalStationarity
  | defineExpectedVolumeMeaning
  | stateFirstOrderSplit
  | identifyDiffusionGenerator
  | supplyExpectedVolumeCalculation
  | deriveExpectedVolumeEquation
  | identifyDensityDerivative
  | identifyAdjointOperators
  | supplyKolmogorovCalculation
  | retainBranchingFormula
  | deriveBackwardEquation
  | deriveForwardEquation
  | stateBoundaryControlledSetup
  | selectSolvedModelClass
  | supplyStationaryVolumeCalculation
  | deriveClockSelections
  | derivePhysicalVolumeStationarity
  | establishComovingNonstationarity
  | distinguishMeasureStatus
  | supplyClockDependenceCalculation
  | deriveClockRobustSensitiveStationarity
  | stateHighFieldFeed
  | supplyInheritanceCalculation
  | derivePostInflationaryStationarity
  | stateRunawaySetup
  | supplyRunawayCalculation
  | deriveNoUniversalGlobalStationarity
  | statePaperScope
  | retainUnresolvedInvariantScope
deriving DecidableEq, Repr

inductive RouteId where
  | ordinaryDiffusion
  | microstationarity
  | branchingDiffusion
  | boundaryStationarity
  | measureDistinction
  | clockDependence
  | postInflationaryInheritance
  | runawayAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | randomPhaseFieldDiffusion
  | localSelfReproduction
  | physicalVolumeBranching
  | boundaryControlledSpectralStationarity
  | comovingVersusVolumeWeighting
  | timeParametrizationComparison
  | stationaryFlowInheritance
  | nonuniversalityAndOpenObligations
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Linde, D. Linde, and A. Mezhlumian, From the Big Bang Theory to the Theory of a Stationary Universe, arXiv:gr-qc/9306035v1 (1993)"
    locator := locator
    relation := relation }

def printedPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("original preprint p. " ++ toString number ++ ": " ++ description)
      relation

def chapter
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("chapter " ++ toString number ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .ordinaryDiffusionSetup .ordinaryDiffusionSetup .setupPremise
      [chapter 2 "random-phase field increments delta_phi = H/(2 pi) occur once per Hubble time delta_t = H^-1 for a light massless field, with N = H t",
       chapter 3 "the classical drift term is suppressed in the flat-potential limit used to determine the diffusion coefficient"],
    paperClaim .brownianStepSpreadCalculation
      .brownianStepSpreadCalculation .intermediate
      [chapter 2 "the equations labeled E23, E23a0, and E23a count Brownian field steps to obtain the variance and rms spread" .reconstructedStep],
    paperClaim .linearFieldVariance .linearFieldVariance .mainConclusion
      [chapter 2 "equation labeled E23a0 gives <phi^2> = H^3 t/(4 pi^2), while E23b gives the distinct light-mass limit 3 H^4/(8 pi^2 m^2)"],
    paperClaim .rootTimeFieldSpread .rootTimeFieldSpread .mainConclusion
      [chapter 2 "equation labeled E23a gives sqrt(<phi^2>) = H sqrt(H t)/(2 pi), with diffusion coefficient D = H^3/(8 pi^2)"],
    paperClaim .comovingDiffusionCalculation
      .comovingDiffusionCalculation .intermediate
      [chapter 3 "the equations labeled E37a, m1, m1a, and E37b derive the flat-potential comoving diffusion coefficient from the Langevin description" .reconstructedStep],
    paperClaim .comovingFormula .comovingFormula .intermediate
      [chapter 3 "retain the Langevin equation m1, beta-dependent equation E3711, and continuity equations E37111a-E37111b as typed value relations"],
    paperClaim .ordinaryComovingDiffusion .ordinaryComovingDiffusion
      .mainConclusion
      [chapter 3 "the flat-potential specialization of equations E37a and E3711 gives ordinary comoving diffusion for the scalar-field distribution"],
    paperClaim .selfReproductionSetup .selfReproductionSetup .setupPremise
      [chapter 2 "self-reproduction begins in sufficiently large inflationary h-regions at sub-Planckian field values"],
    paperClaim .microstationarityCalculation .microstationarityCalculation
      .intermediate
      [printedPage 63 "no-hair independence and repeated production give statistically identical local inflationary domains" .reconstructedStep],
    paperClaim .independentDaughterDomains .independentDaughterDomains
      .intermediate
      [printedPage 46 "daughter domains lose causal contact after a Hubble time; e^3/2 of e^3 daughter h-regions have rising field and reproduce as exp[(3-ln 2) H t]"],
    paperClaim .localStationarity .localStationarity .mainConclusion
      [printedPage 63 "local or microstationarity follows from self-reproduction and does not require Planck-density physics"],
    paperClaim .expectedVolumeMeaning .expectedVolumeMeaning .termDefinition
      [printedPage 45 "equations (5.4)-(5.5) define the expected number or physical volume of h-regions in a field interval"],
    paperClaim .firstOrderExpansionSplit .firstOrderExpansionSplit
      .setupPremise
      [printedPage 46 "equation (5.6) splits first-order evolution into a diffused parent contribution and an independently evolving expansion contribution"],
    paperClaim .generatorIdentification .generatorIdentification
      .setupPremise
      [printedPage 46 "equations (5.8)-(5.9) import the diffusion generator from the Langevin equation"],
    paperClaim .expectedVolumeCalculation .expectedVolumeCalculation
      .intermediate
      [printedPage 46 "equations (5.6)-(5.10) derive the expected-volume evolution equation" .reconstructedStep],
    paperClaim .expectedVolumeEquation .expectedVolumeEquation .intermediate
      [printedPage 46 "equation (5.10) is diffusion plus the 3H physical-volume branching term"],
    paperClaim .densityDerivative .densityDerivative .termDefinition
      [printedPage 46 "equation (5.11) defines P_p as the field-endpoint derivative of expected volume"],
    paperClaim .adjointOperators .adjointOperators .setupPremise
      [printedPage 47 "equations (5.14)-(5.16) use the adjoint diffusion operator"],
    paperClaim .kolmogorovCalculation .kolmogorovCalculation .intermediate
      [printedPage 47 "equations (5.12)-(5.17) derive backward and forward branching equations" .reconstructedStep],
    paperClaim .branchingFormula .branchingFormula .intermediate
      [printedPage 46 "retain equations (5.9)-(5.11) for the diffusion generator, expected-volume evolution, and endpoint density",
       printedPage 47 "retain equations (5.12)-(5.17) for backward and forward branching diffusion with the positive 3H term"],
    paperClaim .backwardBranchingEquation .backwardBranchingEquation
      .intermediate
      [printedPage 47 "equations (5.12)-(5.13) give the backward branching-diffusion equation"],
    paperClaim .forwardBranchingEquation .forwardBranchingEquation
      .mainConclusion
      [printedPage 47 "equations (5.14)-(5.17) give the forward Fokker-Planck equation with the 3H P_p term"],
    paperClaim .boundaryControlledSetup .boundaryControlledSetup
      .setupPremise
      [printedPage 48 "classical diffusion ends at the inflationary boundary and is ambiguous near the Planck boundary",
       printedPage 50 "high-field domains are discarded, suppressed, or cut off by boundary conditions"],
    paperClaim .solvedStationaryModelClass .solvedStationaryModelClass
      .setupPremise
      [printedPage 63 "the paper reports stationary normalized tilde P_p solutions for quartic and exponential potentials, while raw P_p grows with the leading eigenvalue"],
    paperClaim .stationaryVolumeCalculation .stationaryVolumeCalculation
      .intermediate
      [chapter 5 "spectral analysis gives P_p(phi,t|chi) = exp(lambda_1 t) psi_1(chi) pi_1(phi), tilde P_p = exp(-lambda_1 t) P_p, spectral gap lambda_1-lambda_2 > 0, and separate absorbing Planck boundaries" .reconstructedStep,
       chapter 6 "the calculation is repeated with a different time parametrization" .reconstructedStep],
    paperClaim .clockSelectedDistributions .clockSelectedDistributions
      .intermediate
      [chapter 6 "proper-time and scale-factor-time calculations select their respective stationary distributions"],
    paperClaim .physicalVolumeStationarity .physicalVolumeStationarity
      .mainConclusion
      [printedPage 63 "the normalized tilde P_p is stationary while unnormalized P_p grows as exp(lambda_1 t), in solved model classes under the stated boundary assumptions"],
    paperClaim .comovingNonstationarity .comovingNonstationarity
      .intermediate
      [printedPage 63 "P_c is nonstationary in realistic inflationary models"],
    paperClaim .distinctMeasureStatus .distinctMeasureStatus .mainConclusion
      [printedPage 63 "comoving and physical-volume probability distributions have different stationarity behavior"],
    paperClaim .clockDependenceCalculation .clockDependenceCalculation
      .intermediate
      [chapter 6 "the detailed distributions depend on time parametrization" .reconstructedStep],
    paperClaim .clockRobustSensitiveStationarity
      .clockRobustSensitiveStationarity .mainConclusion
      [chapter 6 "existence of self-reproduction and stationary normalized tilde P_p survives the t versus tau comparison while the detailed distributions differ"],
    paperClaim .highFieldDistributionFeedsPostInflation
      .highFieldDistributionFeedsPostInflation .setupPremise
      [printedPage 66 "rolling and diffusion feed low-field and post-inflationary regions from the stationary high-field source"],
    paperClaim .inheritanceCalculation .inheritanceCalculation .intermediate
      [printedPage 66 "the common exponential volume-growth rate makes relative fractions time-independent after a fixed delay" .reconstructedStep],
    paperClaim .postInflationaryStationarity .postInflationaryStationarity
      .mainConclusion
      [printedPage 66 "relative volume fractions can remain stationary even for post-inflationary regions"],
    paperClaim .runawaySetup .runawaySetup .setupPremise
      [printedPage 65 "asymptotically flat potentials and diffusion along an extended Planck boundary can avoid the suppressing boundary"],
    paperClaim .runawayCalculation .runawayCalculation .intermediate
      [printedPage 65 "runaway field evolution can prevent global stationary normalized tilde P_p" .reconstructedStep],
    paperClaim .noUniversalGlobalStationarity
      .noUniversalGlobalStationarity .mainConclusion
      [printedPage 63 "global or macrostationarity may or may not exist and does not follow from self-reproduction alone",
       printedPage 65 "explicit runaway classes are identified"],
    paperClaim .paperScopeAssessment .paperScopeAssessment .setupPremise
      [printedPage 75 "a correct quantum interpretation and an invariant formulation remain future problems"],
    paperClaim .unresolvedInvariantScope .unresolvedInvariantScope
      .mainConclusion
      [printedPage 75 "the paper does not establish a clock-independent invariant formulation or exact quantum interpretation"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateOrdinaryDiffusionSetup, premises := [],
      conclusion := .ordinaryDiffusionSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyBrownianStepSpreadCalculation,
      premises := [],
      conclusion := .brownianStepSpreadCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveLinearFieldVariance,
      premises := [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation],
      conclusion := .linearFieldVariance,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveRootTimeFieldSpread,
      premises := [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation],
      conclusion := .rootTimeFieldSpread,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyComovingDiffusionCalculation,
      premises := [],
      conclusion := .comovingDiffusionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .retainComovingFormula,
      premises := [.ordinaryDiffusionSetup, .comovingDiffusionCalculation],
      conclusion := .comovingFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveOrdinaryComovingDiffusion,
      premises := [.ordinaryDiffusionSetup, .comovingDiffusionCalculation],
      conclusion := .ordinaryComovingDiffusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateSelfReproductionSetup, premises := [],
      conclusion := .selfReproductionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMicrostationarityCalculation,
      premises := [],
      conclusion := .microstationarityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveIndependentDaughters,
      premises := [.selfReproductionSetup, .microstationarityCalculation],
      conclusion := .independentDaughterDomains,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveLocalStationarity,
      premises := [.selfReproductionSetup, .microstationarityCalculation],
      conclusion := .localStationarity,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .defineExpectedVolumeMeaning, premises := [],
      conclusion := .expectedVolumeMeaning, inference := .introduce,
      justification := .definition },
    { id := .stateFirstOrderSplit, premises := [],
      conclusion := .firstOrderExpansionSplit, inference := .approximation,
      justification := .controlledApproximation },
    { id := .identifyDiffusionGenerator, premises := [],
      conclusion := .generatorIdentification, inference := .transport,
      justification := .importedResult },
    { id := .supplyExpectedVolumeCalculation,
      premises := [],
      conclusion := .expectedVolumeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExpectedVolumeEquation,
      premises := [.expectedVolumeMeaning, .firstOrderExpansionSplit,
        .generatorIdentification, .expectedVolumeCalculation],
      conclusion := .expectedVolumeEquation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .identifyDensityDerivative, premises := [],
      conclusion := .densityDerivative, inference := .introduce,
      justification := .definition },
    { id := .identifyAdjointOperators, premises := [],
      conclusion := .adjointOperators, inference := .transport,
      justification := .importedResult },
    { id := .supplyKolmogorovCalculation,
      premises := [],
      conclusion := .kolmogorovCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainBranchingFormula,
      premises := [.expectedVolumeEquation, .densityDerivative,
        .adjointOperators, .kolmogorovCalculation],
      conclusion := .branchingFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveBackwardEquation,
      premises := [.expectedVolumeEquation, .densityDerivative,
        .adjointOperators, .kolmogorovCalculation],
      conclusion := .backwardBranchingEquation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveForwardEquation,
      premises := [.expectedVolumeEquation, .densityDerivative,
        .adjointOperators, .kolmogorovCalculation],
      conclusion := .forwardBranchingEquation,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateBoundaryControlledSetup,
      premises := [], conclusion := .boundaryControlledSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .selectSolvedModelClass,
      premises := [], conclusion := .solvedStationaryModelClass,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyStationaryVolumeCalculation,
      premises := [],
      conclusion := .stationaryVolumeCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveClockSelections,
      premises := [.forwardBranchingEquation, .boundaryControlledSetup,
        .solvedStationaryModelClass, .stationaryVolumeCalculation],
      conclusion := .clockSelectedDistributions,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .derivePhysicalVolumeStationarity,
      premises := [.forwardBranchingEquation, .boundaryControlledSetup,
        .solvedStationaryModelClass, .stationaryVolumeCalculation],
      conclusion := .physicalVolumeStationarity,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .establishComovingNonstationarity, premises := [],
      conclusion := .comovingNonstationarity, inference := .computation,
      justification := .paperDerivation },
    { id := .distinguishMeasureStatus,
      premises := [.physicalVolumeStationarity, .comovingNonstationarity],
      conclusion := .distinctMeasureStatus,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyClockDependenceCalculation,
      premises := [],
      conclusion := .clockDependenceCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveClockRobustSensitiveStationarity,
      premises := [.physicalVolumeStationarity, .clockSelectedDistributions,
        .clockDependenceCalculation],
      conclusion := .clockRobustSensitiveStationarity,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateHighFieldFeed, premises := [],
      conclusion := .highFieldDistributionFeedsPostInflation,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyInheritanceCalculation,
      premises := [],
      conclusion := .inheritanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePostInflationaryStationarity,
      premises := [.physicalVolumeStationarity,
        .highFieldDistributionFeedsPostInflation, .inheritanceCalculation],
      conclusion := .postInflationaryStationarity,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateRunawaySetup, premises := [],
      conclusion := .runawaySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRunawayCalculation, premises := [],
      conclusion := .runawayCalculation, inference := .computation,
      justification := .authorExpectation },
    { id := .deriveNoUniversalGlobalStationarity,
      premises := [.runawaySetup, .runawayCalculation],
      conclusion := .noUniversalGlobalStationarity,
      inference := .obstruction, justification := .paperDerivation },
    { id := .statePaperScope, premises := [],
      conclusion := .paperScopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainUnresolvedInvariantScope,
      premises := [.paperScopeAssessment],
      conclusion := .unresolvedInvariantScope,
      inference := .logicalComposition, justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateOrdinaryDiffusionSetup =>
      [chapter 2 "restrict the Brownian step argument to the random-phase light-field regime" .reconstructedStep,
       chapter 3 "take the flat-potential limit when fixing the diffusion coefficient" .reconstructedStep]
  | .supplyBrownianStepSpreadCalculation =>
      [chapter 2 "count N = Ht Brownian steps after equations E23-E23a" .reconstructedStep]
  | .deriveLinearFieldVariance =>
      [chapter 2 "obtain equation E23a0" .reconstructedStep]
  | .deriveRootTimeFieldSpread =>
      [chapter 2 "obtain equation E23a" .reconstructedStep]
  | .supplyComovingDiffusionCalculation =>
      [chapter 3 "derive the flat-potential diffusion coefficient using equations E37a, m1a, and E37b" .reconstructedStep]
  | .retainComovingFormula =>
      [chapter 3 "project m1, E3711, and E37111a-E37111b from the retained ordinary-diffusion setup and calculation" .reconstructedStep]
  | .deriveOrdinaryComovingDiffusion =>
      [chapter 3 "identify the flat-potential comoving scalar-field diffusion equation" .reconstructedStep]
  | .stateSelfReproductionSetup =>
      [chapter 2 "state the self-reproduction regime" .reconstructedStep]
  | .supplyMicrostationarityCalculation =>
      [printedPage 63 "apply no-hair independence to repeated h-region production" .reconstructedStep]
  | .deriveIndependentDaughters =>
      [printedPage 46 "separate daughter-domain evolution" .reconstructedStep]
  | .deriveLocalStationarity =>
      [printedPage 63 "identify microstationarity" .reconstructedStep]
  | .defineExpectedVolumeMeaning =>
      [printedPage 45 "define u and its physical-volume interpretation" .reconstructedStep]
  | .stateFirstOrderSplit =>
      [printedPage 46 "retain first order in delta t in equation (5.6)" .reconstructedStep]
  | .identifyDiffusionGenerator =>
      [printedPage 46 "import the generator from stochastic-process theory" .reconstructedStep]
  | .supplyExpectedVolumeCalculation =>
      [printedPage 46 "derive equations (5.7)-(5.10)" .reconstructedStep]
  | .deriveExpectedVolumeEquation =>
      [printedPage 46 "obtain equation (5.10)" .reconstructedStep]
  | .identifyDensityDerivative =>
      [printedPage 46 "define P_p by equation (5.11)" .reconstructedStep]
  | .identifyAdjointOperators =>
      [printedPage 47 "use equation (5.15)" .reconstructedStep]
  | .supplyKolmogorovCalculation =>
      [printedPage 47 "derive equations (5.12)-(5.17)" .reconstructedStep]
  | .retainBranchingFormula =>
      [printedPage 46 "project equations (5.9)-(5.11) from the expected-volume route" .reconstructedStep,
       printedPage 47 "project equations (5.12)-(5.17) from the Kolmogorov calculation" .reconstructedStep]
  | .deriveBackwardEquation =>
      [printedPage 47 "obtain the backward equation" .reconstructedStep]
  | .deriveForwardEquation =>
      [printedPage 47 "obtain the forward equation" .reconstructedStep]
  | .stateBoundaryControlledSetup =>
      [printedPage 50 "state the high-field cutoff or suppression assumptions" .reconstructedStep]
  | .selectSolvedModelClass =>
      [printedPage 63 "select quartic or exponential potentials" .reconstructedStep]
  | .supplyStationaryVolumeCalculation =>
      [chapter 5 "solve the leading spectral problem" .reconstructedStep,
       chapter 6 "repeat under tau time" .reconstructedStep]
  | .deriveClockSelections =>
      [chapter 6 "retain the clock-indexed distributions" .reconstructedStep]
  | .derivePhysicalVolumeStationarity =>
      [printedPage 63 "state scoped normalized tilde P_p stationarity while raw P_p grows" .reconstructedStep]
  | .establishComovingNonstationarity =>
      [printedPage 63 "state realistic P_c nonstationarity" .reconstructedStep]
  | .distinguishMeasureStatus =>
      [printedPage 63 "contrast P_c with P_p" .reconstructedStep]
  | .supplyClockDependenceCalculation =>
      [chapter 6 "compare detailed t and tau distributions" .reconstructedStep]
  | .deriveClockRobustSensitiveStationarity =>
      [chapter 6 "separate qualitative existence from distributional detail" .reconstructedStep]
  | .stateHighFieldFeed =>
      [printedPage 66 "state downward flow from the stationary high-field source" .reconstructedStep]
  | .supplyInheritanceCalculation =>
      [printedPage 66 "propagate the common growth rate through a fixed delay" .reconstructedStep]
  | .derivePostInflationaryStationarity =>
      [printedPage 66 "obtain time-independent relative post-inflationary fractions" .reconstructedStep]
  | .stateRunawaySetup =>
      [printedPage 65 "state the runaway potential classes" .reconstructedStep]
  | .supplyRunawayCalculation =>
      [printedPage 65 "assess absence of global stationarity" .reconstructedStep]
  | .deriveNoUniversalGlobalStationarity =>
      [printedPage 63 "separate microstationarity from optional macrostationarity" .reconstructedStep]
  | .statePaperScope =>
      [printedPage 75 "record unresolved interpretation and invariance" .reconstructedStep]
  | .retainUnresolvedInvariantScope =>
      [printedPage 75 "do not promote open problems to established results" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def ordinaryDiffusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ordinaryDiffusion, kind := .randomPhaseFieldDiffusion,
    dependsOn := [],
    steps := [.stateOrdinaryDiffusionSetup,
      .supplyBrownianStepSpreadCalculation, .deriveLinearFieldVariance,
      .deriveRootTimeFieldSpread, .supplyComovingDiffusionCalculation,
      .retainComovingFormula, .deriveOrdinaryComovingDiffusion],
    outputs := [.linearFieldVariance, .rootTimeFieldSpread,
      .comovingFormula, .ordinaryComovingDiffusion] }

def microstationarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .microstationarity, kind := .localSelfReproduction,
    dependsOn := [],
    steps := [.stateSelfReproductionSetup,
      .supplyMicrostationarityCalculation, .deriveIndependentDaughters,
      .deriveLocalStationarity],
    outputs := [.independentDaughterDomains, .localStationarity] }

def branchingDiffusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .branchingDiffusion, kind := .physicalVolumeBranching,
    dependsOn := [],
    steps := [.defineExpectedVolumeMeaning, .stateFirstOrderSplit,
      .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
      .deriveExpectedVolumeEquation, .identifyDensityDerivative,
      .identifyAdjointOperators, .supplyKolmogorovCalculation,
      .retainBranchingFormula, .deriveBackwardEquation,
      .deriveForwardEquation],
    outputs := [.expectedVolumeEquation, .branchingFormula,
      .backwardBranchingEquation,
      .forwardBranchingEquation] }

def boundaryStationarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryStationarity,
    kind := .boundaryControlledSpectralStationarity,
    dependsOn := [.branchingDiffusion],
    steps := [.stateBoundaryControlledSetup, .selectSolvedModelClass,
      .supplyStationaryVolumeCalculation, .deriveClockSelections,
      .derivePhysicalVolumeStationarity],
    outputs := [.clockSelectedDistributions, .physicalVolumeStationarity] }

def measureDistinctionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .measureDistinction, kind := .comovingVersusVolumeWeighting,
    dependsOn := [.boundaryStationarity],
    steps := [.establishComovingNonstationarity,
      .distinguishMeasureStatus],
    outputs := [.distinctMeasureStatus] }

def clockDependenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .clockDependence, kind := .timeParametrizationComparison,
    dependsOn := [.boundaryStationarity],
    steps := [.supplyClockDependenceCalculation,
      .deriveClockRobustSensitiveStationarity],
    outputs := [.clockRobustSensitiveStationarity] }

def postInflationaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .postInflationaryInheritance,
    kind := .stationaryFlowInheritance,
    dependsOn := [.boundaryStationarity],
    steps := [.stateHighFieldFeed, .supplyInheritanceCalculation,
      .derivePostInflationaryStationarity],
    outputs := [.postInflationaryStationarity] }

def runawayAndScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .runawayAndScope, kind := .nonuniversalityAndOpenObligations,
    dependsOn := [],
    steps := [.stateRunawaySetup, .supplyRunawayCalculation,
      .deriveNoUniversalGlobalStationarity, .statePaperScope,
      .retainUnresolvedInvariantScope],
    outputs := [.noUniversalGlobalStationarity,
      .unresolvedInvariantScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [ordinaryDiffusionRoute, microstationarityRoute, branchingDiffusionRoute,
    boundaryStationarityRoute, measureDistinctionRoute,
    clockDependenceRoute, postInflationaryRoute, runawayAndScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Linde-Linde-Mezhlumian branching diffusion and stationary-universe argument (1993)"
    sources :=
      [originalPaper "complete original v1 preprint, pp. 1-75"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .clockRobustSensitiveStationarity }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    ordinaryDiffusionRoute.dependsOn = [] ∧
      microstationarityRoute.dependsOn = [] ∧
      branchingDiffusionRoute.dependsOn = [] ∧
      boundaryStationarityRoute.dependsOn = [.branchingDiffusion] ∧
      measureDistinctionRoute.dependsOn = [.boundaryStationarity] ∧
      clockDependenceRoute.dependsOn = [.boundaryStationarity] ∧
      postInflationaryRoute.dependsOn = [.boundaryStationarity] ∧
      runawayAndScopeRoute.dependsOn = [] := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyBrownianStepSpreadCalculation =
        some ([], .brownianStepSpreadCalculation) ∧
      argument.stepRule? .supplyComovingDiffusionCalculation =
        some ([], .comovingDiffusionCalculation) ∧
      argument.stepRule? .supplyMicrostationarityCalculation =
        some ([], .microstationarityCalculation) ∧
      argument.stepRule? .supplyExpectedVolumeCalculation =
        some ([], .expectedVolumeCalculation) ∧
      argument.stepRule? .supplyKolmogorovCalculation =
        some ([], .kolmogorovCalculation) ∧
      argument.stepRule? .supplyStationaryVolumeCalculation =
        some ([], .stationaryVolumeCalculation) ∧
      argument.stepRule? .supplyClockDependenceCalculation =
        some ([], .clockDependenceCalculation) ∧
      argument.stepRule? .supplyInheritanceCalculation =
        some ([], .inheritanceCalculation) ∧
      argument.stepRule? .supplyRunawayCalculation =
        some ([], .runawayCalculation) := by
  decide

theorem diffusion_and_branching_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveLinearFieldVariance =
        some ([.ordinaryDiffusionSetup, .brownianStepSpreadCalculation],
          .linearFieldVariance) ∧
      argument.stepRule? .deriveRootTimeFieldSpread =
        some ([.ordinaryDiffusionSetup, .brownianStepSpreadCalculation],
          .rootTimeFieldSpread) ∧
      argument.stepRule? .retainComovingFormula =
        some ([.ordinaryDiffusionSetup, .comovingDiffusionCalculation],
          .comovingFormula) ∧
      argument.stepRule? .deriveOrdinaryComovingDiffusion =
        some ([.ordinaryDiffusionSetup, .comovingDiffusionCalculation],
          .ordinaryComovingDiffusion) ∧
      argument.stepRule? .deriveIndependentDaughters =
        some ([.selfReproductionSetup, .microstationarityCalculation],
          .independentDaughterDomains) ∧
      argument.stepRule? .deriveLocalStationarity =
        some ([.selfReproductionSetup, .microstationarityCalculation],
          .localStationarity) ∧
      argument.stepRule? .deriveExpectedVolumeEquation =
        some ([.expectedVolumeMeaning, .firstOrderExpansionSplit,
          .generatorIdentification, .expectedVolumeCalculation],
          .expectedVolumeEquation) ∧
      argument.stepRule? .retainBranchingFormula =
        some ([.expectedVolumeEquation, .densityDerivative,
          .adjointOperators, .kolmogorovCalculation],
          .branchingFormula) ∧
      argument.stepRule? .deriveBackwardEquation =
        some ([.expectedVolumeEquation, .densityDerivative,
          .adjointOperators, .kolmogorovCalculation],
          .backwardBranchingEquation) ∧
      argument.stepRule? .deriveForwardEquation =
        some ([.expectedVolumeEquation, .densityDerivative,
          .adjointOperators, .kolmogorovCalculation],
          .forwardBranchingEquation) := by
  decide

theorem formula_routes_expose_comoving_and_branching_equations :
    argument.stepRule? .retainComovingFormula =
        some ([.ordinaryDiffusionSetup, .comovingDiffusionCalculation],
          .comovingFormula) ∧
      argument.stepRule? .retainBranchingFormula =
        some ([.expectedVolumeEquation, .densityDerivative,
          .adjointOperators, .kolmogorovCalculation],
          .branchingFormula) ∧
      ordinaryDiffusionRoute.outputs =
        [.linearFieldVariance, .rootTimeFieldSpread,
          .comovingFormula, .ordinaryComovingDiffusion] ∧
        branchingDiffusionRoute.outputs =
          [.expectedVolumeEquation, .branchingFormula,
            .backwardBranchingEquation, .forwardBranchingEquation] := by
  decide

theorem stationarity_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveClockSelections =
        some ([.forwardBranchingEquation, .boundaryControlledSetup,
          .solvedStationaryModelClass, .stationaryVolumeCalculation],
          .clockSelectedDistributions) ∧
      argument.stepRule? .derivePhysicalVolumeStationarity =
        some ([.forwardBranchingEquation, .boundaryControlledSetup,
          .solvedStationaryModelClass, .stationaryVolumeCalculation],
          .physicalVolumeStationarity) ∧
      argument.stepRule? .distinguishMeasureStatus =
        some ([.physicalVolumeStationarity, .comovingNonstationarity],
          .distinctMeasureStatus) ∧
      argument.stepRule? .deriveClockRobustSensitiveStationarity =
        some ([.physicalVolumeStationarity, .clockSelectedDistributions,
          .clockDependenceCalculation], .clockRobustSensitiveStationarity) ∧
      argument.stepRule? .derivePostInflationaryStationarity =
        some ([.physicalVolumeStationarity,
          .highFieldDistributionFeedsPostInflation, .inheritanceCalculation],
          .postInflationaryStationarity) := by
  decide

theorem scope_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveNoUniversalGlobalStationarity =
        some ([.runawaySetup, .runawayCalculation],
          .noUniversalGlobalStationarity) ∧
      argument.stepRule? .retainUnresolvedInvariantScope =
        some ([.paperScopeAssessment], .unresolvedInvariantScope) := by
  decide

theorem dependent_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep
        .physicalVolumeStationarity .deriveForwardEquation ∧
      argument.ClaimReliesOnStep
        .distinctMeasureStatus .derivePhysicalVolumeStationarity ∧
      argument.ClaimReliesOnStep
        .clockRobustSensitiveStationarity
          .derivePhysicalVolumeStationarity ∧
      argument.ClaimReliesOnStep
        .postInflationaryStationarity .derivePhysicalVolumeStationarity := by
  decide

theorem stationary_volume_conclusion_retains_deferred_spectral_input :
    argument.ClaimReliesOnJustification
      .physicalVolumeStationarity .deferredCalculation := by decide

theorem invariant_scope_remains_an_open_obligation :
    argument.ClaimReliesOnJustification
      .unresolvedInvariantScope .openObligation := by decide

end PhysicsLogic.Papers.LindeLindeMezhlumian1993
