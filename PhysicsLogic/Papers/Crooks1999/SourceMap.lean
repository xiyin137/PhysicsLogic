import PhysicsLogic.Logic.Route

/-!
# Crooks 1999 Source Map

This module records primary-source provenance and route order. The physical
semantics and checked deductions remain in `PhysicsLogic.Papers.Crooks1999`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Crooks1999

open PhysicsLogic.Logic

inductive Atom where
  | generalSetup
  | microscopicReversibility
  | microscopicPathStateBalanceDistinction
  | entropyDefinition
  | entropyOddness
  | pathRatioCalculation
  | distributionCalculation
  | pathWeightRatio
  | fluctuationRelation

  | reverseDistributionNormalized
  | entropyAverageDefinition
  | entropyIntegralCalculation
  | entropyIdentity
  | entropyJensenCalculation
  | meanEntropyDefinition
  | meanEntropyNonnegative

  | equilibriumSetup
  | canonicalEndpointDensities
  | energyDifferenceEquation
  | firstLawEquation
  | bathEntropyEquation
  | heatOddness
  | equilibriumReductionCalculation
  | entropyWorkEquation
  | workDistributionCalculation
  | workFluctuationRelation
  | printedWorkCoefficientComparison
  | workAverageDefinition
  | workIdentityCalculation
  | nonequilibriumWorkRelation
  | betaPositive
  | meanWorkDefinition
  | workJensenCalculation
  | meanWorkBound

  | steadyStateSetup
  | steadyStateReversalCalculation
  | steadyStateEntropyOddness
  | forwardReverseDistributionsCoincide
  | steadyStateFluctuationRelation

  | longTimeSetup
  | heatDominance
  | heatApproximationCalculation
  | heatFluctuationApproximation
  | weaklyCorrelatedIncrements
  | gaussianEntropyProduction
  | gaussianCalculation
  | gaussianFluctuationDissipation
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | microReversibility
  | pathStateBalanceDistinction
  | entropyEquation
  | oddness
  | pathCalculation
  | distributionPushforward
  | pathRatio
  | fluctuationTheorem

  | reverseNormalization
  | entropyAverage
  | entropyIntegration
  | exponentialEntropyIdentity
  | entropyJensen
  | entropyMean
  | secondLawMean

  | equilibriumEndpoints
  | canonicalDensities
  | endpointEnergyDifference
  | firstLaw
  | bathEntropy
  | heatOdd
  | equilibriumReduction
  | entropyWork
  | workDistributionTransfer
  | workFluctuation
  | workCoefficientComparison
  | workAverage
  | workIdentityTransfer
  | jarzynskiRelation
  | positiveBeta
  | workMean
  | workJensen
  | workBound

  | steadySetup
  | steadyReversal
  | steadyOddness
  | selfReverseDistributions
  | steadyFluctuation

  | longTimeRegime
  | heatDominates
  | heatTransfer
  | heatApproximation
  | weakCorrelation
  | gaussianDistribution
  | gaussianTransfer
  | fluctuationDissipation
deriving DecidableEq, Repr

inductive StepId where
  | stateGeneralSetup
  | stateMicroscopicReversibility
  | distinguishPathReversibilityFromStateDetailedBalance
  | stateEntropyDefinition
  | stateEntropyOddness
  | statePathRatioCalculation
  | stateDistributionCalculation
  | derivePathRatio
  | deriveFluctuationRelation

  | stateReverseNormalization
  | stateEntropyAverageDefinition
  | stateEntropyIntegralCalculation
  | deriveEntropyIdentity
  | stateEntropyJensenCalculation
  | stateMeanEntropyDefinition
  | deriveMeanSecondLaw

  | stateEquilibriumSetup
  | stateCanonicalDensities
  | stateEndpointEnergyDifference
  | stateFirstLaw
  | stateBathEntropy
  | stateHeatOddness
  | stateEquilibriumReduction
  | deriveEntropyWork
  | stateWorkDistributionCalculation
  | deriveWorkFluctuation
  | comparePrintedWorkCoefficient
  | stateWorkAverageDefinition
  | stateWorkIdentityCalculation
  | deriveWorkIdentity
  | statePositiveBeta
  | stateMeanWorkDefinition
  | stateWorkJensenCalculation
  | deriveMeanWorkBound

  | stateSteadySetup
  | stateSteadyReversalCalculation
  | deriveSteadyOddness
  | deriveSelfReverseDistributions
  | deriveSteadyFluctuation

  | stateLongTimeRegime
  | stateHeatDominance
  | stateHeatApproximationCalculation
  | deriveHeatApproximation
  | stateWeakCorrelation
  | stateGaussianDistribution
  | stateGaussianCalculation
  | deriveFluctuationDissipation
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "G. E. Crooks, The Gallavotti-Cohen Fluctuation Theorem and the Nonequilibrium Work Relation for Free Energy Differences (1999)"
    locator := locator
    relation := relation }

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("author TeX lines " ++ lines ++ ": " ++ description) relation

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .setup, formula := .atom .generalSetup, role := .setupPremise,
      sources :=
        [source "172-209, 720-731"
          "finite classical system, constant baths, stochastic Markovian ergodic dynamics"
          .directStatement,
         source "187-195, 322-345"
          "time-reversal definition and path-integration change of variables retain admissible involutive reversal transport"
          .reconstructedStep,
         source "282-345"
          "reversed endpoint densities, supported initial-density-weighted path measures, and normalized forward and reverse experiments"
          .reconstructedStep] },
    { id := .microReversibility,
      formula := .atom .microscopicReversibility,
      role := .setupPremise,
      sources :=
        [source "201-231" "path-level microscopic reversibility, equation (2)"
          .directStatement] },
    { id := .pathStateBalanceDistinction,
      formula := .atom .microscopicPathStateBalanceDistinction,
      role := .intermediate,
      sources :=
        [source "233-248"
          "reversed-protocol path microreversibility need not imply same-protocol state detailed balance"
          .directStatement] },
    { id := .entropyEquation, formula := .atom .entropyDefinition,
      role := .setupPremise,
      sources :=
        [source "250-281" "trajectory entropy production, equation (3)"
          .directStatement] },
    { id := .oddness, formula := .atom .entropyOddness,
      role := .setupPremise,
      sources :=
        [source "290-305" "entropy production must be odd under reversal"
          .directStatement] },
    { id := .pathCalculation, formula := .atom .pathRatioCalculation,
      role := .intermediate,
      sources :=
        [source "307-319" "combine equations (2)-(3) into a path-weight ratio"
          .reconstructedStep] },
    { id := .distributionPushforward,
      formula := .atom .distributionCalculation,
      role := .intermediate,
      sources :=
        [source "322-345"
          "normalized sum over paths after the reversed-path change of variables leading to equation (6)"
          .directStatement] },
    { id := .pathRatio, formula := .atom .pathWeightRatio,
      role := .intermediate,
      sources :=
        [source "307-319" "forward path weight divided by reversed path weight"
          .directStatement] },
    { id := .fluctuationTheorem, formula := .atom .fluctuationRelation,
      role := .mainConclusion,
      sources :=
        [source "77-89, 322-345"
          "finite-time forward-reverse entropy-production relation"
          .directStatement] },

    { id := .reverseNormalization,
      formula := .atom .reverseDistributionNormalized,
      role := .setupPremise,
      sources :=
        [source "139-146" "reverse entropy-production distribution integrates to one"
          .reconstructedStep] },
    { id := .entropyAverage, formula := .atom .entropyAverageDefinition,
      role := .setupPremise,
      sources :=
        [source "139-146" "exponential entropy-production average"
          .directStatement] },
    { id := .entropyIntegration,
      formula := .atom .entropyIntegralCalculation,
      role := .intermediate,
      sources :=
        [source "135-146" "integrate the fluctuation relation"
          .reconstructedStep] },
    { id := .exponentialEntropyIdentity,
      formula := .atom .entropyIdentity,
      role := .mainConclusion,
      sources :=
        [source "139-146" "average exp(-omega) equals one, equation (1)"
          .directStatement] },
    { id := .entropyJensen, formula := .atom .entropyJensenCalculation,
      role := .intermediate,
      sources :=
        [source "645-649" "convexity of the exponential"
          .reconstructedStep] },
    { id := .entropyMean, formula := .atom .meanEntropyDefinition,
      role := .setupPremise,
      sources :=
        [source "645-649" "ensemble mean entropy production"
          .directStatement] },
    { id := .secondLawMean, formula := .atom .meanEntropyNonnegative,
      role := .mainConclusion,
      sources :=
        [source "645-655" "mean entropy production is nonnegative"
          .reconstructedStep] },

    { id := .equilibriumEndpoints, formula := .atom .equilibriumSetup,
      role := .setupPremise,
      sources :=
        [source "414-425" "forward and reverse processes begin in exchanged equilibrium ensembles"
          .directStatement] },
    { id := .canonicalDensities,
      formula := .atom .canonicalEndpointDensities,
      role := .setupPremise,
      sources :=
        [source "431-445" "canonical endpoint probabilities, equation (7)"
          .directStatement] },
    { id := .endpointEnergyDifference,
      formula := .atom .energyDifferenceEquation,
      role := .setupPremise,
      sources :=
        [source "434-455" "endpoint energy difference along a realization"
          .reconstructedStep] },
    { id := .firstLaw, formula := .atom .firstLawEquation,
      role := .setupPremise,
      sources :=
        [source "449-455" "Delta E equals W plus Q"
          .directStatement] },
    { id := .bathEntropy, formula := .atom .bathEntropyEquation,
      role := .setupPremise,
      sources :=
        [source "258-280" "single heat bath contributes minus beta Q"
          .directStatement] },
    { id := .heatOdd, formula := .atom .heatOddness,
      role := .setupPremise,
      sources :=
        [source "223-227" "heat is odd under time reversal"
          .directStatement] },
    { id := .equilibriumReduction,
      formula := .atom .equilibriumReductionCalculation,
      role := .intermediate,
      sources :=
        [source "431-455" "canonical substitution and first-law reduction"
          .reconstructedStep] },
    { id := .entropyWork, formula := .atom .entropyWorkEquation,
      role := .mainConclusion,
      sources :=
        [source "445-455" "omega equals minus beta Delta F plus beta W, equation (8)"
          .directStatement] },
    { id := .workDistributionTransfer,
      formula := .atom .workDistributionCalculation,
      role := .intermediate,
      sources :=
        [source "457-465" "rewrite the entropy theorem as a work theorem"
          .reconstructedStep] },
    { id := .workFluctuation, formula := .atom .workFluctuationRelation,
      role := .mainConclusion,
      sources :=
        [source "445-465"
          "work distribution relation derived from equation (8); retain the beta multiplying Delta F"
          .reconstructedStep] },
    { id := .workCoefficientComparison,
      formula := .atom .printedWorkCoefficientComparison,
      role := .intermediate,
      sources :=
        [source "445-465"
          "compare the literal equation (9) factor with the exponent derived from equation (8)"
          .reconstructedStep] },
    { id := .workAverage, formula := .atom .workAverageDefinition,
      role := .setupPremise,
      sources :=
        [source "110-129" "exponential average over work measurements"
          .directStatement] },
    { id := .workIdentityTransfer,
      formula := .atom .workIdentityCalculation,
      role := .intermediate,
      sources :=
        [source "148-156, 469-473"
          "substitute equation (8) into equation (1) and factor out Delta F"
          .reconstructedStep] },
    { id := .jarzynskiRelation, formula := .atom .nonequilibriumWorkRelation,
      role := .mainConclusion,
      sources :=
        [source "110-133, 469-473"
          "nonequilibrium work relation for free-energy differences"
          .directStatement] },
    { id := .positiveBeta, formula := .atom .betaPositive,
      role := .setupPremise,
      sources :=
        [source "120-123" "beta is inverse positive bath temperature"
          .directStatement] },
    { id := .workMean, formula := .atom .meanWorkDefinition,
      role := .setupPremise,
      sources :=
        [source "110-129" "ensemble mean work"
          .reconstructedStep,
         source "645-649" "finite ordinary work moment for the real-valued Jensen consequence"
           .reconstructedStep] },
    { id := .workJensen, formula := .atom .workJensenCalculation,
      role := .intermediate,
      sources :=
        [source "645-649" "same exponential convexity argument applied to work"
          .reconstructedStep,
         source "110-129, 645-649" "normalized path measure and integrable work and exponential work"
           .reconstructedStep] },
    { id := .workBound, formula := .atom .meanWorkBound,
      role := .mainConclusion,
      sources :=
        [source "110-129, 645-649"
          "mean work is bounded below by the free-energy difference"
          .reconstructedStep] },

    { id := .steadySetup, formula := .atom .steadyStateSetup,
      role := .setupPremise,
      sources :=
        [source "530-572"
          "time-symmetric periodic driving, invariant steady state, integer cycles"
          .directStatement] },
    { id := .steadyReversal,
      formula := .atom .steadyStateReversalCalculation,
      role := .intermediate,
      sources :=
        [source "537-570" "identify forward and reverse steady-state processes"
          .reconstructedStep] },
    { id := .steadyOddness,
      formula := .atom .steadyStateEntropyOddness,
      role := .intermediate,
      sources :=
        [source "537-570"
          "entropy production is odd for the selected steady-state reversal"
          .reconstructedStep] },
    { id := .selfReverseDistributions,
      formula := .atom .forwardReverseDistributionsCoincide,
      role := .mainConclusion,
      sources :=
        [source "560-570" "PF equals PR for the selected steady state"
          .directStatement] },
    { id := .steadyFluctuation,
      formula := .atom .steadyStateFluctuationRelation,
      role := .mainConclusion,
      sources :=
        [source "570-581" "self-reverse steady-state fluctuation theorem, equation (10)"
          .directStatement] },

    { id := .longTimeRegime, formula := .atom .longTimeSetup,
      role := .setupPremise,
      sources :=
        [source "635-642, 674-680" "times much longer than relaxation"
          .directStatement] },
    { id := .heatDominates, formula := .atom .heatDominance,
      role := .setupPremise,
      sources :=
        [source "645-671" "omega is dominated by minus beta Q at long times"
          .directStatement] },
    { id := .heatTransfer, formula := .atom .heatApproximationCalculation,
      role := .intermediate,
      sources :=
        [source "657-672" "replace entropy production by the heat contribution"
          .reconstructedStep] },
    { id := .heatApproximation,
      formula := .atom .heatFluctuationApproximation,
      role := .mainConclusion,
      sources :=
        [source "657-680" "long-time heat fluctuation approximation, equation (11)"
          .directStatement] },
    { id := .weakCorrelation, formula := .atom .weaklyCorrelatedIncrements,
      role := .setupPremise,
      sources :=
        [source "682-687" "entropy production is a sum of weakly correlated increments"
          .directStatement] },
    { id := .gaussianDistribution,
      formula := .atom .gaussianEntropyProduction,
      role := .setupPremise,
      sources :=
        [source "682-687" "central-limit Gaussian approximation"
          .directStatement] },
    { id := .gaussianTransfer, formula := .atom .gaussianCalculation,
      role := .intermediate,
      sources :=
        [source "687-702" "impose the exact fluctuation symmetry on a Gaussian"
          .reconstructedStep] },
    { id := .fluctuationDissipation,
      formula := .atom .gaussianFluctuationDissipation,
      role := .mainConclusion,
      sources :=
        [source "687-702" "variance equals twice the mean"
          .directStatement] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateGeneralSetup, premises := [], conclusion := .setup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateMicroscopicReversibility, premises := [],
      conclusion := .microReversibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .distinguishPathReversibilityFromStateDetailedBalance,
      premises := [.microReversibility],
      conclusion := .pathStateBalanceDistinction,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .stateEntropyDefinition, premises := [],
      conclusion := .entropyEquation, inference := .introduce,
      justification := .definition },
    { id := .stateEntropyOddness, premises := [], conclusion := .oddness,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .statePathRatioCalculation, premises := [],
      conclusion := .pathCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateDistributionCalculation, premises := [],
      conclusion := .distributionPushforward, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePathRatio,
      premises :=
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation],
      conclusion := .pathRatio, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFluctuationRelation,
      premises := [.setup, .pathRatio, .oddness, .distributionPushforward],
      conclusion := .fluctuationTheorem, inference := .computation,
      justification := .paperDerivation },

    { id := .stateReverseNormalization, premises := [],
      conclusion := .reverseNormalization, inference := .introduce,
      justification := .importedResult },
    { id := .stateEntropyAverageDefinition, premises := [],
      conclusion := .entropyAverage, inference := .introduce,
      justification := .definition },
    { id := .stateEntropyIntegralCalculation, premises := [],
      conclusion := .entropyIntegration, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEntropyIdentity,
      premises :=
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration],
      conclusion := .exponentialEntropyIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEntropyJensenCalculation, premises := [],
      conclusion := .entropyJensen, inference := .computation,
      justification := .importedResult },
    { id := .stateMeanEntropyDefinition, premises := [],
      conclusion := .entropyMean, inference := .introduce,
      justification := .definition },
    { id := .deriveMeanSecondLaw,
      premises :=
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen],
      conclusion := .secondLawMean, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEquilibriumSetup, premises := [],
      conclusion := .equilibriumEndpoints, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCanonicalDensities, premises := [],
      conclusion := .canonicalDensities, inference := .introduce,
      justification := .importedResult },
    { id := .stateEndpointEnergyDifference, premises := [],
      conclusion := .endpointEnergyDifference, inference := .introduce,
      justification := .definition },
    { id := .stateFirstLaw, premises := [], conclusion := .firstLaw,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateBathEntropy, premises := [], conclusion := .bathEntropy,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateHeatOddness, premises := [], conclusion := .heatOdd,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateEquilibriumReduction, premises := [],
      conclusion := .equilibriumReduction, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEntropyWork,
      premises :=
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction],
      conclusion := .entropyWork, inference := .computation,
      justification := .paperDerivation },
    { id := .stateWorkDistributionCalculation, premises := [],
      conclusion := .workDistributionTransfer, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveWorkFluctuation,
      premises :=
        [.fluctuationTheorem, .entropyWork, .workDistributionTransfer],
      conclusion := .workFluctuation, inference := .computation,
      justification := .paperDerivation },
    { id := .comparePrintedWorkCoefficient, premises := [],
      conclusion := .workCoefficientComparison, inference := .computation,
      justification := .logicalRule },
    { id := .stateWorkAverageDefinition, premises := [],
      conclusion := .workAverage, inference := .introduce,
      justification := .definition },
    { id := .stateWorkIdentityCalculation, premises := [],
      conclusion := .workIdentityTransfer, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveWorkIdentity,
      premises :=
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer],
      conclusion := .jarzynskiRelation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePositiveBeta, premises := [], conclusion := .positiveBeta,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateMeanWorkDefinition, premises := [], conclusion := .workMean,
      inference := .introduce, justification := .definition },
    { id := .stateWorkJensenCalculation, premises := [],
      conclusion := .workJensen, inference := .computation,
      justification := .importedResult },
    { id := .deriveMeanWorkBound,
      premises :=
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen],
      conclusion := .workBound, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSteadySetup, premises := [], conclusion := .steadySetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateSteadyReversalCalculation, premises := [],
      conclusion := .steadyReversal, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSteadyOddness,
      premises := [.steadySetup, .steadyReversal],
      conclusion := .steadyOddness, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSelfReverseDistributions,
      premises := [.steadySetup, .steadyReversal],
      conclusion := .selfReverseDistributions, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSteadyFluctuation,
      premises :=
        [.fluctuationTheorem, .selfReverseDistributions],
      conclusion := .steadyFluctuation, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLongTimeRegime, premises := [],
      conclusion := .longTimeRegime, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateHeatDominance, premises := [],
      conclusion := .heatDominates, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateHeatApproximationCalculation, premises := [],
      conclusion := .heatTransfer, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveHeatApproximation,
      premises :=
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer],
      conclusion := .heatApproximation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateWeakCorrelation, premises := [],
      conclusion := .weakCorrelation, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateGaussianDistribution, premises := [],
      conclusion := .gaussianDistribution, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateGaussianCalculation, premises := [],
      conclusion := .gaussianTransfer, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFluctuationDissipation,
      premises :=
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer],
      conclusion := .fluctuationDissipation, inference := .computation,
      justification := .controlledApproximation }
  ]

def stepSources : StepId → List SourceRef
  | .stateGeneralSetup =>
      [source "172-209, 720-731" "state the finite stochastic setup"
        .reconstructedStep]
  | .stateMicroscopicReversibility =>
      [source "201-231" "state equation (2)" .reconstructedStep]
  | .distinguishPathReversibilityFromStateDetailedBalance =>
      [source "233-248"
        "distinguish reversed-protocol trajectory probabilities from same-protocol detailed balance"
        .reconstructedStep]
  | .stateEntropyDefinition =>
      [source "250-281" "state equation (3)" .reconstructedStep]
  | .stateEntropyOddness =>
      [source "290-305" "impose reversal oddness" .reconstructedStep]
  | .statePathRatioCalculation =>
      [source "307-319" "supply the path-ratio algebra" .reconstructedStep]
  | .stateDistributionCalculation =>
      [source "322-345" "supply the path integration" .reconstructedStep]
  | .derivePathRatio =>
      [source "307-319" "combine equations (2)-(3)" .reconstructedStep]
  | .deriveFluctuationRelation =>
      [source "322-345" "push forward to entropy distributions"
        .reconstructedStep]
  | .stateReverseNormalization =>
      [source "139-146" "normalize PR" .reconstructedStep]
  | .stateEntropyAverageDefinition =>
      [source "139-146" "define the exponential average" .reconstructedStep]
  | .stateEntropyIntegralCalculation =>
      [source "139-146" "supply the omega integration" .reconstructedStep]
  | .deriveEntropyIdentity =>
      [source "139-146" "derive equation (1)" .reconstructedStep]
  | .stateEntropyJensenCalculation =>
      [source "645-649" "supply exponential convexity" .reconstructedStep]
  | .stateMeanEntropyDefinition =>
      [source "645-649" "define the ensemble mean" .reconstructedStep]
  | .deriveMeanSecondLaw =>
      [source "645-655" "apply Jensen" .reconstructedStep]
  | .stateEquilibriumSetup =>
      [source "414-425" "select exchanged equilibrium endpoints"
        .reconstructedStep]
  | .stateCanonicalDensities =>
      [source "431-445" "supply equation (7)" .reconstructedStep]
  | .stateEndpointEnergyDifference =>
      [source "434-455" "identify endpoint energy change" .reconstructedStep]
  | .stateFirstLaw =>
      [source "449-455" "supply the first law" .reconstructedStep]
  | .stateBathEntropy =>
      [source "258-280" "identify bath entropy with minus beta Q"
        .reconstructedStep]
  | .stateHeatOddness =>
      [source "223-227" "reverse the heat functional" .reconstructedStep]
  | .stateEquilibriumReduction =>
      [source "445-455" "supply the canonical substitution"
        .reconstructedStep]
  | .deriveEntropyWork =>
      [source "445-455" "derive equation (8)" .reconstructedStep]
  | .stateWorkDistributionCalculation =>
      [source "457-465" "supply distribution-variable transfer"
        .reconstructedStep]
  | .deriveWorkFluctuation =>
      [source "445-465" "derive the work exponent from equation (8)" .reconstructedStep]
  | .comparePrintedWorkCoefficient =>
      [source "445-465" "retain and compare the two free-energy coefficients"
        .reconstructedStep]
  | .stateWorkAverageDefinition =>
      [source "110-129" "define the exponential work average"
        .reconstructedStep]
  | .stateWorkIdentityCalculation =>
      [source "148-156" "supply exponential factorization"
        .reconstructedStep]
  | .deriveWorkIdentity =>
      [source "148-156, 469-473" "derive the work identity"
        .reconstructedStep]
  | .statePositiveBeta =>
      [source "120-123" "use positive bath temperature" .reconstructedStep]
  | .stateMeanWorkDefinition =>
      [source "110-129" "define mean work" .reconstructedStep]
  | .stateWorkJensenCalculation =>
      [source "645-649" "apply exponential convexity to work"
        .reconstructedStep]
  | .deriveMeanWorkBound =>
      [source "110-129, 645-649" "derive the average work bound"
        .reconstructedStep]
  | .stateSteadySetup =>
      [source "530-572" "select the time-symmetric periodic steady state"
        .reconstructedStep]
  | .stateSteadyReversalCalculation =>
      [source "537-570" "supply the self-reversal argument"
        .reconstructedStep]
  | .deriveSteadyOddness =>
      [source "537-570" "derive odd entropy production"
        .reconstructedStep]
  | .deriveSelfReverseDistributions =>
      [source "560-570" "identify PF and PR" .reconstructedStep]
  | .deriveSteadyFluctuation =>
      [source "570-581" "derive equation (10)" .reconstructedStep]
  | .stateLongTimeRegime =>
      [source "635-642" "select times beyond relaxation"
        .reconstructedStep]
  | .stateHeatDominance =>
      [source "645-671" "bound the neglected system-entropy term"
        .reconstructedStep]
  | .stateHeatApproximationCalculation =>
      [source "657-672" "supply the heat-distribution transfer"
        .reconstructedStep]
  | .deriveHeatApproximation =>
      [source "657-680" "derive equation (11) approximately"
        .reconstructedStep]
  | .stateWeakCorrelation =>
      [source "682-687" "assume weakly correlated increments"
        .reconstructedStep]
  | .stateGaussianDistribution =>
      [source "682-687" "invoke the Gaussian approximation"
        .reconstructedStep]
  | .stateGaussianCalculation =>
      [source "687-702" "supply the Gaussian symmetry calculation"
        .reconstructedStep]
  | .deriveFluctuationDissipation =>
      [source "687-702" "derive variance equals twice the mean"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | generalFluctuation
  | entropyIdentity
  | meanEntropySecondLaw
  | equilibriumWork
  | steadyState
  | longTimeApproximations
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteTimePathToDistribution
  | integratedEntropyIdentity
  | convexMeanSecondLaw
  | equilibriumWorkIdentity
  | selfReverseSteadyState
  | controlledLongTimeApproximation
deriving DecidableEq, Repr

def generalFluctuationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalFluctuation
    kind := .finiteTimePathToDistribution
    dependsOn := []
    steps :=
      [.stateGeneralSetup, .stateMicroscopicReversibility,
        .distinguishPathReversibilityFromStateDetailedBalance,
        .stateEntropyDefinition, .stateEntropyOddness,
        .statePathRatioCalculation, .stateDistributionCalculation,
        .derivePathRatio, .deriveFluctuationRelation]
    outputs :=
      [.pathStateBalanceDistinction, .entropyEquation,
        .pathRatio, .fluctuationTheorem] }

def entropyIdentityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entropyIdentity
    kind := .integratedEntropyIdentity
    dependsOn := [.generalFluctuation]
    steps :=
      [.stateReverseNormalization, .stateEntropyAverageDefinition,
        .stateEntropyIntegralCalculation, .deriveEntropyIdentity]
    outputs :=
      [.entropyAverage, .exponentialEntropyIdentity] }

def meanEntropySecondLawRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .meanEntropySecondLaw
    kind := .convexMeanSecondLaw
    dependsOn := [.entropyIdentity]
    steps :=
      [.stateEntropyJensenCalculation, .stateMeanEntropyDefinition,
        .deriveMeanSecondLaw]
    outputs := [.secondLawMean] }

def equilibriumWorkRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumWork
    kind := .equilibriumWorkIdentity
    dependsOn := [.generalFluctuation, .entropyIdentity]
    steps :=
      [.stateEquilibriumSetup, .stateCanonicalDensities,
        .stateEndpointEnergyDifference, .stateFirstLaw, .stateBathEntropy,
        .stateHeatOddness, .stateEquilibriumReduction, .deriveEntropyWork,
        .stateWorkDistributionCalculation, .deriveWorkFluctuation,
        .comparePrintedWorkCoefficient,
        .stateWorkAverageDefinition, .stateWorkIdentityCalculation,
        .deriveWorkIdentity, .statePositiveBeta, .stateMeanWorkDefinition,
        .stateWorkJensenCalculation, .deriveMeanWorkBound]
    outputs :=
      [.entropyWork, .workFluctuation, .workCoefficientComparison,
        .jarzynskiRelation, .workBound] }

def steadyStateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .steadyState
    kind := .selfReverseSteadyState
    dependsOn := [.generalFluctuation]
    steps :=
      [.stateSteadySetup, .stateSteadyReversalCalculation,
        .deriveSteadyOddness, .deriveSelfReverseDistributions,
        .deriveSteadyFluctuation]
    outputs :=
      [.steadySetup, .steadyOddness, .selfReverseDistributions,
        .steadyFluctuation] }

def longTimeApproximationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .longTimeApproximations
    kind := .controlledLongTimeApproximation
    dependsOn := [.steadyState]
    steps :=
      [.stateLongTimeRegime, .stateHeatDominance,
        .stateHeatApproximationCalculation, .deriveHeatApproximation,
        .stateWeakCorrelation, .stateGaussianDistribution,
        .stateGaussianCalculation, .deriveFluctuationDissipation]
    outputs := [.heatApproximation, .fluctuationDissipation] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [generalFluctuationRoute, entropyIdentityRoute,
    meanEntropySecondLawRoute, equilibriumWorkRoute, steadyStateRoute,
    longTimeApproximationsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Crooks's 1999 finite-time fluctuation theorem"
    sources :=
      [originalPaper "complete original arXiv v1 submission, pp. 1-13"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .fluctuationTheorem }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    generalFluctuationRoute.dependsOn = [] ∧
      entropyIdentityRoute.dependsOn = [.generalFluctuation] ∧
      meanEntropySecondLawRoute.dependsOn = [.entropyIdentity] ∧
      equilibriumWorkRoute.dependsOn =
        [.generalFluctuation, .entropyIdentity] ∧
      steadyStateRoute.dependsOn = [.generalFluctuation] ∧
      longTimeApproximationsRoute.dependsOn = [.steadyState] := by
  native_decide

theorem general_and_entropy_source_contracts_are_premise_free :
    argument.stepRule? .stateGeneralSetup =
        some ([], .setup) ∧
      argument.stepRule? .stateMicroscopicReversibility =
        some ([], .microReversibility) ∧
      argument.stepRule? .stateEntropyDefinition =
        some ([], .entropyEquation) ∧
      argument.stepRule? .stateEntropyOddness =
        some ([], .oddness) ∧
      argument.stepRule? .statePathRatioCalculation =
        some ([], .pathCalculation) ∧
      argument.stepRule? .stateDistributionCalculation =
        some ([], .distributionPushforward) ∧
      argument.stepRule? .stateReverseNormalization =
        some ([], .reverseNormalization) ∧
      argument.stepRule? .stateEntropyAverageDefinition =
        some ([], .entropyAverage) ∧
      argument.stepRule? .stateEntropyIntegralCalculation =
        some ([], .entropyIntegration) ∧
      argument.stepRule? .stateEntropyJensenCalculation =
        some ([], .entropyJensen) ∧
      argument.stepRule? .stateMeanEntropyDefinition =
        some ([], .entropyMean) := by
  native_decide

theorem equilibrium_reduction_source_contracts_are_premise_free :
    argument.stepRule? .stateEquilibriumSetup =
        some ([], .equilibriumEndpoints) ∧
      argument.stepRule? .stateCanonicalDensities =
        some ([], .canonicalDensities) ∧
      argument.stepRule? .stateEndpointEnergyDifference =
        some ([], .endpointEnergyDifference) ∧
      argument.stepRule? .stateFirstLaw =
        some ([], .firstLaw) ∧
      argument.stepRule? .stateBathEntropy =
        some ([], .bathEntropy) ∧
      argument.stepRule? .stateHeatOddness =
        some ([], .heatOdd) ∧
      argument.stepRule? .stateEquilibriumReduction =
        some ([], .equilibriumReduction) := by
  native_decide

theorem work_identity_source_contracts_are_premise_free :
    argument.stepRule? .stateWorkDistributionCalculation =
        some ([], .workDistributionTransfer) ∧
      argument.stepRule? .stateWorkAverageDefinition =
        some ([], .workAverage) ∧
      argument.stepRule? .stateWorkIdentityCalculation =
        some ([], .workIdentityTransfer) ∧
      argument.stepRule? .statePositiveBeta =
        some ([], .positiveBeta) ∧
      argument.stepRule? .stateMeanWorkDefinition =
        some ([], .workMean) ∧
      argument.stepRule? .stateWorkJensenCalculation =
        some ([], .workJensen) := by
  native_decide

theorem steady_and_long_time_source_contracts_are_premise_free :
    argument.stepRule? .stateSteadySetup =
        some ([], .steadySetup) ∧
      argument.stepRule? .stateSteadyReversalCalculation =
        some ([], .steadyReversal) ∧
      argument.stepRule? .stateLongTimeRegime =
        some ([], .longTimeRegime) ∧
      argument.stepRule? .stateHeatDominance =
        some ([], .heatDominates) ∧
      argument.stepRule? .stateHeatApproximationCalculation =
        some ([], .heatTransfer) ∧
      argument.stepRule? .stateWeakCorrelation =
        some ([], .weakCorrelation) ∧
      argument.stepRule? .stateGaussianDistribution =
        some ([], .gaussianDistribution) ∧
      argument.stepRule? .stateGaussianCalculation =
        some ([], .gaussianTransfer) := by
  native_decide

theorem general_entropy_and_equilibrium_result_steps_apply_exact_inputs :
    argument.stepRule? .distinguishPathReversibilityFromStateDetailedBalance =
        some ([.microReversibility], .pathStateBalanceDistinction) ∧
      argument.stepRule? .derivePathRatio =
        some ([.microReversibility, .entropyEquation, .oddness,
          .pathCalculation], .pathRatio) ∧
      argument.stepRule? .deriveFluctuationRelation =
        some ([.setup, .pathRatio, .oddness, .distributionPushforward],
          .fluctuationTheorem) ∧
      argument.stepRule? .deriveEntropyIdentity =
        some ([.fluctuationTheorem, .reverseNormalization,
          .entropyAverage, .entropyIntegration],
          .exponentialEntropyIdentity) ∧
      argument.stepRule? .deriveMeanSecondLaw =
        some ([.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen], .secondLawMean) ∧
      argument.stepRule? .deriveEntropyWork =
        some ([.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction], .entropyWork) ∧
      argument.stepRule? .deriveWorkFluctuation =
        some ([.fluctuationTheorem, .entropyWork, .workDistributionTransfer],
          .workFluctuation) ∧
      argument.stepRule? .deriveWorkIdentity =
        some ([.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer], .jarzynskiRelation) ∧
      argument.stepRule? .deriveMeanWorkBound =
        some ([.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen], .workBound) := by
  native_decide

theorem steady_and_long_time_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveSteadyOddness =
        some ([.steadySetup, .steadyReversal], .steadyOddness) ∧
      argument.stepRule? .deriveSelfReverseDistributions =
        some ([.steadySetup, .steadyReversal],
          .selfReverseDistributions) ∧
      argument.stepRule? .deriveSteadyFluctuation =
        some ([.fluctuationTheorem, .selfReverseDistributions],
          .steadyFluctuation) ∧
      argument.stepRule? .deriveHeatApproximation =
        some ([.steadyFluctuation, .longTimeRegime, .heatDominates,
          .heatTransfer], .heatApproximation) ∧
      argument.stepRule? .deriveFluctuationDissipation =
        some ([.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer],
          .fluctuationDissipation) := by
  native_decide

theorem path_state_balance_distinction_uses_only_microscopic_reversibility :
    argument.ClaimReliesOnStep
        .pathStateBalanceDistinction .stateMicroscopicReversibility ∧
      argument.ClaimReliesOnStep
        .pathStateBalanceDistinction
          .distinguishPathReversibilityFromStateDetailedBalance ∧
        argument.ClaimIndependentOfStep
          .pathStateBalanceDistinction .deriveFluctuationRelation := by
  decide

theorem work_identity_depends_on_entropy_work_reduction_and_integration :
    argument.ClaimReliesOnStep
        .jarzynskiRelation .deriveEntropyWork ∧
      argument.ClaimReliesOnStep
        .jarzynskiRelation .deriveEntropyIdentity ∧
      argument.ClaimReliesOnStep
        .jarzynskiRelation .deriveWorkIdentity := by
  decide

theorem equilibrium_work_is_independent_of_mean_second_law :
    equilibriumWorkRoute.dependsOn =
        [.generalFluctuation, .entropyIdentity] ∧
      argument.ClaimIndependentOfStep
        .workFluctuation .deriveMeanSecondLaw ∧
      argument.ClaimIndependentOfStep
        .jarzynskiRelation .deriveMeanSecondLaw := by
  decide

theorem mean_second_law_depends_on_integrated_entropy_identity :
    meanEntropySecondLawRoute.dependsOn = [.entropyIdentity] ∧
      argument.ClaimReliesOnStep
        .secondLawMean .deriveEntropyIdentity ∧
      argument.ClaimReliesOnStep
        .secondLawMean .stateEntropyJensenCalculation := by
  decide

theorem steady_state_relation_depends_on_self_reverse_preparation :
    argument.ClaimReliesOnStep
        .steadyFluctuation .deriveSelfReverseDistributions ∧
      argument.ClaimReliesOnStep
        .steadyFluctuation .deriveFluctuationRelation := by
  decide

theorem long_time_outputs_retain_approximation_status :
    argument.ClaimReliesOnJustification
        .heatApproximation .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .fluctuationDissipation .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .fluctuationDissipation .authorExpectation := by
  decide

end PhysicsLogic.Papers.Crooks1999
