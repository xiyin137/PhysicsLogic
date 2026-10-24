import PhysicsLogic.Logic.Route

/-!
# Jarzynski 1997 Source Map

This auxiliary module records provenance and paper order for the original
nonequilibrium work identity. It does not replace the proposition-valued
formalization in `PhysicsLogic.Papers.Jarzynski1997`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997

open PhysicsLogic.Logic

inductive Atom where
  | finiteClassicalSwitchingSetup
  | positiveInverseTemperature
  | workIsGeneralizedForceIntegralEq3
  | isolatedCanonicalPreparation
  | isolatedCanonicalDensityEquation
  | isolatedHamiltonianDynamics
  | isolatedWorkEnergyEquation
  | isolatedLiouvilleTransportEquation
  | isolatedExponentialAveragePhaseIntegralEq6
  | isolatedPointwiseBoltzmannCancellation
  | phaseSpaceIntegralCongruence
  | phaseSpaceIntegralScaling
  | finalBoltzmannIntegralEqualsPartitionFunction
  | systemPartitionRatioDefinition
  | isolatedExponentialAverageEqualsPartitionRatioEq8
  | systemPartitionRatioEncodesFreeEnergy
  | isolatedJarzynskiEquality
  | isolatedJarzynskiLogEqualityEq2b

  | fullCanonicalDensityEquation
  | fullWorkEnergyEquation
  | fullLiouvilleTransportEquation
  | fullExponentialAveragePhaseIntegral
  | fullPointwiseBoltzmannCancellation
  | fullPhaseSpaceIntegralCongruence
  | fullPhaseSpaceIntegralScaling
  | fullInitialBoltzmannIntegralEqualsPartitionFunction
  | fullFinalBoltzmannIntegralEqualsPartitionFunction
  | fullEndpointBoltzmannIntegralCongruence
  | fullPartitionRatioDefinition
  | fullExponentialAverageEqualsPartitionRatioEq9
  | fullPartitionRatioEndpointInvariant
  | quasistaticReferenceForEveryProtocol
  | allProtocolAverageCongruence
  | allProtocolAverageConstant
  | weakCouplingPartitionReductionRule
  | endpointPartitionRelationRule
  | weakReservoirJarzynskiLaw
  | directWeakCouplingJarzynskiLaw
  | selectedWeakReservoirConditions
  | selectedReservoirJarzynskiEquality
  | quasistaticComparisonEquality
  | selectedProtocolsHaveSameFullEndpointSetup
  | exponentialWorkAverageIndependentOfPathAndRate

  | quasistaticWeakReservoirConditions
  | quasistaticJarzynskiEquality
  | quasistaticSwitching
  | quasistaticWorkFormula
  | averageRespectsPointwiseEquality
  | averageOfConstant
  | thermodynamicIntegrationIdentityEq4

  | suddenWeakReservoirConditions
  | suddenJarzynskiEquality
  | instantaneousSwitching
  | hardWallExceptionExcluded
  | suddenWorkFormula
  | suddenAverageRespectsPointwiseEquality
  | freeEnergyPerturbationIdentityEq5

  | consequenceWeakReservoirConditions
  | consequenceJarzynskiEquality
  | meanWorkIsEnsembleAverage
  | workVarianceIsEnsembleVariance
  | exponentialJensenBound
  | meanWorkBoundEq1
  | dissipatedWorkNonnegative
  | gaussianWorkDistribution
  | cumulantExpansionValid
  | gaussianCumulantCalculation
  | gaussianFluctuationDissipationRelationEq12

  | noseHooverDynamics
  | noseHooverCanonicalInitialDensityEq15
  | noseHooverDensityEvolutionEq16
  | noseHooverAccumulatedWorkEq17
  | noseHooverPhaseSpaceCalculation
  | noseHooverJarzynskiEqualityWithoutWeakCoupling
  | metropolisDynamics
  | metropolisCanonicalPreparation
  | metropolisDiscreteWorkSum
  | metropolisCalculation
  | metropolisJarzynskiEquality

  | practicalWeakReservoirConditions
  | practicalJarzynskiEquality
  | practicalSamplingDomain
  | largeFluctuationsComparedWithThermalScale
  | largeFluctuationsProduceRareEventDominance
  | rareEventDominance
  | rareEventBudgetRiskAssessment
  | budgetLimitedSampling
  | computationalSamplingDomain
  | exponentialSamplingConsistencyCalculation
  | exponentialSampleMeanConsistent
  | freeEnergyEstimatorConsistent
deriving DecidableEq, Repr

inductive ClaimId where
  | switchingSetup
  | inverseTemperature
  | workDefinition
  | isolatedPreparation
  | isolatedCanonicalDensity
  | isolatedDynamics
  | isolatedWorkEnergy
  | isolatedLiouville
  | isolatedAverageIntegral
  | isolatedPointwiseCancellation
  | integralCongruence
  | integralScaling
  | finalBoltzmannIntegral
  | partitionRatioDefinition
  | isolatedPartitionRatio
  | isolatedFreeEnergyRelation
  | isolatedEquality
  | isolatedLogEquality

  | reservoirCanonicalDensity
  | reservoirWorkEnergy
  | reservoirLiouville
  | reservoirAverageIntegral
  | reservoirPointwiseCancellation
  | reservoirIntegralCongruence
  | reservoirIntegralScaling
  | reservoirInitialIntegral
  | reservoirFinalIntegral
  | reservoirEndpointIntegralCongruence
  | reservoirRatioDefinition
  | reservoirPartitionRatio
  | reservoirEndpointInvariant
  | quasistaticReferences
  | referenceAverageCongruence
  | referenceAverageConstant
  | weakCouplingReduction
  | endpointPartitionRelation
  | centralWeakReservoirLaw
  | directReductionLaw
  | selectedReservoirConditions
  | selectedReservoirEquality
  | quasistaticComparisonEquality
  | sameFullEndpointSetup
  | pathRateIndependence

  | slowConditions
  | slowEquality
  | slowRegime
  | slowWorkFormula
  | slowAverageCongruence
  | slowAverageConstant
  | thermodynamicIntegrationIdentity

  | suddenConditions
  | suddenEquality
  | suddenRegime
  | hardWallScope
  | suddenWorkFormula
  | suddenAverageCongruence
  | freeEnergyPerturbationIdentity

  | consequenceConditions
  | consequenceEquality
  | meanWorkDefinition
  | workVarianceDefinition
  | jensenBound
  | meanWorkBound
  | nonnegativeDissipation
  | gaussianDistribution
  | cumulantExpansion
  | gaussianCalculation
  | fluctuationDissipationRelation

  | noseHooverEquations
  | noseHooverPreparation
  | noseHooverDensityEquation
  | noseHooverWorkEquation
  | noseHooverCalculation
  | noseHooverEquality
  | metropolisEquations
  | metropolisPreparation
  | metropolisWorkDefinition
  | metropolisCalculationOutput
  | metropolisEquality

  | practicalConditions
  | practicalEquality
  | practicalSamplingDomain
  | largeFluctuationCondition
  | largeFluctuationBridge
  | rareEventDominance
  | samplingRiskAssessment
  | budgetLimitedSampling
  | computationalSamplingDomain
  | samplingConsistencyCalculation
  | exponentialSampleMeanConsistency
  | freeEnergySamplingConsistency
deriving DecidableEq, Repr

inductive StepId where
  | specifySwitchingSetup
  | statePositiveInverseTemperature
  | defineTrajectoryWork
  | prepareIsolatedCanonicalEnsemble
  | stateIsolatedCanonicalDensityEquation
  | imposeIsolatedHamiltonianDynamics
  | identifyIsolatedWorkWithEnergyChange
  | invokeLiouvilleConservation
  | stateExponentialAveragePhaseIntegral
  | derivePointwiseBoltzmannCancellation
  | statePhaseSpaceIntegralCongruence
  | statePhaseSpaceIntegralScaling
  | identifyFinalBoltzmannIntegral
  | defineSystemPartitionRatio
  | deriveIsolatedPartitionRatio
  | stateIsolatedFreeEnergyRelation
  | concludeIsolatedEquality
  | deriveIsolatedLogEquality

  | stateReservoirCanonicalDensityEquation
  | stateReservoirWorkEnergyEquation
  | stateReservoirLiouvilleTransportEquation
  | stateReservoirExponentialAveragePhaseIntegral
  | deriveReservoirPointwiseBoltzmannCancellation
  | stateReservoirIntegralCongruence
  | stateReservoirIntegralScaling
  | identifyReservoirInitialBoltzmannIntegral
  | identifyReservoirFinalBoltzmannIntegral
  | stateFullEndpointBoltzmannIntegralCongruence
  | defineFullPartitionRatio
  | deriveFullPartitionRatio
  | deriveFullPartitionRatioEndpointInvariant
  | stateQuasistaticReferences
  | stateReferenceAverageCongruence
  | stateReferenceAverageConstant
  | stateWeakCouplingReduction
  | stateEndpointPartitionRelation
  | deriveCentralWeakReservoirLaw
  | deriveDirectReductionLaw
  | instantiateSelectedReservoirConditions
  | deriveSelectedReservoirEquality
  | deriveQuasistaticComparisonEquality
  | identifySameFullEndpointSetup
  | derivePathRateIndependence

  | instantiateSlowConditions
  | deriveSlowEquality
  | takeQuasistaticLimit
  | stateQuasistaticWorkFormula
  | stateSlowAverageCongruence
  | stateSlowAverageConstant
  | deriveThermodynamicIntegrationIdentity

  | instantiateSuddenConditions
  | deriveSuddenEquality
  | takeInstantaneousLimit
  | excludeHardWallException
  | stateSuddenWorkFormula
  | stateSuddenAverageCongruence
  | deriveFreeEnergyPerturbationIdentity

  | instantiateConsequenceConditions
  | deriveConsequenceEquality
  | defineMeanWork
  | defineWorkVariance
  | invokeExponentialJensenBound
  | deriveMeanWorkBound
  | deriveNonnegativeDissipation
  | assumeGaussianDistribution
  | invokeCumulantExpansion
  | stateGaussianCalculation
  | deriveFluctuationDissipationRelation

  | stateNoseHooverDynamics
  | prepareNoseHooverEnsemble
  | deriveNoseHooverDensityEvolution
  | deriveNoseHooverWorkEquation
  | stateNoseHooverCalculation
  | concludeNoseHooverEquality
  | stateMetropolisDynamics
  | prepareMetropolisEnsemble
  | defineMetropolisWorkSum
  | stateMetropolisCalculation
  | concludeMetropolisEquality

  | instantiatePracticalConditions
  | derivePracticalEquality
  | specifyPracticalSamplingDomain
  | stateLargeFluctuationCondition
  | stateLargeFluctuationBridge
  | inferRareEventDominance
  | stateSamplingRiskAssessment
  | concludeBudgetLimitedSampling
  | specifyComputationalSamplingDomain
  | stateSamplingConsistencyCalculation
  | deriveExponentialSampleMeanConsistency
  | deriveFreeEnergySamplingConsistency
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. Jarzynski, A nonequilibrium equality for free energy differences (1997)"
    locator := locator
    relation := relation }

def manuscriptPage
    (page : Nat) (locator : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("original arXiv v1 manuscript p. " ++ toString page ++ ", " ++ locator)
    relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .switchingSetup
      formula := .atom .finiteClassicalSwitchingSetup
      role := .setupPremise
      sources :=
        [manuscriptPage 2 "finite classical system and fixed switching process"
          .directStatement,
         manuscriptPage 3 "Hamiltonian H_lambda and trajectory z(t)"
          .directStatement] },
    { id := .inverseTemperature
      formula := .atom .positiveInverseTemperature
      role := .setupPremise
      sources :=
        [manuscriptPage 2
          "beta = 1/(k_B T) for the positive-temperature canonical ensemble"
          .normalizedStatement] },
    { id := .workDefinition
      formula := .atom .workIsGeneralizedForceIntegralEq3
      role := .termDefinition
      sources := [manuscriptPage 3 "work integral, eq. (3)" .directStatement] },
    { id := .isolatedPreparation
      formula := .atom .isolatedCanonicalPreparation
      role := .setupPremise
      sources :=
        [manuscriptPage 4 "canonical distribution of isolated initial conditions"
          .directStatement] },
    { id := .isolatedCanonicalDensity
      formula := .atom .isolatedCanonicalDensityEquation
      role := .setupPremise
      sources :=
        [manuscriptPage 4
          "f(z,0) = Z0^-1 exp(-beta H0(z))"
          .directStatement,
         manuscriptPage 4
          "reconstruct the strictly positive canonical partition Z0, its initial Boltzmann phase integral, and normalization of the initial probability density"
          .reconstructedStep] },
    { id := .isolatedDynamics
      formula := .atom .isolatedHamiltonianDynamics
      role := .setupPremise
      sources :=
        [manuscriptPage 4
          "deterministic evolution under H_lambda gives one initial point z0 for the trajectory through each final point z; equality of endpoint density values alone does not identify this inverse flow or selected initial point"
          .directStatement] },
    { id := .isolatedWorkEnergy
      formula := .atom .isolatedWorkEnergyEquation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "for the selected z0(z,t) on the trajectory through z, w(z,t) = H_lambda(z) - H0(z0)"
          .directStatement] },
    { id := .isolatedLiouville
      formula := .atom .isolatedLiouvilleTransportEquation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "along that same selected trajectory, f(z,t) = f(z0,0), by Liouville's theorem"
          .directStatement] },
    { id := .isolatedAverageIntegral
      formula := .atom .isolatedExponentialAveragePhaseIntegralEq6
      role := .intermediate
      sources :=
        [manuscriptPage 4 "ensemble phase-space integral, eq. (6)"
          .directStatement] },
    { id := .isolatedPointwiseCancellation
      formula := .atom .isolatedPointwiseBoltzmannCancellation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "combine canonical density, Liouville transport, and work-energy balance"
          .reconstructedStep] },
    { id := .integralCongruence
      formula := .atom .phaseSpaceIntegralCongruence
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "replace the eq. (6) integrand by its pointwise-equal Boltzmann form"
          .normalizedStatement] },
    { id := .integralScaling
      formula := .atom .phaseSpaceIntegralScaling
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "extract Z0^-1 from the phase-space integral"
          .normalizedStatement] },
    { id := .finalBoltzmannIntegral
      formula := .atom .finalBoltzmannIntegralEqualsPartitionFunction
      role := .termDefinition
      sources :=
        [manuscriptPage 5
          "integral of exp(-beta H1) is Z1"
          .directStatement,
         manuscriptPage 5
          "retain Z1 as a strictly positive physical canonical partition function"
          .reconstructedStep] },
    { id := .partitionRatioDefinition
      formula := .atom .systemPartitionRatioDefinition
      role := .termDefinition
      sources :=
        [manuscriptPage 5 "endpoint partition ratio Z1/Z0"
          .directStatement,
         manuscriptPage 5
          "both canonical endpoint partition functions are strictly positive, so Z1/Z0 is positive rather than a totalized zero-denominator quotient"
          .reconstructedStep] },
    { id := .isolatedPartitionRatio
      formula := .atom .isolatedExponentialAverageEqualsPartitionRatioEq8
      role := .intermediate
      sources :=
        [manuscriptPage 5 "exponential work average equals Z1/Z0, eq. (8)"
          .directStatement] },
    { id := .isolatedFreeEnergyRelation
      formula := .atom .systemPartitionRatioEncodesFreeEnergy
      role := .setupPremise
      sources :=
        [manuscriptPage 3 "F_lambda = -beta^-1 log Z_lambda"
          .directStatement] },
    { id := .isolatedEquality
      formula := .atom .isolatedJarzynskiEquality
      role := .mainConclusion
      sources :=
        [manuscriptPage 5 "validity of eq. (2) for isolated switching"
          .directStatement] },
    { id := .isolatedLogEquality
      formula := .atom .isolatedJarzynskiLogEqualityEq2b
      role := .mainConclusion
      sources :=
        [manuscriptPage 2
          "equivalent logarithmic free-energy form, eq. (2b)"
          .directStatement] },

    { id := .reservoirCanonicalDensity
      formula := .atom .fullCanonicalDensityEquation
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "populate full phase space canonically with exp(-beta G0)"
          .directStatement,
         manuscriptPage 5
          "retain the strictly positive full initial partition Y0 and normalized canonical system-reservoir probability density"
          .reconstructedStep] },
    { id := .reservoirWorkEnergy
      formula := .atom .fullWorkEnergyEquation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "for the selected full-space initial point y(0) on the trajectory through y(ts), W = G1(y(ts)) - G0(y(0))"
          .directStatement] },
    { id := .reservoirLiouville
      formula := .atom .fullLiouvilleTransportEquation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "combined system and reservoir evolve as an isolated Hamiltonian system, carrying the full density from the selected initial point to the final point along its actual Hamiltonian trajectory"
          .directStatement] },
    { id := .reservoirAverageIntegral
      formula := .atom .fullExponentialAveragePhaseIntegral
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "apply the preceding phase-space analysis with y replacing z"
          .directStatement] },
    { id := .reservoirPointwiseCancellation
      formula := .atom .fullPointwiseBoltzmannCancellation
      role := .intermediate
      sources :=
        [manuscriptPage 5
          "apply the preceding density-work cancellation with G replacing H"
          .reconstructedStep] },
    { id := .reservoirIntegralCongruence
      formula := .atom .fullPhaseSpaceIntegralCongruence
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "integrate the full-space pointwise identity"
          .normalizedStatement] },
    { id := .reservoirIntegralScaling
      formula := .atom .fullPhaseSpaceIntegralScaling
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "extract Y0^-1 from the full phase-space integral"
          .normalizedStatement] },
    { id := .reservoirInitialIntegral
      formula := .atom .fullInitialBoltzmannIntegralEqualsPartitionFunction
      role := .termDefinition
      sources :=
        [manuscriptPage 5
          "Y0 is the partition function for the initial Hamiltonian G0"
          .normalizedStatement,
         manuscriptPage 5
          "the full initial Boltzmann integral defines a strictly positive Y0"
          .reconstructedStep] },
    { id := .reservoirFinalIntegral
      formula := .atom .fullFinalBoltzmannIntegralEqualsPartitionFunction
      role := .termDefinition
      sources :=
        [manuscriptPage 5
          "Y_lambda is the partition function for G_lambda"
          .directStatement,
         manuscriptPage 5
          "the full final Boltzmann integral defines a strictly positive Y1"
          .reconstructedStep] },
    { id := .reservoirEndpointIntegralCongruence
      formula := .atom .fullEndpointBoltzmannIntegralCongruence
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "fixed G0, G1, and T give the same endpoint Boltzmann integrals"
          .normalizedStatement] },
    { id := .reservoirRatioDefinition
      formula := .atom .fullPartitionRatioDefinition
      role := .termDefinition
      sources :=
        [manuscriptPage 6 "combined endpoint ratio Y1/Y0"
          .directStatement,
         manuscriptPage 6
          "strict positivity of both full endpoint partitions makes Y1/Y0 a positive physical canonical ratio"
          .reconstructedStep] },
    { id := .reservoirPartitionRatio
      formula := .atom .fullExponentialAverageEqualsPartitionRatioEq9
      role := .intermediate
      sources :=
        [manuscriptPage 6 "exponential work average equals Y1/Y0, eq. (9)"
          .directStatement] },
    { id := .reservoirEndpointInvariant
      formula := .atom .fullPartitionRatioEndpointInvariant
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "Y1/Y0 depends only on endpoint Hamiltonians and temperature"
          .directStatement] },
    { id := .quasistaticReferences
      formula := .atom .quasistaticReferenceForEveryProtocol
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "compare every finite-time path with the quasistatic limit at the same endpoints"
          .directStatement,
         manuscriptPage 5
          "retain the canonical full ensemble and large-reservoir sampling scope for the comparison protocol"
          .directStatement,
         manuscriptPage 6
          "all paths and switching times remain in the declared weak-coupling regime"
          .directStatement,
         manuscriptPage 3
          "quasistatic work equals the thermodynamic-integration value for every trajectory"
          .directStatement,
         manuscriptPage 4
          "thermodynamic integration gives the endpoint free-energy difference"
          .directStatement] },
    { id := .referenceAverageCongruence
      formula := .atom .allProtocolAverageCongruence
      role := .setupPremise
      sources :=
        [manuscriptPage 2
          "the overbar is the ensemble average over trajectory work values"
          .normalizedStatement] },
    { id := .referenceAverageConstant
      formula := .atom .allProtocolAverageConstant
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "W equals Delta F for every member in the quasistatic comparison"
          .normalizedStatement] },
    { id := .weakCouplingReduction
      formula := .atom .weakCouplingPartitionReductionRule
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "weak coupling permits Y1/Y0 to reduce to Z1/Z0"
          .directStatement] },
    { id := .endpointPartitionRelation
      formula := .atom .endpointPartitionRelationRule
      role := .setupPremise
      sources :=
        [manuscriptPage 6 "Z1/Z0 = exp(-beta Delta F)"
          .directStatement] },
    { id := .centralWeakReservoirLaw
      formula := .atom .weakReservoirJarzynskiLaw
      role := .mainConclusion
      sources :=
        [manuscriptPage 6
          "eq. (10) for all switching times and paths with a reservoir large enough for canonical system sampling and sufficiently weak coupling"
          .directStatement] },
    { id := .directReductionLaw
      formula := .atom .directWeakCouplingJarzynskiLaw
      role := .mainConclusion
      sources :=
        [manuscriptPage 6
          "directly reduce Y1/Y0 to Z1/Z0 when the interaction may be neglected"
          .directStatement] },
    { id := .selectedReservoirConditions
      formula := .atom .selectedWeakReservoirConditions
      role := .setupPremise
      sources :=
        [manuscriptPage 5
          "canonical full ensemble, total Hamiltonian evolution, reservoir degree count large enough for the physical regime, and a separately vanishing system canonical-marginal residual"
          .directStatement,
         manuscriptPage 6
          "interaction energy small compared with the thermal scale; neither weak interaction nor reservoir size alone supplies canonical system sampling"
          .directStatement] },
    { id := .selectedReservoirEquality
      formula := .atom .selectedReservoirJarzynskiEquality
      role := .intermediate
      sources :=
        [manuscriptPage 6 "specialization of eq. (10) to one protocol"
          .normalizedStatement] },
    { id := .quasistaticComparisonEquality
      formula := .atom .quasistaticComparisonEquality
      role := .intermediate
      sources :=
        [manuscriptPage 6
          "in the quasistatic limit W equals Delta F for every ensemble member, so the exponential average equals exp(-beta Delta F)"
          .directStatement] },
    { id := .sameFullEndpointSetup
      formula := .atom .selectedProtocolsHaveSameFullEndpointSetup
      role := .setupPremise
      sources :=
        [manuscriptPage 2 "fixed initial A and final B configurations"
          .directStatement,
         manuscriptPage 5
          "G_lambda uses the same reservoir Hamiltonian and interaction"
          .directStatement,
         manuscriptPage 6
          "Y1/Y0 comparison fixes the endpoint Hamiltonians G0 and G1"
          .directStatement] },
    { id := .pathRateIndependence
      formula := .atom .exponentialWorkAverageIndependentOfPathAndRate
      role := .intermediate
      sources :=
        [manuscriptPage 2 "independent of path and switching rate"
          .directStatement,
         manuscriptPage 6 "endpoint dependence of the partition ratio"
          .directStatement] },

    { id := .slowConditions
      formula := .atom .quasistaticWeakReservoirConditions
      role := .setupPremise
      sources :=
        [manuscriptPage 3 "slow switching within the same canonical setup"
          .directStatement] },
    { id := .slowEquality
      formula := .atom .quasistaticJarzynskiEquality
      role := .intermediate
      sources :=
        [manuscriptPage 3 "use eq. (2b) in the slow limit"
          .directStatement] },
    { id := .slowRegime
      formula := .atom .quasistaticSwitching
      role := .setupPremise
      sources :=
        [manuscriptPage 3 "t_s tends to infinity, quasistatic equilibrium"
          .directStatement] },
    { id := .slowWorkFormula
      formula := .atom .quasistaticWorkFormula
      role := .setupPremise
      sources :=
        [manuscriptPage 3 "trajectory-independent slow work integral"
          .directStatement] },
    { id := .slowAverageCongruence
      formula := .atom .averageRespectsPointwiseEquality
      role := .setupPremise
      sources :=
        [manuscriptPage 2 "overbar denotes the ensemble average"
          .normalizedStatement] },
    { id := .slowAverageConstant
      formula := .atom .averageOfConstant
      role := .setupPremise
      sources :=
        [manuscriptPage 3 "same work value for every trajectory"
          .normalizedStatement] },
    { id := .thermodynamicIntegrationIdentity
      formula := .atom .thermodynamicIntegrationIdentityEq4
      role := .mainConclusion
      sources :=
        [manuscriptPage 4 "thermodynamic integration identity, eq. (4)"
          .directStatement] },

    { id := .suddenConditions
      formula := .atom .suddenWeakReservoirConditions
      role := .setupPremise
      sources :=
        [manuscriptPage 4 "instantaneous-switching canonical setup"
          .directStatement] },
    { id := .suddenEquality
      formula := .atom .suddenJarzynskiEquality
      role := .intermediate
      sources :=
        [manuscriptPage 4 "use eq. (2b) in the sudden limit"
          .directStatement] },
    { id := .suddenRegime
      formula := .atom .instantaneousSwitching
      role := .setupPremise
      sources :=
        [manuscriptPage 4 "t_s tends to zero" .directStatement] },
    { id := .hardWallScope
      formula := .atom .hardWallExceptionExcluded
      role := .setupPremise
      sources :=
        [originalPaper
          "reference [2], moving perfectly hard walls are an exception to the sudden reduction"
          .directStatement] },
    { id := .suddenWorkFormula
      formula := .atom .suddenWorkFormula
      role := .setupPremise
      sources :=
        [manuscriptPage 4 "W = H1 - H0 = Delta H in the sudden limit"
          .directStatement] },
    { id := .suddenAverageCongruence
      formula := .atom .suddenAverageRespectsPointwiseEquality
      role := .setupPremise
      sources :=
        [manuscriptPage 2
          "the overbar is the ensemble average over trajectory work values"
          .normalizedStatement] },
    { id := .freeEnergyPerturbationIdentity
      formula := .atom .freeEnergyPerturbationIdentityEq5
      role := .mainConclusion
      sources :=
        [manuscriptPage 4 "free-energy perturbation identity, eq. (5)"
          .directStatement] },

    { id := .consequenceConditions
      formula := .atom .consequenceWeakReservoirConditions
      role := .setupPremise
      sources :=
        [manuscriptPage 6 "central equality in the weak-coupling regime"
          .directStatement] },
    { id := .consequenceEquality
      formula := .atom .consequenceJarzynskiEquality
      role := .intermediate
      sources := [manuscriptPage 6 "eq. (2a)" .directStatement] },
    { id := .meanWorkDefinition
      formula := .atom .meanWorkIsEnsembleAverage
      role := .termDefinition
      sources :=
        [manuscriptPage 2 "overbar average of W" .directStatement,
         manuscriptPage 6 "finite ordinary work moment for the real-valued Jensen consequence"
           .reconstructedStep] },
    { id := .workVarianceDefinition
      formula := .atom .workVarianceIsEnsembleVariance
      role := .termDefinition
      sources := [manuscriptPage 7 "sigma squared is the ensemble variance of the same work variable"
        .directStatement] },
    { id := .jensenBound
      formula := .atom .exponentialJensenBound
      role := .setupPremise
      sources :=
        [manuscriptPage 6
          "convexity applied to the actual ensemble average of trajectory work after eq. (10)"
          .directStatement,
         manuscriptPage 6 "normalized realization measure and integrable work and exponential work"
           .reconstructedStep] },
    { id := .meanWorkBound
      formula := .atom .meanWorkBoundEq1
      role := .mainConclusion
      sources :=
        [manuscriptPage 6 "derive mean W >= Delta F from eq. (2a)"
          .directStatement] },
    { id := .nonnegativeDissipation
      formula := .atom .dissipatedWorkNonnegative
      role := .intermediate
      sources :=
        [manuscriptPage 2 "W_diss = mean W - Delta F"
          .directStatement] },
    { id := .gaussianDistribution
      formula := .atom .gaussianWorkDistribution
      role := .setupPremise
      sources :=
        [manuscriptPage 7 "if the work distribution happens to be Gaussian"
          .directStatement] },
    { id := .cumulantExpansion
      formula := .atom .cumulantExpansionValid
      role := .setupPremise
      sources :=
        [manuscriptPage 6 "cumulant expansion, eq. (11)"
          .directStatement] },
    { id := .gaussianCalculation
      formula := .atom .gaussianCumulantCalculation
      role := .intermediate
      sources :=
        [manuscriptPage 6 "expand the right side of equation (2b) in cumulants"
          .directStatement,
         manuscriptPage 7 "Gaussian truncation keeps the first two cumulants"
          .directStatement] },
    { id := .fluctuationDissipationRelation
      formula := .atom .gaussianFluctuationDissipationRelationEq12
      role := .intermediate
      sources :=
        [manuscriptPage 7 "W_diss = beta sigma^2/2"
          .directStatement] },

    { id := .noseHooverEquations
      formula := .atom .noseHooverDynamics
      role := .setupPremise
      sources :=
        [manuscriptPage 8 "Nosé-Hoover equations (13)-(14)"
          .directStatement] },
    { id := .noseHooverPreparation
      formula := .atom .noseHooverCanonicalInitialDensityEq15
      role := .setupPremise
      sources :=
        [manuscriptPage 8 "extended canonical density, eq. (15)"
          .directStatement] },
    { id := .noseHooverDensityEquation
      formula := .atom .noseHooverDensityEvolutionEq16
      role := .setupPremise
      sources :=
        [manuscriptPage 8 "density evolution, eq. (16)"
          .directStatement] },
    { id := .noseHooverWorkEquation
      formula := .atom .noseHooverAccumulatedWorkEq17
      role := .setupPremise
      sources :=
        [manuscriptPage 8 "accumulated-work equation (17)"
          .directStatement] },
    { id := .noseHooverCalculation
      formula := .atom .noseHooverPhaseSpaceCalculation
      role := .intermediate
      sources :=
        [manuscriptPage 9 "repeat the phase-space steps leading to eq. (8)"
          .directStatement] },
    { id := .noseHooverEquality
      formula := .atom .noseHooverJarzynskiEqualityWithoutWeakCoupling
      role := .mainConclusion
      sources :=
        [manuscriptPage 9
          "eq. (2) holds without weak coupling or chaotic evolution"
          .directStatement] },
    { id := .metropolisEquations
      formula := .atom .metropolisDynamics
      role := .setupPremise
      sources :=
        [manuscriptPage 9 "Metropolis dynamics with discrete updates"
          .directStatement] },
    { id := .metropolisPreparation
      formula := .atom .metropolisCanonicalPreparation
      role := .setupPremise
      sources :=
        [manuscriptPage 9 "thermostatted Metropolis implementation"
          .normalizedStatement] },
    { id := .metropolisWorkDefinition
      formula := .atom .metropolisDiscreteWorkSum
      role := .termDefinition
      sources :=
        [manuscriptPage 9 "work is the sum of successive Hamiltonian changes"
          .directStatement] },
    { id := .metropolisCalculationOutput
      formula := .atom .metropolisCalculation
      role := .intermediate
      sources :=
        [manuscriptPage 9 "it may similarly be established"
          .directStatement] },
    { id := .metropolisEquality
      formula := .atom .metropolisJarzynskiEquality
      role := .mainConclusion
      sources :=
        [manuscriptPage 9 "eq. (2) valid without additional assumptions"
          .directStatement] },

    { id := .practicalConditions
      formula := .atom .practicalWeakReservoirConditions
      role := .setupPremise
      sources :=
        [manuscriptPage 7 "classical weak-coupling applicability regime"
          .directStatement] },
    { id := .practicalEquality
      formula := .atom .practicalJarzynskiEquality
      role := .intermediate
      sources :=
        [manuscriptPage 7 "exact identity remains the target prediction"
          .directStatement] },
    { id := .practicalSamplingDomain
      formula := .atom .practicalSamplingDomain
      role := .setupPremise
      sources := [manuscriptPage 7 "a specified experiment, desired accuracy, and an affordable number of measurements"
        .reconstructedStep,
        manuscriptPage 9 "actual repeated-trial laws, accuracy, and confidence specify a finite sampling problem"
          .reconstructedStep] },
    { id := .largeFluctuationCondition
      formula := .atom .largeFluctuationsComparedWithThermalScale
      role := .setupPremise
      sources :=
        [manuscriptPage 7
          "sigma is much greater than beta^-1 in the rare-event regime"
          .directStatement] },
    { id := .largeFluctuationBridge
      formula := .atom .largeFluctuationsProduceRareEventDominance
      role := .setupPremise
      sources :=
        [manuscriptPage 7
          "large work fluctuations may cause rare low-work tails to dominate; this is a selected assessment"
          .directStatement] },
    { id := .rareEventDominance
      formula := .atom .rareEventDominance
      role := .intermediate
      sources :=
        [manuscriptPage 7 "rare low-work events dominate the exponential average"
          .directStatement] },
    { id := .samplingRiskAssessment
      formula := .atom .rareEventBudgetRiskAssessment
      role := .setupPremise
      sources :=
        [manuscriptPage 7
          "failure probability at every affordable count exceeds the declared allowance in the assessed rare-event regime"
          .directStatement,
         manuscriptPage 9 "same caution for numerical simulations"
          .directStatement] },
    { id := .budgetLimitedSampling
      formula := .atom .budgetLimitedSampling
      role := .mainConclusion
      sources :=
        [manuscriptPage 7 "sampling is obstructed within the selected resource and accuracy budget, not at every finite count"
          .reconstructedStep] },
    { id := .computationalSamplingDomain
      formula := .atom .computationalSamplingDomain
      role := .setupPremise
      sources := [manuscriptPage 9 "finite repeated switching simulations and their actual exponential-work estimator"
        .reconstructedStep] },
    { id := .samplingConsistencyCalculation
      formula := .atom .exponentialSamplingConsistencyCalculation
      role := .setupPremise
      sources := [manuscriptPage 9 "mathematical convergence of the empirical exponential average as the number of simulations increases"
        .reconstructedStep] },
    { id := .exponentialSampleMeanConsistency
      formula := .atom .exponentialSampleMeanConsistent
      role := .intermediate
      sources := [manuscriptPage 9 "convergence in probability is the selected realization of the empirical-average convergence claim"
        .normalizedStatement] },
    { id := .freeEnergySamplingConsistency
      formula := .atom .freeEnergyEstimatorConsistent
      role := .mainConclusion
      sources := [manuscriptPage 9 "the logarithmic work estimator converges to Delta F as the number of simulations tends to infinity"
        .directStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifySwitchingSetup
      premises := []
      conclusion := .switchingSetup
      inference := .introduce
      justification := .definition },
    { id := .statePositiveInverseTemperature
      premises := []
      conclusion := .inverseTemperature
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .defineTrajectoryWork
      premises := []
      conclusion := .workDefinition
      inference := .introduce
      justification := .definition },
    { id := .prepareIsolatedCanonicalEnsemble
      premises := []
      conclusion := .isolatedPreparation
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateIsolatedCanonicalDensityEquation
      premises := []
      conclusion := .isolatedCanonicalDensity
      inference := .introduce
      justification := .definition },
    { id := .imposeIsolatedHamiltonianDynamics
      premises := []
      conclusion := .isolatedDynamics
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .identifyIsolatedWorkWithEnergyChange
      premises := []
      conclusion := .isolatedWorkEnergy
      inference := .transport
      justification := .paperDerivation },
    { id := .invokeLiouvilleConservation
      premises := []
      conclusion := .isolatedLiouville
      inference := .transport
      justification := .importedResult },
    { id := .stateExponentialAveragePhaseIntegral
      premises := []
      conclusion := .isolatedAverageIntegral
      inference := .introduce
      justification := .definition },
    { id := .derivePointwiseBoltzmannCancellation
      premises :=
        [.isolatedCanonicalDensity, .isolatedWorkEnergy,
          .isolatedLiouville]
      conclusion := .isolatedPointwiseCancellation
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .statePhaseSpaceIntegralCongruence
      premises := []
      conclusion := .integralCongruence
      inference := .computation
      justification := .importedResult },
    { id := .statePhaseSpaceIntegralScaling
      premises := []
      conclusion := .integralScaling
      inference := .computation
      justification := .importedResult },
    { id := .identifyFinalBoltzmannIntegral
      premises := []
      conclusion := .finalBoltzmannIntegral
      inference := .introduce
      justification := .definition },
    { id := .defineSystemPartitionRatio
      premises := []
      conclusion := .partitionRatioDefinition
      inference := .introduce
      justification := .definition },
    { id := .deriveIsolatedPartitionRatio
      premises :=
        [.isolatedAverageIntegral, .isolatedPointwiseCancellation,
          .integralCongruence, .integralScaling, .finalBoltzmannIntegral,
          .partitionRatioDefinition]
      conclusion := .isolatedPartitionRatio
      inference := .computation
      justification := .paperDerivation },
    { id := .stateIsolatedFreeEnergyRelation
      premises := []
      conclusion := .isolatedFreeEnergyRelation
      inference := .introduce
      justification := .importedResult },
    { id := .concludeIsolatedEquality
      premises := [.isolatedPartitionRatio, .isolatedFreeEnergyRelation]
      conclusion := .isolatedEquality
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveIsolatedLogEquality
      premises := [.inverseTemperature, .isolatedEquality]
      conclusion := .isolatedLogEquality
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateReservoirCanonicalDensityEquation
      premises := []
      conclusion := .reservoirCanonicalDensity
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateReservoirWorkEnergyEquation
      premises := []
      conclusion := .reservoirWorkEnergy
      inference := .transport
      justification := .paperDerivation },
    { id := .stateReservoirLiouvilleTransportEquation
      premises := []
      conclusion := .reservoirLiouville
      inference := .transport
      justification := .importedResult },
    { id := .stateReservoirExponentialAveragePhaseIntegral
      premises := []
      conclusion := .reservoirAverageIntegral
      inference := .introduce
      justification := .definition },
    { id := .deriveReservoirPointwiseBoltzmannCancellation
      premises :=
        [.reservoirCanonicalDensity, .reservoirWorkEnergy,
          .reservoirLiouville]
      conclusion := .reservoirPointwiseCancellation
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateReservoirIntegralCongruence
      premises := []
      conclusion := .reservoirIntegralCongruence
      inference := .computation
      justification := .importedResult },
    { id := .stateReservoirIntegralScaling
      premises := []
      conclusion := .reservoirIntegralScaling
      inference := .computation
      justification := .importedResult },
    { id := .identifyReservoirInitialBoltzmannIntegral
      premises := []
      conclusion := .reservoirInitialIntegral
      inference := .introduce
      justification := .definition },
    { id := .identifyReservoirFinalBoltzmannIntegral
      premises := []
      conclusion := .reservoirFinalIntegral
      inference := .introduce
      justification := .definition },
    { id := .stateFullEndpointBoltzmannIntegralCongruence
      premises := []
      conclusion := .reservoirEndpointIntegralCongruence
      inference := .computation
      justification := .importedResult },
    { id := .defineFullPartitionRatio
      premises := []
      conclusion := .reservoirRatioDefinition
      inference := .introduce
      justification := .definition },
    { id := .deriveFullPartitionRatio
      premises :=
        [.reservoirAverageIntegral, .reservoirPointwiseCancellation,
          .reservoirIntegralCongruence, .reservoirIntegralScaling,
          .reservoirFinalIntegral, .reservoirRatioDefinition]
      conclusion := .reservoirPartitionRatio
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveFullPartitionRatioEndpointInvariant
      premises :=
        [.reservoirInitialIntegral, .reservoirFinalIntegral,
          .reservoirEndpointIntegralCongruence, .reservoirRatioDefinition]
      conclusion := .reservoirEndpointInvariant
      inference := .computation
      justification := .paperDerivation },
    { id := .stateQuasistaticReferences
      premises := []
      conclusion := .quasistaticReferences
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateReferenceAverageCongruence
      premises := []
      conclusion := .referenceAverageCongruence
      inference := .introduce
      justification := .definition },
    { id := .stateReferenceAverageConstant
      premises := []
      conclusion := .referenceAverageConstant
      inference := .introduce
      justification := .definition },
    { id := .deriveQuasistaticComparisonEquality
      premises :=
        [.quasistaticReferences, .referenceAverageCongruence,
          .referenceAverageConstant]
      conclusion := .quasistaticComparisonEquality
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateWeakCouplingReduction
      premises := []
      conclusion := .weakCouplingReduction
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateEndpointPartitionRelation
      premises := []
      conclusion := .endpointPartitionRelation
      inference := .introduce
      justification := .importedResult },
    { id := .deriveCentralWeakReservoirLaw
      premises :=
        [.reservoirPartitionRatio, .reservoirEndpointInvariant,
          .quasistaticComparisonEquality]
      conclusion := .centralWeakReservoirLaw
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveDirectReductionLaw
      premises :=
        [.reservoirPartitionRatio, .weakCouplingReduction,
          .endpointPartitionRelation]
      conclusion := .directReductionLaw
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .instantiateSelectedReservoirConditions
      premises := []
      conclusion := .selectedReservoirConditions
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveSelectedReservoirEquality
      premises := [.centralWeakReservoirLaw, .selectedReservoirConditions]
      conclusion := .selectedReservoirEquality
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .identifySameFullEndpointSetup
      premises := []
      conclusion := .sameFullEndpointSetup
      inference := .introduce
      justification := .definition },
    { id := .derivePathRateIndependence
      premises :=
        [.reservoirPartitionRatio, .reservoirEndpointInvariant,
          .sameFullEndpointSetup]
      conclusion := .pathRateIndependence
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .instantiateSlowConditions
      premises := []
      conclusion := .slowConditions
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveSlowEquality
      premises := [.centralWeakReservoirLaw, .slowConditions]
      conclusion := .slowEquality
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .takeQuasistaticLimit
      premises := []
      conclusion := .slowRegime
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateQuasistaticWorkFormula
      premises := []
      conclusion := .slowWorkFormula
      inference := .transport
      justification := .importedResult },
    { id := .stateSlowAverageCongruence
      premises := []
      conclusion := .slowAverageCongruence
      inference := .introduce
      justification := .definition },
    { id := .stateSlowAverageConstant
      premises := []
      conclusion := .slowAverageConstant
      inference := .introduce
      justification := .definition },
    { id := .deriveThermodynamicIntegrationIdentity
      premises :=
        [.slowEquality, .slowConditions, .slowRegime, .slowWorkFormula,
          .slowAverageCongruence, .slowAverageConstant]
      conclusion := .thermodynamicIntegrationIdentity
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .instantiateSuddenConditions
      premises := []
      conclusion := .suddenConditions
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveSuddenEquality
      premises := [.centralWeakReservoirLaw, .suddenConditions]
      conclusion := .suddenEquality
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .takeInstantaneousLimit
      premises := []
      conclusion := .suddenRegime
      inference := .approximation
      justification := .controlledApproximation },
    { id := .excludeHardWallException
      premises := []
      conclusion := .hardWallScope
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateSuddenWorkFormula
      premises := []
      conclusion := .suddenWorkFormula
      inference := .transport
      justification := .importedResult },
    { id := .stateSuddenAverageCongruence
      premises := []
      conclusion := .suddenAverageCongruence
      inference := .introduce
      justification := .definition },
    { id := .deriveFreeEnergyPerturbationIdentity
      premises :=
        [.suddenEquality, .suddenConditions, .suddenRegime,
          .hardWallScope, .suddenWorkFormula,
          .suddenAverageCongruence]
      conclusion := .freeEnergyPerturbationIdentity
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .instantiateConsequenceConditions
      premises := []
      conclusion := .consequenceConditions
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveConsequenceEquality
      premises := [.centralWeakReservoirLaw, .consequenceConditions]
      conclusion := .consequenceEquality
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .defineMeanWork
      premises := []
      conclusion := .meanWorkDefinition
      inference := .introduce
      justification := .definition },
    { id := .invokeExponentialJensenBound
      premises := []
      conclusion := .jensenBound
      inference := .computation
      justification := .importedResult },
    { id := .defineWorkVariance
      premises := []
      conclusion := .workVarianceDefinition
      inference := .introduce
      justification := .definition },
    { id := .deriveMeanWorkBound
      premises :=
        [.consequenceEquality, .consequenceConditions,
          .meanWorkDefinition, .jensenBound]
      conclusion := .meanWorkBound
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveNonnegativeDissipation
      premises := [.meanWorkBound]
      conclusion := .nonnegativeDissipation
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .assumeGaussianDistribution
      premises := []
      conclusion := .gaussianDistribution
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .invokeCumulantExpansion
      premises := []
      conclusion := .cumulantExpansion
      inference := .computation
      justification := .importedResult },
    { id := .stateGaussianCalculation
      premises := []
      conclusion := .gaussianCalculation
      inference := .computation
      justification := .deferredCalculation },
    { id := .deriveFluctuationDissipationRelation
      premises :=
        [.consequenceEquality, .consequenceConditions,
          .meanWorkDefinition, .workVarianceDefinition,
          .gaussianDistribution, .cumulantExpansion,
          .gaussianCalculation]
      conclusion := .fluctuationDissipationRelation
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateNoseHooverDynamics
      premises := []
      conclusion := .noseHooverEquations
      inference := .introduce
      justification := .definition },
    { id := .prepareNoseHooverEnsemble
      premises := []
      conclusion := .noseHooverPreparation
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveNoseHooverDensityEvolution
      premises := []
      conclusion := .noseHooverDensityEquation
      inference := .computation
      justification := .deferredCalculation },
    { id := .deriveNoseHooverWorkEquation
      premises := []
      conclusion := .noseHooverWorkEquation
      inference := .computation
      justification := .deferredCalculation },
    { id := .stateNoseHooverCalculation
      premises := []
      conclusion := .noseHooverCalculation
      inference := .computation
      justification := .deferredCalculation },
    { id := .concludeNoseHooverEquality
      premises :=
        [.noseHooverEquations, .noseHooverPreparation,
          .noseHooverDensityEquation, .noseHooverWorkEquation,
          .noseHooverCalculation]
      conclusion := .noseHooverEquality
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateMetropolisDynamics
      premises := []
      conclusion := .metropolisEquations
      inference := .introduce
      justification := .definition },
    { id := .prepareMetropolisEnsemble
      premises := []
      conclusion := .metropolisPreparation
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .defineMetropolisWorkSum
      premises := []
      conclusion := .metropolisWorkDefinition
      inference := .introduce
      justification := .definition },
    { id := .stateMetropolisCalculation
      premises := []
      conclusion := .metropolisCalculationOutput
      inference := .computation
      justification := .deferredCalculation },
    { id := .concludeMetropolisEquality
      premises :=
        [.metropolisEquations, .metropolisPreparation,
          .metropolisWorkDefinition, .metropolisCalculationOutput]
      conclusion := .metropolisEquality
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .instantiatePracticalConditions
      premises := []
      conclusion := .practicalConditions
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .derivePracticalEquality
      premises := [.centralWeakReservoirLaw, .practicalConditions]
      conclusion := .practicalEquality
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .stateLargeFluctuationCondition
      premises := []
      conclusion := .largeFluctuationCondition
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .specifyPracticalSamplingDomain
      premises := []
      conclusion := .practicalSamplingDomain
      inference := .introduce
      justification := .definition },
    { id := .stateLargeFluctuationBridge
      premises := []
      conclusion := .largeFluctuationBridge
      inference := .introduce
      justification := .authorExpectation },
    { id := .inferRareEventDominance
      premises := [.largeFluctuationCondition, .largeFluctuationBridge]
      conclusion := .rareEventDominance
      inference := .transport
      justification := .paperDerivation },
    { id := .stateSamplingRiskAssessment
      premises := []
      conclusion := .samplingRiskAssessment
      inference := .introduce
      justification := .authorExpectation },
    { id := .concludeBudgetLimitedSampling
      premises :=
        [.practicalSamplingDomain, .rareEventDominance, .samplingRiskAssessment]
      conclusion := .budgetLimitedSampling
      inference := .obstruction
      justification := .paperDerivation },
    { id := .specifyComputationalSamplingDomain
      premises := []
      conclusion := .computationalSamplingDomain
      inference := .introduce
      justification := .definition },
    { id := .stateSamplingConsistencyCalculation
      premises := []
      conclusion := .samplingConsistencyCalculation
      inference := .computation
      justification := .importedResult },
    { id := .deriveExponentialSampleMeanConsistency
      premises := [.computationalSamplingDomain, .samplingConsistencyCalculation]
      conclusion := .exponentialSampleMeanConsistency
      inference := .logicalComposition
      justification := .logicalRule },
    { id := .deriveFreeEnergySamplingConsistency
      premises := [.metropolisEquality, .computationalSamplingDomain, .exponentialSampleMeanConsistency]
      conclusion := .freeEnergySamplingConsistency
      inference := .logicalComposition
      justification := .paperDerivation } ]

def stepSources : StepId → List SourceRef
  | .specifySwitchingSetup =>
      [manuscriptPage 2 "introduce the switching experiment"
        .reconstructedStep]
  | .statePositiveInverseTemperature =>
      [manuscriptPage 2 "retain positive beta = 1/(k_B T)"
        .reconstructedStep]
  | .defineTrajectoryWork =>
      [manuscriptPage 3 "define trajectory work by eq. (3)"
        .reconstructedStep]
  | .prepareIsolatedCanonicalEnsemble =>
      [manuscriptPage 4 "prepare the isolated canonical ensemble"
        .reconstructedStep]
  | .stateIsolatedCanonicalDensityEquation =>
      [manuscriptPage 4 "state f(z,0) = Z0^-1 exp(-beta H0(z))"
        .reconstructedStep]
  | .imposeIsolatedHamiltonianDynamics =>
      [manuscriptPage 4 "evolve deterministically under H_lambda"
        .reconstructedStep]
  | .identifyIsolatedWorkWithEnergyChange =>
      [manuscriptPage 5 "identify accumulated work with energy change"
        .reconstructedStep]
  | .invokeLiouvilleConservation =>
      [manuscriptPage 5 "apply Liouville's theorem" .reconstructedStep]
  | .stateExponentialAveragePhaseIntegral =>
      [manuscriptPage 4 "express the average by eq. (6)"
        .reconstructedStep]
  | .derivePointwiseBoltzmannCancellation =>
      [manuscriptPage 5
        "derive the pointwise density-work Boltzmann identity"
        .reconstructedStep]
  | .statePhaseSpaceIntegralCongruence =>
      [manuscriptPage 5 "integrate the pointwise identity"
        .reconstructedStep]
  | .statePhaseSpaceIntegralScaling =>
      [manuscriptPage 5 "extract Z0^-1 from the integral"
        .reconstructedStep]
  | .identifyFinalBoltzmannIntegral =>
      [manuscriptPage 5 "identify the final Boltzmann integral with Z1"
        .reconstructedStep]
  | .defineSystemPartitionRatio =>
      [manuscriptPage 5 "form the endpoint ratio Z1/Z0"
        .reconstructedStep]
  | .deriveIsolatedPartitionRatio =>
      [manuscriptPage 5 "compose the integral identities to obtain eq. (8)"
        .reconstructedStep]
  | .stateIsolatedFreeEnergyRelation =>
      [manuscriptPage 3 "use F_lambda = -beta^-1 log Z_lambda"
        .reconstructedStep]
  | .concludeIsolatedEquality =>
      [manuscriptPage 5 "combine eq. (8) with the free-energy relation"
        .reconstructedStep]
  | .deriveIsolatedLogEquality =>
      [manuscriptPage 2
        "rewrite eq. (2a) as the logarithmic form eq. (2b)"
        .reconstructedStep]
  | .stateReservoirCanonicalDensityEquation =>
      [manuscriptPage 5 "populate the full phase space canonically"
        .reconstructedStep]
  | .stateReservoirWorkEnergyEquation =>
      [manuscriptPage 5 "identify work with total energy change"
        .reconstructedStep]
  | .stateReservoirLiouvilleTransportEquation =>
      [manuscriptPage 5
        "use isolated Hamiltonian transport in the full phase space"
        .reconstructedStep]
  | .stateReservoirExponentialAveragePhaseIntegral =>
      [manuscriptPage 5 "apply equation (6) in the full phase space"
        .reconstructedStep]
  | .deriveReservoirPointwiseBoltzmannCancellation =>
      [manuscriptPage 5
        "repeat the density-work cancellation with y, G, and Y"
        .reconstructedStep]
  | .stateReservoirIntegralCongruence =>
      [manuscriptPage 5 "integrate the full-space pointwise identity"
        .reconstructedStep]
  | .stateReservoirIntegralScaling =>
      [manuscriptPage 5 "extract Y0^-1 from the full-space integral"
        .reconstructedStep]
  | .identifyReservoirInitialBoltzmannIntegral =>
      [manuscriptPage 5 "identify the initial full-space integral with Y0"
        .reconstructedStep]
  | .identifyReservoirFinalBoltzmannIntegral =>
      [manuscriptPage 5 "identify the final full-space integral with Y1"
        .reconstructedStep]
  | .stateFullEndpointBoltzmannIntegralCongruence =>
      [manuscriptPage 6
        "use the same full phase space for fixed G0, G1, and temperature"
        .reconstructedStep]
  | .defineFullPartitionRatio =>
      [manuscriptPage 6 "form Y1/Y0" .reconstructedStep]
  | .deriveFullPartitionRatio =>
      [manuscriptPage 6 "derive equation (9)" .reconstructedStep]
  | .deriveFullPartitionRatioEndpointInvariant =>
      [manuscriptPage 6
        "derive that Y1/Y0 is fixed by endpoint Hamiltonians and temperature"
        .reconstructedStep]
  | .stateQuasistaticReferences =>
      [manuscriptPage 6
        "use the quasistatic comparison with W equal to Delta F"
        .reconstructedStep]
  | .stateReferenceAverageCongruence =>
      [manuscriptPage 2 "use extensionality of the ensemble average"
        .reconstructedStep]
  | .stateReferenceAverageConstant =>
      [manuscriptPage 6 "average the common quasistatic work value"
        .reconstructedStep]
  | .deriveQuasistaticComparisonEquality =>
      [manuscriptPage 6
        "first establish the quasistatic exponential average from W equal to Delta F for every ensemble member"
        .reconstructedStep]
  | .stateWeakCouplingReduction =>
      [manuscriptPage 6 "reduce Y1/Y0 to Z1/Z0 at weak coupling"
        .reconstructedStep]
  | .stateEndpointPartitionRelation =>
      [manuscriptPage 6 "identify Z1/Z0 with exp(-beta Delta F)"
        .reconstructedStep]
  | .deriveCentralWeakReservoirLaw =>
      [manuscriptPage 6
        "transfer the quasistatic equality to every path and switching time"
        .reconstructedStep]
  | .deriveDirectReductionLaw =>
      [manuscriptPage 6
        "derive eq. (10) directly by reducing Y1/Y0 to Z1/Z0"
        .reconstructedStep]
  | .instantiateSelectedReservoirConditions =>
      [manuscriptPage 5 "instantiate one physical-reservoir protocol"
        .reconstructedStep]
  | .deriveSelectedReservoirEquality =>
      [manuscriptPage 6 "apply the central law to that protocol"
        .reconstructedStep]
  | .identifySameFullEndpointSetup =>
      [manuscriptPage 2 "hold A and B fixed" .reconstructedStep,
       manuscriptPage 5
        "hold the reservoir Hamiltonian and system-reservoir interaction fixed"
        .reconstructedStep]
  | .derivePathRateIndependence =>
      [manuscriptPage 6 "compare the endpoint-determined Y1/Y0 ratios"
        .reconstructedStep]
  | .instantiateSlowConditions =>
      [manuscriptPage 3 "instantiate the slow protocol"
        .reconstructedStep]
  | .deriveSlowEquality =>
      [manuscriptPage 3 "apply eq. (2) in the slow limit"
        .reconstructedStep]
  | .takeQuasistaticLimit =>
      [manuscriptPage 3 "take t_s to infinity" .reconstructedStep]
  | .stateQuasistaticWorkFormula =>
      [manuscriptPage 3 "use the quasistatic work integral"
        .reconstructedStep]
  | .stateSlowAverageCongruence =>
      [manuscriptPage 2 "use the ensemble-average definition"
        .reconstructedStep]
  | .stateSlowAverageConstant =>
      [manuscriptPage 3 "average the common trajectory value"
        .reconstructedStep]
  | .deriveThermodynamicIntegrationIdentity =>
      [manuscriptPage 4 "obtain eq. (4)" .reconstructedStep]
  | .instantiateSuddenConditions =>
      [manuscriptPage 4 "instantiate the sudden protocol"
        .reconstructedStep]
  | .deriveSuddenEquality =>
      [manuscriptPage 4 "apply eq. (2) in the sudden limit"
        .reconstructedStep]
  | .takeInstantaneousLimit =>
      [manuscriptPage 4 "take t_s to zero" .reconstructedStep]
  | .excludeHardWallException =>
      [originalPaper "reference [2] scope restriction" .reconstructedStep]
  | .stateSuddenWorkFormula =>
      [manuscriptPage 4 "replace work by Delta H" .reconstructedStep]
  | .stateSuddenAverageCongruence =>
      [manuscriptPage 2 "use extensionality of the ensemble average"
        .reconstructedStep]
  | .deriveFreeEnergyPerturbationIdentity =>
      [manuscriptPage 4 "obtain eq. (5)" .reconstructedStep]
  | .instantiateConsequenceConditions =>
      [manuscriptPage 6 "instantiate the central identity"
        .reconstructedStep]
  | .deriveConsequenceEquality =>
      [manuscriptPage 6 "apply eq. (10)" .reconstructedStep]
  | .defineMeanWork =>
      [manuscriptPage 2 "define mean work by ensemble averaging"
        .reconstructedStep]
  | .defineWorkVariance =>
      [manuscriptPage 7 "identify sigma squared with the second centered moment of the work law"
        .reconstructedStep]
  | .invokeExponentialJensenBound =>
      [manuscriptPage 6
        "apply exponential convexity to ensembleAverage(work)"
        .reconstructedStep]
  | .deriveMeanWorkBound =>
      [manuscriptPage 6 "derive eq. (1) from eq. (2a)"
        .reconstructedStep]
  | .deriveNonnegativeDissipation =>
      [manuscriptPage 2 "subtract Delta F from mean W"
        .reconstructedStep]
  | .assumeGaussianDistribution =>
      [manuscriptPage 7 "specialize to a Gaussian work distribution"
        .reconstructedStep]
  | .invokeCumulantExpansion =>
      [manuscriptPage 6 "invoke eq. (11)" .reconstructedStep]
  | .stateGaussianCalculation =>
      [manuscriptPage 7 "truncate to the first two cumulants"
        .reconstructedStep]
  | .deriveFluctuationDissipationRelation =>
      [manuscriptPage 7 "derive W_diss = beta sigma^2/2"
        .reconstructedStep]
  | .stateNoseHooverDynamics =>
      [manuscriptPage 8 "introduce equations (13)-(14)"
        .reconstructedStep]
  | .prepareNoseHooverEnsemble =>
      [manuscriptPage 8 "use initial density (15)" .reconstructedStep]
  | .deriveNoseHooverDensityEvolution =>
      [manuscriptPage 8 "establish equation (16)" .reconstructedStep]
  | .deriveNoseHooverWorkEquation =>
      [manuscriptPage 8 "establish equation (17)" .reconstructedStep]
  | .stateNoseHooverCalculation =>
      [manuscriptPage 9 "repeat the phase-space integration"
        .reconstructedStep]
  | .concludeNoseHooverEquality =>
      [manuscriptPage 9 "conclude eq. (2) without weak coupling or chaos"
        .reconstructedStep]
  | .stateMetropolisDynamics =>
      [manuscriptPage 9 "introduce discrete Metropolis evolution"
        .reconstructedStep]
  | .prepareMetropolisEnsemble =>
      [manuscriptPage 9 "use the thermostatted initial ensemble"
        .reconstructedStep]
  | .defineMetropolisWorkSum =>
      [manuscriptPage 9 "define the discrete work sum"
        .reconstructedStep]
  | .stateMetropolisCalculation =>
      [manuscriptPage 9 "state the analogous discrete calculation"
        .reconstructedStep]
  | .concludeMetropolisEquality =>
      [manuscriptPage 9 "conclude eq. (2) for Metropolis dynamics"
        .reconstructedStep]
  | .instantiatePracticalConditions =>
      [manuscriptPage 7 "instantiate an experimentally relevant protocol"
        .reconstructedStep]
  | .derivePracticalEquality =>
      [manuscriptPage 7 "retain exact validity in that regime"
        .reconstructedStep]
  | .specifyPracticalSamplingDomain =>
      [manuscriptPage 7 "specify the repeated-trial law, relative accuracy, confidence, and affordable count"
        .reconstructedStep]
  | .stateLargeFluctuationCondition =>
      [manuscriptPage 7 "specialize to sigma much greater than beta^-1"
        .reconstructedStep]
  | .stateLargeFluctuationBridge =>
      [manuscriptPage 7 "relate large sigma to low-work tail dominance"
        .reconstructedStep]
  | .inferRareEventDominance =>
      [manuscriptPage 7 "identify statistically rare dominant events"
        .reconstructedStep]
  | .stateSamplingRiskAssessment =>
      [manuscriptPage 7 "assess quantitative risk for the selected affordable counts"
        .reconstructedStep]
  | .concludeBudgetLimitedSampling =>
      [manuscriptPage 7 "infer a budget-relative obstruction without denying every finite count"
        .reconstructedStep]
  | .specifyComputationalSamplingDomain =>
      [manuscriptPage 9 "specify finite switching samples and the exponential-work average"
        .reconstructedStep]
  | .stateSamplingConsistencyCalculation =>
      [manuscriptPage 9 "retain the repeated-sampling convergence input"
        .reconstructedStep]
  | .deriveExponentialSampleMeanConsistency =>
      [manuscriptPage 9 "apply the convergence calculation to the actual repeated-trial law"
        .reconstructedStep]
  | .deriveFreeEnergySamplingConsistency =>
      [manuscriptPage 9 "use the positive exact mean and continuity of the logarithm"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | isolatedHamiltonian
  | fullReservoirPartitionRatio
  | physicalReservoir
  | directWeakCouplingReduction
  | quasistaticLimit
  | suddenLimit
  | ensembleConsequences
  | thermostatExtensions
  | practicalScope
  | finiteSamplingConsistency
deriving DecidableEq, Repr

inductive RouteKind where
  | exactHamiltonianDerivation
  | exactReservoirDerivation
  | weakCouplingDerivation
  | directPartitionReduction
  | equilibriumLimit
  | ensembleConsequence
  | alternativeDynamics
  | applicabilityQualification
deriving DecidableEq, Repr

def isolatedHamiltonianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .isolatedHamiltonian
    kind := .exactHamiltonianDerivation
    dependsOn := []
    steps :=
      [ .specifySwitchingSetup,
        .statePositiveInverseTemperature,
        .defineTrajectoryWork,
        .prepareIsolatedCanonicalEnsemble,
        .stateIsolatedCanonicalDensityEquation,
        .imposeIsolatedHamiltonianDynamics,
        .identifyIsolatedWorkWithEnergyChange,
        .invokeLiouvilleConservation,
        .stateExponentialAveragePhaseIntegral,
        .derivePointwiseBoltzmannCancellation,
        .statePhaseSpaceIntegralCongruence,
        .statePhaseSpaceIntegralScaling,
        .identifyFinalBoltzmannIntegral,
        .defineSystemPartitionRatio,
        .deriveIsolatedPartitionRatio,
        .stateIsolatedFreeEnergyRelation,
        .concludeIsolatedEquality,
        .deriveIsolatedLogEquality ]
    outputs := [.isolatedEquality, .isolatedLogEquality] }

def fullReservoirPartitionRatioRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fullReservoirPartitionRatio
    kind := .exactReservoirDerivation
    dependsOn := []
    steps :=
      [ .stateReservoirCanonicalDensityEquation,
        .stateReservoirWorkEnergyEquation,
        .stateReservoirLiouvilleTransportEquation,
        .stateReservoirExponentialAveragePhaseIntegral,
        .deriveReservoirPointwiseBoltzmannCancellation,
        .stateReservoirIntegralCongruence,
        .stateReservoirIntegralScaling,
        .identifyReservoirInitialBoltzmannIntegral,
        .identifyReservoirFinalBoltzmannIntegral,
        .stateFullEndpointBoltzmannIntegralCongruence,
        .defineFullPartitionRatio,
        .deriveFullPartitionRatio,
        .deriveFullPartitionRatioEndpointInvariant ]
    outputs := [.reservoirPartitionRatio, .reservoirEndpointInvariant] }

def physicalReservoirRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalReservoir
    kind := .weakCouplingDerivation
    dependsOn := [.fullReservoirPartitionRatio]
    steps :=
      [ .identifySameFullEndpointSetup,
        .derivePathRateIndependence,
        .stateQuasistaticReferences,
        .stateReferenceAverageCongruence,
        .stateReferenceAverageConstant,
        .deriveQuasistaticComparisonEquality,
        .deriveCentralWeakReservoirLaw,
        .instantiateSelectedReservoirConditions,
        .deriveSelectedReservoirEquality ]
    outputs :=
      [.centralWeakReservoirLaw, .selectedReservoirEquality,
        .pathRateIndependence] }

def directWeakCouplingReductionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .directWeakCouplingReduction
    kind := .directPartitionReduction
    dependsOn := [.fullReservoirPartitionRatio]
    steps :=
      [ .stateWeakCouplingReduction,
        .stateEndpointPartitionRelation,
        .deriveDirectReductionLaw ]
    outputs := [.directReductionLaw] }

def quasistaticLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasistaticLimit
    kind := .equilibriumLimit
    dependsOn := [.physicalReservoir]
    steps :=
      [ .instantiateSlowConditions,
        .deriveSlowEquality,
        .takeQuasistaticLimit,
        .stateQuasistaticWorkFormula,
        .stateSlowAverageCongruence,
        .stateSlowAverageConstant,
        .deriveThermodynamicIntegrationIdentity ]
    outputs := [.thermodynamicIntegrationIdentity] }

def suddenLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .suddenLimit
    kind := .equilibriumLimit
    dependsOn := [.physicalReservoir]
    steps :=
      [ .instantiateSuddenConditions,
        .deriveSuddenEquality,
        .takeInstantaneousLimit,
        .excludeHardWallException,
        .stateSuddenWorkFormula,
        .stateSuddenAverageCongruence,
        .deriveFreeEnergyPerturbationIdentity ]
    outputs := [.freeEnergyPerturbationIdentity] }

def ensembleConsequencesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ensembleConsequences
    kind := .ensembleConsequence
    dependsOn := [.physicalReservoir]
    steps :=
      [ .instantiateConsequenceConditions,
        .deriveConsequenceEquality,
        .defineMeanWork,
        .defineWorkVariance,
        .invokeExponentialJensenBound,
        .deriveMeanWorkBound,
        .deriveNonnegativeDissipation,
        .assumeGaussianDistribution,
        .invokeCumulantExpansion,
        .stateGaussianCalculation,
        .deriveFluctuationDissipationRelation ]
    outputs :=
      [.meanWorkBound, .nonnegativeDissipation,
        .fluctuationDissipationRelation] }

def thermostatExtensionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermostatExtensions
    kind := .alternativeDynamics
    dependsOn := []
    steps :=
      [ .stateNoseHooverDynamics,
        .prepareNoseHooverEnsemble,
        .deriveNoseHooverDensityEvolution,
        .deriveNoseHooverWorkEquation,
        .stateNoseHooverCalculation,
        .concludeNoseHooverEquality,
        .stateMetropolisDynamics,
        .prepareMetropolisEnsemble,
        .defineMetropolisWorkSum,
        .stateMetropolisCalculation,
        .concludeMetropolisEquality ]
    outputs := [.noseHooverEquality, .metropolisEquality] }

def practicalScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .practicalScope
    kind := .applicabilityQualification
    dependsOn := [.physicalReservoir]
    steps :=
      [ .instantiatePracticalConditions,
        .derivePracticalEquality,
        .specifyPracticalSamplingDomain,
        .stateLargeFluctuationCondition,
        .stateLargeFluctuationBridge,
        .inferRareEventDominance,
        .stateSamplingRiskAssessment,
        .concludeBudgetLimitedSampling ]
    outputs := [.practicalEquality, .budgetLimitedSampling] }

def finiteSamplingConsistencyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteSamplingConsistency
    kind := .ensembleConsequence
    dependsOn := [.thermostatExtensions]
    steps := [.specifyComputationalSamplingDomain, .stateSamplingConsistencyCalculation,
      .deriveExponentialSampleMeanConsistency, .deriveFreeEnergySamplingConsistency]
    outputs := [.freeEnergySamplingConsistency] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [ isolatedHamiltonianRoute,
    fullReservoirPartitionRatioRoute,
    physicalReservoirRoute,
    directWeakCouplingReductionRoute,
    quasistaticLimitRoute,
    suddenLimitRoute,
    ensembleConsequencesRoute,
    thermostatExtensionsRoute,
    practicalScopeRoute,
    finiteSamplingConsistencyRoute ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Jarzynski's 1997 nonequilibrium work identity"
    sources :=
      [originalPaper "complete original arXiv v1 manuscript"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .centralWeakReservoirLaw }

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
    isolatedHamiltonianRoute.dependsOn = [] /\
      fullReservoirPartitionRatioRoute.dependsOn = [] /\
      physicalReservoirRoute.dependsOn = [.fullReservoirPartitionRatio] /\
      directWeakCouplingReductionRoute.dependsOn =
        [.fullReservoirPartitionRatio] /\
      quasistaticLimitRoute.dependsOn = [.physicalReservoir] /\
      suddenLimitRoute.dependsOn = [.physicalReservoir] /\
      ensembleConsequencesRoute.dependsOn = [.physicalReservoir] /\
      thermostatExtensionsRoute.dependsOn = [] /\
      practicalScopeRoute.dependsOn = [.physicalReservoir] /\
      finiteSamplingConsistencyRoute.dependsOn = [.thermostatExtensions] := by
  decide

theorem isolated_source_contract_steps_are_independent_hypotheses :
    argument.stepRule? .statePositiveInverseTemperature =
        some ([], .inverseTemperature) /\
      argument.stepRule? .defineTrajectoryWork =
        some ([], .workDefinition) /\
      argument.stepRule? .prepareIsolatedCanonicalEnsemble =
        some ([], .isolatedPreparation) /\
      argument.stepRule? .stateIsolatedCanonicalDensityEquation =
        some ([], .isolatedCanonicalDensity) /\
      argument.stepRule? .imposeIsolatedHamiltonianDynamics =
        some ([], .isolatedDynamics) /\
      argument.stepRule? .identifyIsolatedWorkWithEnergyChange =
        some ([], .isolatedWorkEnergy) /\
      argument.stepRule? .invokeLiouvilleConservation =
        some ([], .isolatedLiouville) /\
      argument.stepRule? .stateExponentialAveragePhaseIntegral =
        some ([], .isolatedAverageIntegral) := by
  native_decide

theorem limit_and_extension_source_contract_steps_are_independent_hypotheses :
    argument.stepRule? .stateQuasistaticWorkFormula =
        some ([], .slowWorkFormula) /\
      argument.stepRule? .stateSuddenWorkFormula =
        some ([], .suddenWorkFormula) /\
      argument.stepRule? .stateSuddenAverageCongruence =
        some ([], .suddenAverageCongruence) /\
      argument.stepRule? .deriveNoseHooverDensityEvolution =
        some ([], .noseHooverDensityEquation) /\
      argument.stepRule? .deriveNoseHooverWorkEquation =
        some ([], .noseHooverWorkEquation) /\
      argument.stepRule? .defineMetropolisWorkSum =
        some ([], .metropolisWorkDefinition) /\
      argument.stepRule? .stateLargeFluctuationCondition =
        some ([], .largeFluctuationCondition) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .derivePointwiseBoltzmannCancellation =
        some ([.isolatedCanonicalDensity, .isolatedWorkEnergy,
          .isolatedLiouville], .isolatedPointwiseCancellation) /\
      argument.stepRule? .deriveIsolatedPartitionRatio =
        some ([.isolatedAverageIntegral, .isolatedPointwiseCancellation,
          .integralCongruence, .integralScaling, .finalBoltzmannIntegral,
          .partitionRatioDefinition], .isolatedPartitionRatio) /\
      argument.stepRule? .deriveIsolatedLogEquality =
        some ([.inverseTemperature, .isolatedEquality],
          .isolatedLogEquality) /\
      argument.stepRule? .deriveFullPartitionRatio =
        some ([.reservoirAverageIntegral, .reservoirPointwiseCancellation,
          .reservoirIntegralCongruence, .reservoirIntegralScaling,
          .reservoirFinalIntegral, .reservoirRatioDefinition],
          .reservoirPartitionRatio) /\
      argument.stepRule? .deriveCentralWeakReservoirLaw =
        some ([.reservoirPartitionRatio, .reservoirEndpointInvariant,
          .quasistaticComparisonEquality], .centralWeakReservoirLaw) /\
      argument.stepRule? .deriveDirectReductionLaw =
        some ([.reservoirPartitionRatio, .weakCouplingReduction,
          .endpointPartitionRelation], .directReductionLaw) := by
  native_decide

theorem limit_and_practical_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveThermodynamicIntegrationIdentity =
        some ([.slowEquality, .slowConditions, .slowRegime,
          .slowWorkFormula, .slowAverageCongruence, .slowAverageConstant],
          .thermodynamicIntegrationIdentity) /\
      argument.stepRule? .deriveFreeEnergyPerturbationIdentity =
        some ([.suddenEquality, .suddenConditions, .suddenRegime,
          .hardWallScope, .suddenWorkFormula,
          .suddenAverageCongruence], .freeEnergyPerturbationIdentity) /\
      argument.stepRule? .deriveMeanWorkBound =
        some ([.consequenceEquality, .consequenceConditions,
          .meanWorkDefinition, .jensenBound], .meanWorkBound) /\
      argument.stepRule? .deriveFluctuationDissipationRelation =
        some ([.consequenceEquality, .consequenceConditions,
          .meanWorkDefinition, .workVarianceDefinition, .gaussianDistribution, .cumulantExpansion,
          .gaussianCalculation], .fluctuationDissipationRelation) /\
      argument.stepRule? .inferRareEventDominance =
        some ([.largeFluctuationCondition, .largeFluctuationBridge],
          .rareEventDominance) := by
  native_decide

theorem central_law_retains_weak_coupling_qualification :
    argument.ClaimReliesOnJustification
      .centralWeakReservoirLaw .controlledApproximation := by
  decide

theorem path_rate_independence_depends_on_full_ratio_endpoint_invariance :
    argument.ClaimReliesOnStep
        .pathRateIndependence .deriveFullPartitionRatioEndpointInvariant ∧
      argument.ClaimIndependentOfStep
        .pathRateIndependence .deriveCentralWeakReservoirLaw := by
  decide

theorem path_rate_independence_depends_on_full_endpoint_setup :
    argument.ClaimReliesOnStep
      .pathRateIndependence .identifySameFullEndpointSetup := by
  decide

theorem central_law_depends_on_quasistatic_reference :
    argument.ClaimReliesOnStep
      .centralWeakReservoirLaw .stateQuasistaticReferences := by
  decide

theorem central_law_consumes_source_ordered_quasistatic_comparison :
    argument.ClaimReliesOnStep
        .centralWeakReservoirLaw .deriveQuasistaticComparisonEquality ∧
      argument.ClaimReliesOnStep
        .quasistaticComparisonEquality .stateQuasistaticReferences ∧
      argument.ClaimIndependentOfStep
        .quasistaticComparisonEquality .deriveCentralWeakReservoirLaw := by
  decide

theorem direct_reduction_law_is_independent_of_quasistatic_reference :
    directWeakCouplingReductionRoute.dependsOn =
        [.fullReservoirPartitionRatio] ∧
      argument.ClaimIndependentOfStep
        .directReductionLaw .stateQuasistaticReferences := by
  decide

theorem exact_reservoir_ratio_is_independent_of_quasistatic_reference :
    fullReservoirPartitionRatioRoute.dependsOn = [] ∧
      argument.ClaimIndependentOfStep
        .reservoirPartitionRatio .stateQuasistaticReferences ∧
      argument.ClaimIndependentOfStep
        .reservoirEndpointInvariant .stateQuasistaticReferences := by
  decide

theorem isolated_equality_is_independent_of_deferred_calculation :
    argument.ClaimIndependentOfJustification
      .isolatedEquality .deferredCalculation := by
  decide

theorem physical_reservoir_law_is_independent_of_deferred_calculation :
    argument.ClaimIndependentOfJustification
      .centralWeakReservoirLaw .deferredCalculation := by
  decide

theorem thermostat_equalities_are_independent_of_weak_coupling_step :
    argument.ClaimIndependentOfStep
        .noseHooverEquality .stateWeakCouplingReduction ∧
      argument.ClaimIndependentOfStep
        .metropolisEquality .stateWeakCouplingReduction := by
  decide

theorem practical_sampling_conclusion_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .budgetLimitedSampling .authorExpectation := by
  decide

theorem gaussian_relation_depends_on_jarzynski_equality :
    argument.ClaimReliesOnStep
      .fluctuationDissipationRelation .deriveConsequenceEquality := by
  decide

theorem mean_work_bound_depends_on_ensemble_mean_definition :
    argument.ClaimReliesOnStep
      .meanWorkBound .defineMeanWork := by
  decide

theorem finite_sampling_consistency_is_independent_of_the_practical_obstruction :
    argument.ClaimReliesOnStep .freeEnergySamplingConsistency .stateSamplingConsistencyCalculation ∧
      argument.ClaimReliesOnStep .freeEnergySamplingConsistency .concludeMetropolisEquality ∧
      argument.ClaimIndependentOfStep .freeEnergySamplingConsistency .stateSamplingRiskAssessment ∧
      argument.ClaimIndependentOfStep .freeEnergySamplingConsistency .stateLargeFluctuationCondition ∧
      argument.ClaimIndependentOfStep .freeEnergySamplingConsistency .stateWeakCouplingReduction := by
  decide

theorem the_budget_risk_claim_does_not_require_the_exact_work_identity :
    argument.ClaimReliesOnStep .budgetLimitedSampling .specifyPracticalSamplingDomain ∧
      argument.ClaimIndependentOfStep .budgetLimitedSampling .deriveCentralWeakReservoirLaw ∧
      argument.ClaimReliesOnStep .fluctuationDissipationRelation .defineWorkVariance := by
  decide

end PhysicsLogic.Papers.Jarzynski1997
