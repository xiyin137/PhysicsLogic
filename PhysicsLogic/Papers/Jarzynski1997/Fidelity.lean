import PhysicsLogic.Papers.Jarzynski1997.Coverage
import PhysicsLogic.Papers.Jarzynski1997.TransportControls
import PhysicsLogic.Papers.Jarzynski1997.HamiltonianControls
import PhysicsLogic.Papers.Jarzynski1997.ReservoirControls
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Jarzynski 1997

All source claims and routes preserve equation (3)'s actual trajectory work,
isolated and full-reservoir Hamiltonian transport, the distinct physical and
direct weak-coupling reductions, quasistatic comparison, sudden switching,
Jensen and Gaussian consequences, thermostat alternatives, and finite-sample
limitations. Concrete ensembles and reservoir readouts block false upgrades.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Jarzynski1997

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels
open TrajectoryWorkFormulaReadout
open FiniteSamplingControls
open PhysicsLogic.Framework.FiniteDrivenWork.Countermodels
open PhysicsLogic.Framework.NonequilibriumWorkIdentityContext.Countermodels
  (unnormalizedWorkIdentityModel
    scalar_identity_and_mean_bound_do_not_supply_normalized_work_ensemble)

universe uConfiguration uProtocol uRealization

def isolatedPointwiseCancellationDependencySteps : List StepId :=
  [.derivePointwiseBoltzmannCancellation,
    .stateIsolatedCanonicalDensityEquation,
    .identifyIsolatedWorkWithEnergyChange, .invokeLiouvilleConservation]

def isolatedPartitionRatioDependencySteps : List StepId :=
  [.deriveIsolatedPartitionRatio, .stateExponentialAveragePhaseIntegral,
    .derivePointwiseBoltzmannCancellation,
    .stateIsolatedCanonicalDensityEquation,
    .identifyIsolatedWorkWithEnergyChange, .invokeLiouvilleConservation,
    .statePhaseSpaceIntegralCongruence, .statePhaseSpaceIntegralScaling,
    .identifyFinalBoltzmannIntegral, .defineSystemPartitionRatio]

def isolatedEqualityDependencySteps : List StepId :=
  [.concludeIsolatedEquality, .deriveIsolatedPartitionRatio,
    .stateExponentialAveragePhaseIntegral,
    .derivePointwiseBoltzmannCancellation,
    .stateIsolatedCanonicalDensityEquation,
    .identifyIsolatedWorkWithEnergyChange, .invokeLiouvilleConservation,
    .statePhaseSpaceIntegralCongruence, .statePhaseSpaceIntegralScaling,
    .identifyFinalBoltzmannIntegral, .defineSystemPartitionRatio,
    .stateIsolatedFreeEnergyRelation]

def isolatedLogEqualityDependencySteps : List StepId :=
  [.deriveIsolatedLogEquality, .statePositiveInverseTemperature,
    .concludeIsolatedEquality, .deriveIsolatedPartitionRatio,
    .stateExponentialAveragePhaseIntegral,
    .derivePointwiseBoltzmannCancellation,
    .stateIsolatedCanonicalDensityEquation,
    .identifyIsolatedWorkWithEnergyChange, .invokeLiouvilleConservation,
    .statePhaseSpaceIntegralCongruence, .statePhaseSpaceIntegralScaling,
    .identifyFinalBoltzmannIntegral, .defineSystemPartitionRatio,
    .stateIsolatedFreeEnergyRelation]

def reservoirPointwiseCancellationDependencySteps : List StepId :=
  [.deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation]

def reservoirPartitionRatioDependencySteps : List StepId :=
  [.deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio]

def reservoirEndpointInvariantDependencySteps : List StepId :=
  [.deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .identifyReservoirFinalBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence, .defineFullPartitionRatio]

def centralWeakReservoirLawDependencySteps : List StepId :=
  [.deriveCentralWeakReservoirLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant]

def directReductionLawDependencySteps : List StepId :=
  [.deriveDirectReductionLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .stateWeakCouplingReduction, .stateEndpointPartitionRelation]

def selectedReservoirEqualityDependencySteps : List StepId :=
  [.deriveSelectedReservoirEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateSelectedReservoirConditions]

def quasistaticComparisonEqualityDependencySteps : List StepId :=
  [.deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant]

def pathRateIndependenceDependencySteps : List StepId :=
  [.derivePathRateIndependence, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .identifySameFullEndpointSetup]

def slowEqualityDependencySteps : List StepId :=
  [.deriveSlowEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateSlowConditions]

def thermodynamicIntegrationIdentityDependencySteps : List StepId :=
  [.deriveThermodynamicIntegrationIdentity, .deriveSlowEquality,
    .deriveCentralWeakReservoirLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateSlowConditions, .takeQuasistaticLimit,
    .stateQuasistaticWorkFormula, .stateSlowAverageCongruence,
    .stateSlowAverageConstant]

def suddenEqualityDependencySteps : List StepId :=
  [.deriveSuddenEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateSuddenConditions]

def freeEnergyPerturbationIdentityDependencySteps : List StepId :=
  [.deriveFreeEnergyPerturbationIdentity, .deriveSuddenEquality,
    .deriveCentralWeakReservoirLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateSuddenConditions, .takeInstantaneousLimit,
    .excludeHardWallException, .stateSuddenWorkFormula,
    .stateSuddenAverageCongruence]

def consequenceEqualityDependencySteps : List StepId :=
  [.deriveConsequenceEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateConsequenceConditions]

def meanWorkBoundDependencySteps : List StepId :=
  [.deriveMeanWorkBound, .deriveConsequenceEquality,
    .deriveCentralWeakReservoirLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateConsequenceConditions, .defineMeanWork,
    .invokeExponentialJensenBound]

def nonnegativeDissipationDependencySteps : List StepId :=
  [.deriveNonnegativeDissipation, .deriveMeanWorkBound,
    .deriveConsequenceEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateConsequenceConditions, .defineMeanWork,
    .invokeExponentialJensenBound]

def fluctuationDissipationRelationDependencySteps : List StepId :=
  [.deriveFluctuationDissipationRelation, .deriveConsequenceEquality,
    .deriveCentralWeakReservoirLaw, .deriveFullPartitionRatio,
    .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiateConsequenceConditions, .defineMeanWork,
    .defineWorkVariance, .assumeGaussianDistribution, .invokeCumulantExpansion,
    .stateGaussianCalculation]

def noseHooverEqualityDependencySteps : List StepId :=
  [.concludeNoseHooverEquality, .stateNoseHooverDynamics,
    .prepareNoseHooverEnsemble, .deriveNoseHooverDensityEvolution,
    .deriveNoseHooverWorkEquation, .stateNoseHooverCalculation]

def metropolisEqualityDependencySteps : List StepId :=
  [.concludeMetropolisEquality, .stateMetropolisDynamics,
    .prepareMetropolisEnsemble, .defineMetropolisWorkSum,
    .stateMetropolisCalculation]

def practicalEqualityDependencySteps : List StepId :=
  [.derivePracticalEquality, .deriveCentralWeakReservoirLaw,
    .deriveFullPartitionRatio, .stateReservoirExponentialAveragePhaseIntegral,
    .deriveReservoirPointwiseBoltzmannCancellation,
    .stateReservoirCanonicalDensityEquation, .stateReservoirWorkEnergyEquation,
    .stateReservoirLiouvilleTransportEquation,
    .stateReservoirIntegralCongruence, .stateReservoirIntegralScaling,
    .identifyReservoirFinalBoltzmannIntegral, .defineFullPartitionRatio,
    .deriveFullPartitionRatioEndpointInvariant,
    .identifyReservoirInitialBoltzmannIntegral,
    .stateFullEndpointBoltzmannIntegralCongruence,
    .deriveQuasistaticComparisonEquality, .stateQuasistaticReferences,
    .stateReferenceAverageCongruence, .stateReferenceAverageConstant,
    .instantiatePracticalConditions]

def rareEventDominanceDependencySteps : List StepId :=
  [.inferRareEventDominance, .stateLargeFluctuationCondition,
    .stateLargeFluctuationBridge]

def budgetLimitedSamplingDependencySteps : List StepId :=
  [.concludeBudgetLimitedSampling, .specifyPracticalSamplingDomain,
    .inferRareEventDominance,
    .stateLargeFluctuationCondition, .stateLargeFluctuationBridge,
    .stateSamplingRiskAssessment]

def exponentialSampleMeanConsistencyDependencySteps : List StepId :=
  [.deriveExponentialSampleMeanConsistency, .specifyComputationalSamplingDomain,
    .stateSamplingConsistencyCalculation]

def freeEnergySamplingConsistencyDependencySteps : List StepId :=
  [.deriveFreeEnergySamplingConsistency, .concludeMetropolisEquality,
    .stateMetropolisDynamics, .prepareMetropolisEnsemble,
    .defineMetropolisWorkSum, .stateMetropolisCalculation,
    .specifyComputationalSamplingDomain, .deriveExponentialSampleMeanConsistency,
    .stateSamplingConsistencyCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .switchingSetup, expectedSteps := [.specifySwitchingSetup] },
   { claim := .inverseTemperature, expectedSteps := [.statePositiveInverseTemperature] },
   { claim := .workDefinition, expectedSteps := [.defineTrajectoryWork] },
   { claim := .isolatedPreparation, expectedSteps := [.prepareIsolatedCanonicalEnsemble] },
   { claim := .isolatedCanonicalDensity, expectedSteps := [.stateIsolatedCanonicalDensityEquation] },
   { claim := .isolatedDynamics, expectedSteps := [.imposeIsolatedHamiltonianDynamics] },
   { claim := .isolatedWorkEnergy, expectedSteps := [.identifyIsolatedWorkWithEnergyChange] },
   { claim := .isolatedLiouville, expectedSteps := [.invokeLiouvilleConservation] },
   { claim := .isolatedAverageIntegral, expectedSteps := [.stateExponentialAveragePhaseIntegral] },
   { claim := .isolatedPointwiseCancellation, expectedSteps := isolatedPointwiseCancellationDependencySteps },
   { claim := .integralCongruence, expectedSteps := [.statePhaseSpaceIntegralCongruence] },
   { claim := .integralScaling, expectedSteps := [.statePhaseSpaceIntegralScaling] },
   { claim := .finalBoltzmannIntegral, expectedSteps := [.identifyFinalBoltzmannIntegral] },
   { claim := .partitionRatioDefinition, expectedSteps := [.defineSystemPartitionRatio] },
   { claim := .isolatedPartitionRatio, expectedSteps := isolatedPartitionRatioDependencySteps },
   { claim := .isolatedFreeEnergyRelation, expectedSteps := [.stateIsolatedFreeEnergyRelation] },
   { claim := .isolatedEquality, expectedSteps := isolatedEqualityDependencySteps },
   { claim := .isolatedLogEquality, expectedSteps := isolatedLogEqualityDependencySteps },
   { claim := .reservoirCanonicalDensity, expectedSteps := [.stateReservoirCanonicalDensityEquation] },
   { claim := .reservoirWorkEnergy, expectedSteps := [.stateReservoirWorkEnergyEquation] },
   { claim := .reservoirLiouville, expectedSteps := [.stateReservoirLiouvilleTransportEquation] },
   { claim := .reservoirAverageIntegral, expectedSteps := [.stateReservoirExponentialAveragePhaseIntegral] },
   { claim := .reservoirPointwiseCancellation, expectedSteps := reservoirPointwiseCancellationDependencySteps },
   { claim := .reservoirIntegralCongruence, expectedSteps := [.stateReservoirIntegralCongruence] },
   { claim := .reservoirIntegralScaling, expectedSteps := [.stateReservoirIntegralScaling] },
   { claim := .reservoirInitialIntegral, expectedSteps := [.identifyReservoirInitialBoltzmannIntegral] },
   { claim := .reservoirFinalIntegral, expectedSteps := [.identifyReservoirFinalBoltzmannIntegral] },
   { claim := .reservoirEndpointIntegralCongruence, expectedSteps := [.stateFullEndpointBoltzmannIntegralCongruence] },
   { claim := .reservoirRatioDefinition, expectedSteps := [.defineFullPartitionRatio] },
   { claim := .reservoirPartitionRatio, expectedSteps := reservoirPartitionRatioDependencySteps },
   { claim := .reservoirEndpointInvariant, expectedSteps := reservoirEndpointInvariantDependencySteps },
   { claim := .quasistaticReferences, expectedSteps := [.stateQuasistaticReferences] },
   { claim := .referenceAverageCongruence, expectedSteps := [.stateReferenceAverageCongruence] },
   { claim := .referenceAverageConstant, expectedSteps := [.stateReferenceAverageConstant] },
   { claim := .weakCouplingReduction, expectedSteps := [.stateWeakCouplingReduction] },
   { claim := .endpointPartitionRelation, expectedSteps := [.stateEndpointPartitionRelation] },
   { claim := .centralWeakReservoirLaw, expectedSteps := centralWeakReservoirLawDependencySteps },
   { claim := .directReductionLaw, expectedSteps := directReductionLawDependencySteps },
   { claim := .selectedReservoirConditions, expectedSteps := [.instantiateSelectedReservoirConditions] },
   { claim := .selectedReservoirEquality, expectedSteps := selectedReservoirEqualityDependencySteps },
   { claim := .quasistaticComparisonEquality, expectedSteps := quasistaticComparisonEqualityDependencySteps },
   { claim := .sameFullEndpointSetup, expectedSteps := [.identifySameFullEndpointSetup] },
   { claim := .pathRateIndependence, expectedSteps := pathRateIndependenceDependencySteps },
   { claim := .slowConditions, expectedSteps := [.instantiateSlowConditions] },
   { claim := .slowEquality, expectedSteps := slowEqualityDependencySteps },
   { claim := .slowRegime, expectedSteps := [.takeQuasistaticLimit] },
   { claim := .slowWorkFormula, expectedSteps := [.stateQuasistaticWorkFormula] },
   { claim := .slowAverageCongruence, expectedSteps := [.stateSlowAverageCongruence] },
   { claim := .slowAverageConstant, expectedSteps := [.stateSlowAverageConstant] },
   { claim := .thermodynamicIntegrationIdentity, expectedSteps := thermodynamicIntegrationIdentityDependencySteps },
   { claim := .suddenConditions, expectedSteps := [.instantiateSuddenConditions] },
   { claim := .suddenEquality, expectedSteps := suddenEqualityDependencySteps },
   { claim := .suddenRegime, expectedSteps := [.takeInstantaneousLimit] },
   { claim := .hardWallScope, expectedSteps := [.excludeHardWallException] },
   { claim := .suddenWorkFormula, expectedSteps := [.stateSuddenWorkFormula] },
   { claim := .suddenAverageCongruence, expectedSteps := [.stateSuddenAverageCongruence] },
   { claim := .freeEnergyPerturbationIdentity, expectedSteps := freeEnergyPerturbationIdentityDependencySteps },
   { claim := .consequenceConditions, expectedSteps := [.instantiateConsequenceConditions] },
   { claim := .consequenceEquality, expectedSteps := consequenceEqualityDependencySteps },
   { claim := .meanWorkDefinition, expectedSteps := [.defineMeanWork] },
   { claim := .workVarianceDefinition, expectedSteps := [.defineWorkVariance] },
   { claim := .jensenBound, expectedSteps := [.invokeExponentialJensenBound] },
   { claim := .meanWorkBound, expectedSteps := meanWorkBoundDependencySteps },
   { claim := .nonnegativeDissipation, expectedSteps := nonnegativeDissipationDependencySteps },
   { claim := .gaussianDistribution, expectedSteps := [.assumeGaussianDistribution] },
   { claim := .cumulantExpansion, expectedSteps := [.invokeCumulantExpansion] },
   { claim := .gaussianCalculation, expectedSteps := [.stateGaussianCalculation] },
   { claim := .fluctuationDissipationRelation, expectedSteps := fluctuationDissipationRelationDependencySteps },
   { claim := .noseHooverEquations, expectedSteps := [.stateNoseHooverDynamics] },
   { claim := .noseHooverPreparation, expectedSteps := [.prepareNoseHooverEnsemble] },
   { claim := .noseHooverDensityEquation, expectedSteps := [.deriveNoseHooverDensityEvolution] },
   { claim := .noseHooverWorkEquation, expectedSteps := [.deriveNoseHooverWorkEquation] },
   { claim := .noseHooverCalculation, expectedSteps := [.stateNoseHooverCalculation] },
   { claim := .noseHooverEquality, expectedSteps := noseHooverEqualityDependencySteps },
   { claim := .metropolisEquations, expectedSteps := [.stateMetropolisDynamics] },
   { claim := .metropolisPreparation, expectedSteps := [.prepareMetropolisEnsemble] },
   { claim := .metropolisWorkDefinition, expectedSteps := [.defineMetropolisWorkSum] },
   { claim := .metropolisCalculationOutput, expectedSteps := [.stateMetropolisCalculation] },
   { claim := .metropolisEquality, expectedSteps := metropolisEqualityDependencySteps },
   { claim := .practicalConditions, expectedSteps := [.instantiatePracticalConditions] },
   { claim := .practicalEquality, expectedSteps := practicalEqualityDependencySteps },
   { claim := .practicalSamplingDomain, expectedSteps := [.specifyPracticalSamplingDomain] },
   { claim := .largeFluctuationCondition, expectedSteps := [.stateLargeFluctuationCondition] },
   { claim := .largeFluctuationBridge, expectedSteps := [.stateLargeFluctuationBridge] },
   { claim := .rareEventDominance, expectedSteps := rareEventDominanceDependencySteps },
   { claim := .samplingRiskAssessment, expectedSteps := [.stateSamplingRiskAssessment] },
   { claim := .budgetLimitedSampling, expectedSteps := budgetLimitedSamplingDependencySteps },
   { claim := .computationalSamplingDomain, expectedSteps := [.specifyComputationalSamplingDomain] },
   { claim := .samplingConsistencyCalculation, expectedSteps := [.stateSamplingConsistencyCalculation] },
   { claim := .exponentialSampleMeanConsistency,
     expectedSteps := exponentialSampleMeanConsistencyDependencySteps },
   { claim := .freeEnergySamplingConsistency,
     expectedSteps := freeEnergySamplingConsistencyDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .switchingSetup,
     expectedStatuses := [.definition] },
   { claim := .inverseTemperature,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .workDefinition,
     expectedStatuses := [.definition] },
   { claim := .isolatedPreparation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .isolatedCanonicalDensity,
     expectedStatuses := [.definition] },
   { claim := .isolatedDynamics,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .isolatedWorkEnergy,
     expectedStatuses := [.paperDerivation] },
   { claim := .isolatedLiouville,
     expectedStatuses := [.importedResult] },
   { claim := .isolatedAverageIntegral,
     expectedStatuses := [.definition] },
   { claim := .isolatedPointwiseCancellation,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .integralCongruence,
     expectedStatuses := [.importedResult] },
   { claim := .integralScaling,
     expectedStatuses := [.importedResult] },
   { claim := .finalBoltzmannIntegral,
     expectedStatuses := [.definition] },
   { claim := .partitionRatioDefinition,
     expectedStatuses := [.definition] },
   { claim := .isolatedPartitionRatio,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .isolatedFreeEnergyRelation,
     expectedStatuses := [.importedResult] },
   { claim := .isolatedEquality,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .isolatedLogEquality,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition,
                           .importedResult] },
   { claim := .reservoirCanonicalDensity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .reservoirWorkEnergy,
     expectedStatuses := [.paperDerivation] },
   { claim := .reservoirLiouville,
     expectedStatuses := [.importedResult] },
   { claim := .reservoirAverageIntegral,
     expectedStatuses := [.definition] },
   { claim := .reservoirPointwiseCancellation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult] },
   { claim := .reservoirIntegralCongruence,
     expectedStatuses := [.importedResult] },
   { claim := .reservoirIntegralScaling,
     expectedStatuses := [.importedResult] },
   { claim := .reservoirInitialIntegral,
     expectedStatuses := [.definition] },
   { claim := .reservoirFinalIntegral,
     expectedStatuses := [.definition] },
   { claim := .reservoirEndpointIntegralCongruence,
     expectedStatuses := [.importedResult] },
   { claim := .reservoirRatioDefinition,
     expectedStatuses := [.definition] },
   { claim := .reservoirPartitionRatio,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .importedResult] },
   { claim := .reservoirEndpointInvariant,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .quasistaticReferences,
     expectedStatuses := [.controlledApproximation] },
   { claim := .referenceAverageCongruence,
     expectedStatuses := [.definition] },
   { claim := .referenceAverageConstant,
     expectedStatuses := [.definition] },
   { claim := .weakCouplingReduction,
     expectedStatuses := [.controlledApproximation] },
   { claim := .endpointPartitionRelation,
     expectedStatuses := [.importedResult] },
   { claim := .centralWeakReservoirLaw,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .importedResult, .controlledApproximation] },
   { claim := .directReductionLaw,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .importedResult, .controlledApproximation] },
   { claim := .selectedReservoirConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .selectedReservoirEquality,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .quasistaticComparisonEquality,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .definition] },
   { claim := .sameFullEndpointSetup,
     expectedStatuses := [.definition] },
   { claim := .pathRateIndependence,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .importedResult] },
   { claim := .slowConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .slowEquality,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .slowRegime,
     expectedStatuses := [.controlledApproximation] },
   { claim := .slowWorkFormula,
     expectedStatuses := [.importedResult] },
   { claim := .slowAverageCongruence,
     expectedStatuses := [.definition] },
   { claim := .slowAverageConstant,
     expectedStatuses := [.definition] },
   { claim := .thermodynamicIntegrationIdentity,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .suddenConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .suddenEquality,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .suddenRegime,
     expectedStatuses := [.controlledApproximation] },
   { claim := .hardWallScope,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .suddenWorkFormula,
     expectedStatuses := [.importedResult] },
   { claim := .suddenAverageCongruence,
     expectedStatuses := [.definition] },
   { claim := .freeEnergyPerturbationIdentity,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .consequenceConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .consequenceEquality,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .meanWorkDefinition,
     expectedStatuses := [.definition] },
   { claim := .workVarianceDefinition,
     expectedStatuses := [.definition] },
   { claim := .jensenBound,
     expectedStatuses := [.importedResult] },
   { claim := .meanWorkBound,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .nonnegativeDissipation,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .gaussianDistribution,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .cumulantExpansion,
     expectedStatuses := [.importedResult] },
   { claim := .gaussianCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .fluctuationDissipationRelation,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation, .deferredCalculation] },
   { claim := .noseHooverEquations,
     expectedStatuses := [.definition] },
   { claim := .noseHooverPreparation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .noseHooverDensityEquation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .noseHooverWorkEquation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .noseHooverCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .noseHooverEquality,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .metropolisEquations,
     expectedStatuses := [.definition] },
   { claim := .metropolisPreparation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .metropolisWorkDefinition,
     expectedStatuses := [.definition] },
   { claim := .metropolisCalculationOutput,
     expectedStatuses := [.deferredCalculation] },
   { claim := .metropolisEquality,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .practicalConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .practicalEquality,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition,
                           .physicalPrinciple, .importedResult,
                           .controlledApproximation] },
   { claim := .largeFluctuationCondition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .practicalSamplingDomain,
     expectedStatuses := [.definition] },
   { claim := .largeFluctuationBridge,
     expectedStatuses := [.authorExpectation] },
   { claim := .rareEventDominance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .authorExpectation] },
   { claim := .samplingRiskAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .budgetLimitedSampling,
     expectedStatuses := [.paperDerivation, .definition,
                           .physicalPrinciple, .authorExpectation] },
   { claim := .computationalSamplingDomain,
     expectedStatuses := [.definition] },
   { claim := .samplingConsistencyCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .exponentialSampleMeanConsistency,
     expectedStatuses := [.logicalRule, .definition, .importedResult] },
   { claim := .freeEnergySamplingConsistency,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
                           .deferredCalculation, .logicalRule, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .isolatedHamiltonian,
     expectedRoutes := [] },
   { route := .fullReservoirPartitionRatio,
     expectedRoutes := [] },
   { route := .physicalReservoir,
     expectedRoutes := [.fullReservoirPartitionRatio] },
   { route := .directWeakCouplingReduction,
     expectedRoutes := [.fullReservoirPartitionRatio] },
   { route := .quasistaticLimit,
     expectedRoutes := [.physicalReservoir] },
   { route := .suddenLimit,
     expectedRoutes := [.physicalReservoir] },
   { route := .ensembleConsequences,
     expectedRoutes := [.physicalReservoir] },
   { route := .thermostatExtensions,
     expectedRoutes := [] },
   { route := .practicalScope,
     expectedRoutes := [.physicalReservoir] },
   { route := .finiteSamplingConsistency,
     expectedRoutes := [.thermostatExtensions] }]

inductive BoundaryId where
  | namedTrajectoryWorkNotEquationThree
  | formalCanonicalDensityNotPositivePartition
  | formalCanonicalDensityNotNormalizedEnsemble
  | formalCanonicalDensityNotPositiveDensity
  | formalPartitionIntegralNotPositivePartition
  | positivePartitionDensityNotNormalization
  | formalPartitionRatioNotPositiveInitial
  | formalPartitionRatioNotPositiveFinal
  | formalPartitionRatioNotPositiveRatio
  | positiveInitialPartitionNotPositiveFinal
  | systemEndpointsNotFullEndpointData
  | fullPartitionIdentityNotRateIndependence
  | fullPartitionIdentityNotWeakReservoirLaw
  | invariantFullRatioNotFreeEnergyWithoutComparison
  | ensembleIdentityNotPathwiseReversibleWork
  | ensembleIdentityNotNonnegativeWorkOnEveryPath
  | canonicalLiouvilleNotPointwiseWorkCancellation
  | endpointDensityNotHamiltonianTrajectoryBackMap
  | invertibleProbabilityTransportNotLiouville
  | endpointWorkNotHamiltonianMotion
  | initialEnergyMatchNotControlFamily
  | weakInteractionNotLargeCanonicalReservoir
  | largeReservoirNotCanonicalSystemSampling
  | gaussianCumulantNotIdentifiedFreeEnergy
  | jensenBoundNotUnrelatedMeanWorkLabel
  | scalarWorkIdentityNotNormalizedEnsemble
  | finiteCanonicalWorkNotTerminalEquilibration
  | thermalWorkNotHeatInclusiveEnergyChange
  | exactIdentityNotAffordableSampling
  | rareDominanceNotAllFiniteFailure
  | budgetObstructionNotAsymptoticFailure
  | confidenceNotUniversalSampleAccuracy
  | correctDatasetNotStatisticalReliability
  | canonicalMarginalsNotConsistency
  | largeVarianceNotLowTail
  | emptyCountNotExperiment
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .initialEnergyMatchNotControlFamily =>
      PaperFidelity.Separates ReservoirCountermodels.InitialEnergyMatch
        (ReservoirCountermodels.initialOnly.DescribesHamiltonian HamiltonianCountermodels.linearHamiltonian)
  | .endpointWorkNotHamiltonianMotion =>
      PaperFidelity.Separates HamiltonianCountermodels.EndpointWorkConsistent
        HamiltonianCountermodels.frozen.RealizesSwitching
  | .invertibleProbabilityTransportNotLiouville =>
      PaperFidelity.Separates
        (TransportCountermodels.model.ProbabilityDensityAt ∧
          MeasureTheory.IsProbabilityMeasure TransportCountermodels.model.finalLaw)
        TransportCountermodels.model.LiouvilleAt
  | .namedTrajectoryWorkNotEquationThree =>
      PaperFidelity.Separates
        (NamedTrajectoryWorkDefinitionAt wrongNamedTrajectoryWorkFormula ∧
          wrongNamedTrajectoryWorkFormula.FormulaDomainAt)
        wrongNamedTrajectoryWorkFormula.EquationThreeAt
  | .formalCanonicalDensityNotPositivePartition =>
      PaperFidelity.Separates
        (HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity)
        (HasPositiveCanonicalPartition zeroPartitionFormalCanonicalDensity)
  | .formalCanonicalDensityNotNormalizedEnsemble =>
      PaperFidelity.Separates
        (HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity)
        (HasNormalizedCanonicalDensity zeroPartitionFormalCanonicalDensity)
  | .formalCanonicalDensityNotPositiveDensity =>
      PaperFidelity.Separates
        (HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity)
        (HasPositiveCanonicalDensity zeroPartitionFormalCanonicalDensity)
  | .formalPartitionIntegralNotPositivePartition =>
      PaperFidelity.Separates
        (HasFormalPartitionIntegral zeroPartitionFormalCanonicalDensity)
        (HasPositiveCanonicalPartition zeroPartitionFormalCanonicalDensity)
  | .positivePartitionDensityNotNormalization =>
      PaperFidelity.Separates
        (HasPositiveCanonicalPartition
            positivePartitionWithoutNormalizedDensity ∧
          HasFormalCanonicalDensity positivePartitionWithoutNormalizedDensity)
        (HasNormalizedCanonicalDensity positivePartitionWithoutNormalizedDensity)
  | .formalPartitionRatioNotPositiveInitial =>
      PaperFidelity.Separates
        (HasFormalPartitionRatio formalRatioWithZeroInitialPartition)
        (HasPositiveInitialPartition formalRatioWithZeroInitialPartition)
  | .formalPartitionRatioNotPositiveFinal =>
      PaperFidelity.Separates
        (HasFormalPartitionRatio formalRatioWithZeroFinalPartition)
        (HasPositiveFinalPartition formalRatioWithZeroFinalPartition)
  | .formalPartitionRatioNotPositiveRatio =>
      PaperFidelity.Separates
        (HasFormalPartitionRatio formalRatioWithZeroInitialPartition)
        (HasPositivePartitionRatio formalRatioWithZeroInitialPartition)
  | .positiveInitialPartitionNotPositiveFinal =>
      PaperFidelity.Separates
        (HasFormalPartitionRatio formalRatioWithZeroFinalPartition ∧
          HasPositiveInitialPartition formalRatioWithZeroFinalPartition)
        (HasPositiveFinalPartition formalRatioWithZeroFinalPartition)
  | .systemEndpointsNotFullEndpointData =>
      PaperFidelity.Separates
        (commonInitialConfiguration .fast = commonInitialConfiguration .slow ∧
          commonFinalConfiguration .fast = commonFinalConfiguration .slow)
        (protocolDependentFullPartitionRatio .fast =
          protocolDependentFullPartitionRatio .slow)
  | .fullPartitionIdentityNotRateIndependence =>
      PaperFidelity.Separates
        (∀ protocol,
          protocolDependentExponentialAverage protocol =
            protocolDependentFullPartitionRatio protocol)
        (protocolDependentExponentialAverage .fast =
          protocolDependentExponentialAverage .slow)
  | .fullPartitionIdentityNotWeakReservoirLaw =>
      PaperFidelity.Separates
        (∀ protocol,
          protocolDependentExponentialAverage protocol =
            protocolDependentFullPartitionRatio protocol)
        (∀ protocol,
          protocolDependentExponentialAverage protocol =
            Real.exp (-(1 : Real) * zeroFreeEnergyDifference protocol))
  | .invariantFullRatioNotFreeEnergyWithoutComparison =>
      PaperFidelity.Separates
        ((∀ protocol,
          endpointInvariantExponentialAverage protocol =
            endpointInvariantFullPartitionRatio protocol) ∧
          (∀ first second,
            endpointInvariantFullPartitionRatio first =
              endpointInvariantFullPartitionRatio second))
        (∀ protocol,
          endpointInvariantExponentialAverage protocol =
            Real.exp (-(1 : Real) * zeroFreeEnergyDifference protocol))
  | .ensembleIdentityNotPathwiseReversibleWork =>
      PaperFidelity.Separates
        (weightedTwoPointAverage
          (fun realization => Real.exp (-fluctuatingWork realization)) =
            Real.exp (0 : Real))
        (∀ realization, fluctuatingWork realization = 0)
  | .ensembleIdentityNotNonnegativeWorkOnEveryPath =>
      PaperFidelity.Separates
        (weightedTwoPointAverage
          (fun realization => Real.exp (-fluctuatingWork realization)) =
            Real.exp (0 : Real))
        (∀ realization, 0 ≤ fluctuatingWork realization)
  | .canonicalLiouvilleNotPointwiseWorkCancellation =>
      PaperFidelity.Separates
        ((∀ _ : Unit,
            (1 : Real) =
              (1 : Real)⁻¹ * Real.exp (-(1 : Real) * 0)) ∧
          (∀ _ : Unit, (1 : Real) = 1))
        (∀ _ : Unit,
          (1 : Real) * Real.exp (-(1 : Real) * 1) =
            (1 : Real)⁻¹ * Real.exp (-(1 : Real) * 0))
  | .endpointDensityNotHamiltonianTrajectoryBackMap =>
      PaperFidelity.Separates
        (HasEndpointPhaseDensityEquality equalDensityWithoutSelectedBackMap)
        (HasSelectedHamiltonianTrajectoryBackMap
          equalDensityWithoutSelectedBackMap)
  | .weakInteractionNotLargeCanonicalReservoir =>
      PaperFidelity.Separates
        (HasSufficientlyWeakInteraction weakButUndersizedNoncanonicalReservoir)
        (HasLargeReservoirCanonicalSampling
          weakButUndersizedNoncanonicalReservoir)
  | .largeReservoirNotCanonicalSystemSampling =>
      PaperFidelity.Separates
        (HasLargeReservoir largeButNoncanonicalReservoir)
        (HasCanonicalSystemSampling largeButNoncanonicalReservoir)
  | .gaussianCumulantNotIdentifiedFreeEnergy =>
      PaperFidelity.Separates
        ((1 : Real) =
          Real.exp
            (-(1 : Real) * ((0 : Real) - (1 : Real) * 0 / 2)))
        ((1 : Real) = Real.exp (-(1 : Real) * (1 : Real)))
  | .jensenBoundNotUnrelatedMeanWorkLabel =>
      PaperFidelity.Separates
        ((1 : Real) = Real.exp (-(1 : Real) * 0) ∧
          Real.exp (-(1 : Real) * 0) ≤ (1 : Real))
        ((0 : Real) ≤ -1)
  | .scalarWorkIdentityNotNormalizedEnsemble =>
      PaperFidelity.Separates
        (unnormalizedWorkIdentityModel.ExponentialWorkIdentity ∧
          unnormalizedWorkIdentityModel.MeanWorkDefinition ∧
            unnormalizedWorkIdentityModel.MeanWorkBound)
        unnormalizedWorkIdentityModel.NormalizedExponentialWorkEnsembleAt
  | .finiteCanonicalWorkNotTerminalEquilibration =>
      PaperFidelity.Separates pureQuench.NonvacuousFiniteReverseWorkAt
        (pureQuench.terminalProbability = (pureQuench.canonicalAt 1).probability)
  | .thermalWorkNotHeatInclusiveEnergyChange =>
      PaperFidelity.Separates
        (pureHeat.NonvacuousFiniteReverseWorkAt ∧ 0 < pureHeat.pathWeight heatPath ∧
          pureHeat.work heatPath = 0 ∧ pureHeat.heat heatPath = Real.log 2)
        (pureHeat.work heatPath = pureHeat.energy 1 (heatPath 1) - pureHeat.energy 0 (heatPath 0))
  | .exactIdentityNotAffordableSampling =>
      PaperFidelity.Separates
        (RareQuench.plan.SamplingDomain 1 RareQuench.work ∧
          FiniteWorkSamplingPlan.referenceMean (ensemble := RareQuench.ensemble) 1 RareQuench.work =
            Real.exp (-1 * RareQuench.freeEnergy))
        (RareQuench.plan.ReliableAtCount 1 RareQuench.work RareQuench.plan.maxAffordableSamples)
  | .rareDominanceNotAllFiniteFailure =>
      PaperFidelity.Separates
        (RareQuench.plan.SamplingDomain 1 RareQuench.work ∧
          RareQuench.plan.RareLowWorkDominance 1 RareQuench.work)
        (∀ count, 0 < count -> ¬RareQuench.plan.ReliableAtCount 1 RareQuench.work count)
  | .budgetObstructionNotAsymptoticFailure =>
      PaperFidelity.Separates
        (RareQuench.plan.SamplingDomain 1 RareQuench.work ∧
          RareQuench.plan.NoAffordableReliableCount 1 RareQuench.work)
        (¬RareQuench.plan.FreeEnergyConsistent 1 RareQuench.freeEnergy RareQuench.work)
  | .confidenceNotUniversalSampleAccuracy =>
      PaperFidelity.Separates
        (∃ count, RareQuench.plan.ReliableAtCount 1 RareQuench.work count)
        (∀ count, RareQuench.plan.ReliableAtCount 1 RareQuench.work count ->
          ∀ sample, 0 < RareQuench.plan.sampleLaw count {sample} ->
            |FiniteWorkSamplingPlan.exponentialMean 1 RareQuench.work sample -
              FiniteWorkSamplingPlan.referenceMean (ensemble := RareQuench.ensemble) 1 RareQuench.work| ≤
              RareQuench.plan.relativeTolerance *
                FiniteWorkSamplingPlan.referenceMean (ensemble := RareQuench.ensemble) 1 RareQuench.work)
  | .correctDatasetNotStatisticalReliability =>
      PaperFidelity.Separates
        (FiniteWorkSamplingPlan.freeEnergyEstimate 1 RareQuench.work RareQuench.oneRareSample =
          RareQuench.freeEnergy)
        (RareQuench.plan.ReliableAtCount 1 RareQuench.work 100)
  | .canonicalMarginalsNotConsistency =>
      PaperFidelity.Separates
        (RareQuench.correlatedPlan.SamplingDomain 1 RareQuench.work ∧
          (∀ count (index : Fin count),
            (RareQuench.correlatedPlan.sampleLaw count).map (fun sample => sample index) = RareQuench.law) ∧
          FiniteWorkSamplingPlan.referenceMean (ensemble := RareQuench.ensemble) 1 RareQuench.work =
            Real.exp (-1 * RareQuench.freeEnergy))
        (RareQuench.correlatedPlan.ExponentialMeanConsistent 1 RareQuench.work)
  | .largeVarianceNotLowTail =>
      PaperFidelity.Separates
        (RareQuench.plan.LargeWorkFluctuations 1 RareQuench.raisedWork)
        (∃ candidate : FiniteWorkSamplingPlan RareQuench.ensemble,
          candidate.RareLowWorkDominance 1 RareQuench.raisedWork)
  | .emptyCountNotExperiment =>
      PaperFidelity.Separates (RareQuench.plan.SamplingDomain 1 RareQuench.work)
        (RareQuench.plan.ReliableAtCount 1 RareQuench.work 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 800000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | initialEnergyMatchNotControlFamily =>
      exact ReservoirCountermodels.initial_energy_matching_does_not_supply_a_control_family
  | endpointWorkNotHamiltonianMotion =>
      exact HamiltonianCountermodels.correct_endpoint_work_does_not_establish_hamilton_equations
  | invertibleProbabilityTransportNotLiouville =>
      obtain ⟨density, probability, notLiouville⟩ :=
        TransportCountermodels.invertible_probability_transport_does_not_supply_liouville_density_conservation
      exact ⟨⟨density, probability⟩, notLiouville⟩
  | namedTrajectoryWorkNotEquationThree =>
      have witness :=
        named_trajectory_work_definition_does_not_supply_equation_three
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | formalCanonicalDensityNotPositivePartition =>
      exact formal_canonical_density_does_not_supply_positive_partition
  | formalCanonicalDensityNotNormalizedEnsemble =>
      exact formal_canonical_density_does_not_supply_normalized_ensemble
  | formalCanonicalDensityNotPositiveDensity =>
      exact formal_canonical_density_does_not_supply_positive_density
  | formalPartitionIntegralNotPositivePartition =>
      exact formal_partition_integral_does_not_supply_positive_partition
  | positivePartitionDensityNotNormalization =>
      exact positive_partition_and_density_formula_do_not_supply_normalization
  | formalPartitionRatioNotPositiveInitial =>
      exact formal_partition_ratio_does_not_supply_positive_initial_partition
  | formalPartitionRatioNotPositiveFinal =>
      exact formal_partition_ratio_does_not_supply_positive_final_partition
  | formalPartitionRatioNotPositiveRatio =>
      exact formal_partition_ratio_does_not_supply_positive_ratio
  | positiveInitialPartitionNotPositiveFinal =>
      exact positive_initial_partition_does_not_supply_positive_final_partition
  | systemEndpointsNotFullEndpointData =>
      have witness := same_system_endpoints_do_not_determine_full_endpoint_data
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2.2⟩
  | fullPartitionIdentityNotRateIndependence =>
      exact full_partition_ratio_identity_alone_does_not_give_path_rate_independence
  | fullPartitionIdentityNotWeakReservoirLaw =>
      exact full_partition_ratio_identity_does_not_supply_weak_reservoir_law
  | invariantFullRatioNotFreeEnergyWithoutComparison =>
      have witness :=
        endpoint_invariant_full_partition_ratio_does_not_supply_weak_reservoir_law_without_quasistatic_comparison
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | ensembleIdentityNotPathwiseReversibleWork =>
      have witness := exact_ensemble_identity_does_not_imply_pathwise_reversible_work
      refine ⟨witness.1, ?_⟩
      intro reversible
      rcases witness.2.1 with ⟨realization, negative⟩
      have zero := reversible realization
      linarith
  | ensembleIdentityNotNonnegativeWorkOnEveryPath =>
      have witness := exact_ensemble_identity_does_not_imply_pathwise_reversible_work
      refine ⟨witness.1, ?_⟩
      intro nonnegative
      rcases witness.2.1 with ⟨realization, negative⟩
      exact (not_le_of_gt negative) (nonnegative realization)
  | canonicalLiouvilleNotPointwiseWorkCancellation =>
      have witness := canonical_density_and_liouville_need_work_energy_balance
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | endpointDensityNotHamiltonianTrajectoryBackMap =>
      exact endpoint_density_equality_does_not_supply_trajectory_back_map
  | weakInteractionNotLargeCanonicalReservoir =>
      exact weak_coupling_does_not_supply_large_reservoir_sampling_scope
  | largeReservoirNotCanonicalSystemSampling =>
      exact large_reservoir_size_does_not_supply_canonical_system_sampling
  | gaussianCumulantNotIdentifiedFreeEnergy =>
      exact gaussian_cumulant_output_does_not_identify_free_energy_without_jarzynski
  | jensenBoundNotUnrelatedMeanWorkLabel =>
      have witness := ensemble_jensen_does_not_bound_an_unrelated_mean_work_label
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | scalarWorkIdentityNotNormalizedEnsemble =>
      obtain ⟨identity, meanDefinition, bound, notNormalized, _⟩ :=
        scalar_identity_and_mean_bound_do_not_supply_normalized_work_ensemble
      exact ⟨⟨identity, meanDefinition, bound⟩, notNormalized⟩
  | finiteCanonicalWorkNotTerminalEquilibration =>
      exact actual_canonical_work_identity_does_not_force_terminal_equilibration
  | thermalWorkNotHeatInclusiveEnergyChange =>
      obtain ⟨physical, positive, work, heat, different⟩ :=
        actual_thermal_work_is_not_heat_inclusive_energy_change
      exact ⟨⟨physical, positive, work, heat⟩, different⟩
  | exactIdentityNotAffordableSampling =>
      exact ⟨⟨RareQuench.the_sampling_domain_is_physically_inhabited,
        RareQuench.the_energy_quench_has_the_actual_jarzynski_identity⟩,
        RareQuench.the_quench_obstructs_the_budget_without_obstructing_consistency.1.2
          _ (by decide) le_rfl⟩
  | rareDominanceNotAllFiniteFailure =>
      obtain ⟨rare, count, _beyond, reliable⟩ :=
        RareQuench.rare_low_work_dominance_does_not_preclude_reliable_finite_sampling
      exact ⟨⟨RareQuench.the_sampling_domain_is_physically_inhabited, rare⟩,
        fun impossible => impossible count reliable.1 reliable⟩
  | budgetObstructionNotAsymptoticFailure =>
      have witness := RareQuench.the_quench_obstructs_the_budget_without_obstructing_consistency
      exact ⟨⟨RareQuench.the_sampling_domain_is_physically_inhabited, witness.1⟩,
        fun impossible => impossible witness.2.2⟩
  | confidenceNotUniversalSampleAccuracy =>
      obtain ⟨count, reliable, positive, inaccurate⟩ :=
        RareQuench.reliable_finite_sampling_does_not_make_every_dataset_accurate
      exact ⟨⟨count, reliable⟩, fun universal =>
        inaccurate (universal count reliable (RareQuench.commonSample count) positive)⟩
  | correctDatasetNotStatisticalReliability =>
      exact RareQuench.a_correct_completed_dataset_does_not_supply_statistical_reliability
  | canonicalMarginalsNotConsistency =>
      obtain ⟨domain, marginals, identity, failure⟩ :=
        RareQuench.canonical_marginals_and_the_exact_identity_do_not_supply_estimator_consistency
      exact ⟨⟨domain, marginals, identity⟩, failure⟩
  | largeVarianceNotLowTail =>
      obtain ⟨large, noTail⟩ := RareQuench.large_work_variance_does_not_force_a_rare_low_work_tail
      exact ⟨large, fun ⟨candidate, tail⟩ => noTail candidate tail⟩
  | emptyCountNotExperiment =>
      exact RareQuench.an_empty_sample_is_not_a_reliable_experiment

theorem fidelity_certificate
    {Configuration : Type uConfiguration}
    {Protocol : Type uProtocol}
    {Realization : Type uRealization}
    (context : SemanticContext Configuration Protocol Realization)
    (isolated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isolatedHamiltonian)
    (fullReservoir : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fullReservoirPartitionRatio)
    (physicalReservoir : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalReservoir)
    (directReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directWeakCouplingReduction)
    (quasistatic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasistaticLimit)
    (sudden : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suddenLimit)
    (ensemble : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleConsequences)
    (thermostat : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermostatExtensions)
    (practical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalScope)
    (consistency : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteSamplingConsistency) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | isolatedHamiltonian => exact isolated
  | fullReservoirPartitionRatio => exact fullReservoir
  | physicalReservoir => exact physicalReservoir
  | directWeakCouplingReduction => exact directReduction
  | quasistaticLimit => exact quasistatic
  | suddenLimit => exact sudden
  | ensembleConsequences => exact ensemble
  | thermostatExtensions => exact thermostat
  | practicalScope => exact practical
  | finiteSamplingConsistency => exact consistency

end Fidelity

end PhysicsLogic.Papers.Jarzynski1997
