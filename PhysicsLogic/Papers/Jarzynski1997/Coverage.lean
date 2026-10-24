import PhysicsLogic.Papers.Jarzynski1997
import PhysicsLogic.Papers.Jarzynski1997.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Jarzynski 1997

Every source-map atom is interpreted in the primary paper semantics. Each
route certificate proves semantic soundness of its declared steps and truth of
its outputs under explicit physical and mathematical hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Jarzynski1997

open PhysicsLogic.Logic

universe uConfiguration uProtocol uRealization

structure SemanticContext
    (Configuration : Type uConfiguration)
    (Protocol : Type uProtocol)
    (Realization : Type uRealization) where
  framework : SwitchingFramework Configuration Protocol Realization
  isolatedProtocol : Protocol
  selectedReservoirProtocol : Protocol
  comparisonReservoirProtocol : Protocol
  quasistaticProtocol : Protocol
  suddenProtocol : Protocol
  consequenceProtocol : Protocol
  noseHooverProtocol : Protocol
  metropolisProtocol : Protocol
  practicalProtocol : Protocol
  practicalSampling : FiniteWorkSamplingPlan (framework.workEnsemble practicalProtocol)
  computationalSampling : FiniteWorkSamplingPlan (framework.workEnsemble metropolisProtocol)

namespace SemanticContext

variable
  {Configuration : Type uConfiguration}
  {Protocol : Type uProtocol}
  {Realization : Type uRealization}

def interpretAtom
    (context :
      SemanticContext Configuration Protocol Realization) :
    Atom → Prop
  | .finiteClassicalSwitchingSetup =>
      context.framework.finiteClassicalSystem context.isolatedProtocol ∧
        context.framework.admissibleSwitchingProtocol
          context.isolatedProtocol ∧
        context.framework.classicalRegime context.isolatedProtocol
  | .positiveInverseTemperature =>
      0 < context.framework.beta
  | .workIsGeneralizedForceIntegralEq3 =>
      context.framework.workDefinedByGeneralizedForceIntegral
        context.isolatedProtocol
  | .isolatedCanonicalPreparation =>
      context.framework.canonicalInitialPreparation context.isolatedProtocol
  | .isolatedCanonicalDensityEquation =>
      context.framework.CanonicalInitialDensityEquation
        context.isolatedProtocol
  | .isolatedHamiltonianDynamics =>
      context.framework.isolatedHamiltonianEvolution context.isolatedProtocol
  | .isolatedWorkEnergyEquation =>
      context.framework.WorkEnergyDifferenceEquation
        context.isolatedProtocol
  | .isolatedLiouvilleTransportEquation =>
      context.framework.LiouvilleDensityTransportEquation
        context.isolatedProtocol
  | .isolatedExponentialAveragePhaseIntegralEq6 =>
      context.framework.ExponentialAveragePhaseIntegralEquation
        context.isolatedProtocol
  | .isolatedPointwiseBoltzmannCancellation =>
      context.framework.PointwiseBoltzmannCancellation
        context.isolatedProtocol
  | .phaseSpaceIntegralCongruence =>
      context.framework.PhaseSpaceIntegralCongruence
        context.isolatedProtocol
  | .phaseSpaceIntegralScaling =>
      context.framework.PhaseSpaceIntegralScaling context.isolatedProtocol
  | .finalBoltzmannIntegralEqualsPartitionFunction =>
      context.framework.FinalBoltzmannIntegralEquation
        context.isolatedProtocol
  | .systemPartitionRatioDefinition =>
      context.framework.SystemPartitionRatioDefinition
        context.isolatedProtocol
  | .isolatedExponentialAverageEqualsPartitionRatioEq8 =>
      context.framework.ExponentialWorkAverage context.isolatedProtocol =
        context.framework.systemPartitionRatio context.isolatedProtocol
  | .systemPartitionRatioEncodesFreeEnergy =>
      context.framework.SystemPartitionRatioEncodesFreeEnergy
        context.isolatedProtocol
  | .isolatedJarzynskiEquality =>
      context.framework.JarzynskiEquality context.isolatedProtocol
  | .isolatedJarzynskiLogEqualityEq2b =>
      context.framework.JarzynskiLogEquality context.isolatedProtocol

  | .fullCanonicalDensityEquation =>
      ∀ protocol,
        context.framework.FullCanonicalInitialDensityEquation protocol
  | .fullWorkEnergyEquation =>
      ∀ protocol,
        context.framework.FullWorkEnergyDifferenceEquation protocol
  | .fullLiouvilleTransportEquation =>
      ∀ protocol,
        context.framework.FullLiouvilleDensityTransportEquation protocol
  | .fullExponentialAveragePhaseIntegral =>
      ∀ protocol,
        context.framework.FullExponentialAveragePhaseIntegralEquation
          protocol
  | .fullPointwiseBoltzmannCancellation =>
      ∀ protocol,
        context.framework.FullPointwiseBoltzmannCancellation protocol
  | .fullPhaseSpaceIntegralCongruence =>
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralCongruence protocol
  | .fullPhaseSpaceIntegralScaling =>
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralScaling protocol
  | .fullInitialBoltzmannIntegralEqualsPartitionFunction =>
      ∀ protocol,
        context.framework.FullInitialBoltzmannIntegralEquation protocol
  | .fullFinalBoltzmannIntegralEqualsPartitionFunction =>
      ∀ protocol,
        context.framework.FullFinalBoltzmannIntegralEquation protocol
  | .fullEndpointBoltzmannIntegralCongruence =>
      context.framework.FullEndpointBoltzmannIntegralCongruence
  | .fullPartitionRatioDefinition =>
      ∀ protocol,
        context.framework.FullPartitionRatioDefinition protocol
  | .fullExponentialAverageEqualsPartitionRatioEq9 =>
      ∀ protocol,
        context.framework.ExponentialWorkAverage protocol =
          context.framework.fullPartitionRatio protocol
  | .fullPartitionRatioEndpointInvariant =>
      context.framework.FullPartitionRatioEndpointInvariant
  | .quasistaticReferenceForEveryProtocol =>
      context.framework.HasQuasistaticReference
  | .allProtocolAverageCongruence =>
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage protocol left =
            context.framework.ensembleAverage protocol right
  | .allProtocolAverageConstant =>
      ∀ protocol (value : Real),
        context.framework.ensembleAverage protocol (fun _ => value) = value
  | .weakCouplingPartitionReductionRule =>
      ∀ protocol,
        context.framework.WeakCouplingPartitionReduction protocol
  | .endpointPartitionRelationRule =>
      ∀ protocol,
        context.framework.SystemPartitionRatioEncodesFreeEnergy protocol
  | .weakReservoirJarzynskiLaw =>
      context.framework.WeakReservoirJarzynskiLaw
  | .directWeakCouplingJarzynskiLaw =>
      context.framework.WeakReservoirJarzynskiLaw
  | .selectedWeakReservoirConditions =>
      context.framework.WeakReservoirConditions
        context.selectedReservoirProtocol
  | .selectedReservoirJarzynskiEquality =>
      context.framework.JarzynskiEquality
        context.selectedReservoirProtocol
  | .quasistaticComparisonEquality =>
      context.framework.HasQuasistaticComparisonEquality
  | .selectedProtocolsHaveSameFullEndpointSetup =>
      context.framework.SameEndpointSetup
        context.selectedReservoirProtocol context.comparisonReservoirProtocol
  | .exponentialWorkAverageIndependentOfPathAndRate =>
      context.framework.ExponentialWorkAverage
          context.selectedReservoirProtocol =
        context.framework.ExponentialWorkAverage
          context.comparisonReservoirProtocol

  | .quasistaticWeakReservoirConditions =>
      context.framework.WeakReservoirConditions context.quasistaticProtocol
  | .quasistaticJarzynskiEquality =>
      context.framework.JarzynskiEquality context.quasistaticProtocol
  | .quasistaticSwitching =>
      context.framework.quasistaticSwitching context.quasistaticProtocol
  | .quasistaticWorkFormula =>
      context.framework.QuasistaticWorkFormula context.quasistaticProtocol
  | .averageRespectsPointwiseEquality =>
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage
              context.quasistaticProtocol left =
            context.framework.ensembleAverage
              context.quasistaticProtocol right
  | .averageOfConstant =>
      ∀ value : Real,
        context.framework.ensembleAverage context.quasistaticProtocol
            (fun _ => value) = value
  | .thermodynamicIntegrationIdentityEq4 =>
      context.framework.FreeEnergyDifference context.quasistaticProtocol =
        context.framework.thermodynamicIntegrationValue
          context.quasistaticProtocol

  | .suddenWeakReservoirConditions =>
      context.framework.WeakReservoirConditions context.suddenProtocol
  | .suddenJarzynskiEquality =>
      context.framework.JarzynskiEquality context.suddenProtocol
  | .instantaneousSwitching =>
      context.framework.instantaneousSwitching context.suddenProtocol
  | .hardWallExceptionExcluded =>
      context.framework.hardWallSuddenLimitExcluded context.suddenProtocol
  | .suddenWorkFormula =>
      context.framework.SuddenWorkFormula context.suddenProtocol
  | .suddenAverageRespectsPointwiseEquality =>
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage context.suddenProtocol left =
            context.framework.ensembleAverage
              context.suddenProtocol right
  | .freeEnergyPerturbationIdentityEq5 =>
      context.framework.FreeEnergyDifference context.suddenProtocol =
        -context.framework.beta⁻¹ *
          Real.log
            (context.framework.ensembleAverage context.suddenProtocol
              fun realization =>
                Real.exp
                  (-context.framework.beta *
                    context.framework.suddenHamiltonianDifference
                      context.suddenProtocol realization))

  | .consequenceWeakReservoirConditions =>
      context.framework.WeakReservoirConditions context.consequenceProtocol
  | .consequenceJarzynskiEquality =>
      context.framework.JarzynskiEquality context.consequenceProtocol
  | .meanWorkIsEnsembleAverage =>
      context.framework.MeanWorkDefinition context.consequenceProtocol
  | .workVarianceIsEnsembleVariance =>
      context.framework.WorkVarianceDefinition context.consequenceProtocol
  | .exponentialJensenBound =>
      context.framework.ExponentialJensenBound context.consequenceProtocol
  | .meanWorkBoundEq1 =>
      context.framework.MeanWorkBound context.consequenceProtocol
  | .dissipatedWorkNonnegative =>
      0 ≤ context.framework.DissipatedWork context.consequenceProtocol
  | .gaussianWorkDistribution =>
      context.framework.gaussianWorkDistribution context.consequenceProtocol
  | .cumulantExpansionValid =>
      context.framework.cumulantExpansionValid context.consequenceProtocol
  | .gaussianCumulantCalculation =>
      context.framework.GaussianCumulantCalculation
        context.consequenceProtocol
  | .gaussianFluctuationDissipationRelationEq12 =>
      context.framework.DissipatedWork context.consequenceProtocol =
        context.framework.beta *
          context.framework.workVariance context.consequenceProtocol / 2

  | .noseHooverDynamics =>
      context.framework.noseHooverDynamics context.noseHooverProtocol
  | .noseHooverCanonicalInitialDensityEq15 =>
      context.framework.noseHooverCanonicalInitialDensity
        context.noseHooverProtocol
  | .noseHooverDensityEvolutionEq16 =>
      context.framework.noseHooverDensityEvolutionEquation
        context.noseHooverProtocol
  | .noseHooverAccumulatedWorkEq17 =>
      context.framework.noseHooverAccumulatedWorkEquation
        context.noseHooverProtocol
  | .noseHooverPhaseSpaceCalculation =>
      context.framework.NoseHooverPhaseSpaceCalculation
        context.noseHooverProtocol
  | .noseHooverJarzynskiEqualityWithoutWeakCoupling =>
      context.framework.JarzynskiEquality context.noseHooverProtocol
  | .metropolisDynamics =>
      context.framework.metropolisDynamics context.metropolisProtocol
  | .metropolisCanonicalPreparation =>
      context.framework.metropolisCanonicalInitialDistribution
        context.metropolisProtocol
  | .metropolisDiscreteWorkSum =>
      context.framework.discreteWorkSumDefinition context.metropolisProtocol
  | .metropolisCalculation =>
      context.framework.MetropolisCalculation context.metropolisProtocol
  | .metropolisJarzynskiEquality =>
      context.framework.JarzynskiEquality context.metropolisProtocol

  | .practicalWeakReservoirConditions =>
      context.framework.WeakReservoirConditions context.practicalProtocol
  | .practicalJarzynskiEquality =>
      context.framework.JarzynskiEquality context.practicalProtocol
  | .practicalSamplingDomain =>
      context.practicalSampling.SamplingDomain
        context.framework.beta (context.framework.work context.practicalProtocol)
  | .largeFluctuationsComparedWithThermalScale =>
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol)
  | .largeFluctuationsProduceRareEventDominance =>
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol) →
        context.practicalSampling.RareLowWorkDominance
        context.framework.beta (context.framework.work context.practicalProtocol)
  | .rareEventDominance =>
      context.practicalSampling.RareLowWorkDominance
        context.framework.beta (context.framework.work context.practicalProtocol)
  | .rareEventBudgetRiskAssessment =>
      context.framework.RareEventSamplingRiskAssessment
        context.practicalProtocol context.practicalSampling
  | .budgetLimitedSampling =>
      context.practicalSampling.NoAffordableReliableCount
        context.framework.beta (context.framework.work context.practicalProtocol)
  | .computationalSamplingDomain =>
      context.computationalSampling.SamplingDomain
        context.framework.beta (context.framework.work context.metropolisProtocol)
  | .exponentialSamplingConsistencyCalculation =>
      context.framework.ExponentialSamplingConsistencyCalculation
        context.metropolisProtocol context.computationalSampling
  | .exponentialSampleMeanConsistent =>
      context.computationalSampling.ExponentialMeanConsistent
        context.framework.beta (context.framework.work context.metropolisProtocol)
  | .freeEnergyEstimatorConsistent =>
      context.computationalSampling.FreeEnergyConsistent
        context.framework.beta (context.framework.FreeEnergyDifference context.metropolisProtocol)
        (context.framework.work context.metropolisProtocol)

theorem normalized_ensembles_realize_reference_average_rules
    (context : SemanticContext Configuration Protocol Realization)
    (normalized : ∀ protocol, (context.framework.workEnsemble protocol).NormalizedAt) :
    context.interpretAtom .allProtocolAverageCongruence ∧
      context.interpretAtom .allProtocolAverageConstant := by
  constructor
  · intro protocol first second equal
    exact (context.framework.workEnsemble protocol).expectation_congr first second equal
  · intro protocol value
    exact (context.framework.workEnsemble protocol).expectation_of_constant
      (normalized protocol) value

theorem actual_work_moments_realize_source_jensen
    (context : SemanticContext Configuration Protocol Realization)
    (domain : context.framework.NormalizedExponentialWorkEnsembleAt context.consequenceProtocol)
    (meanDefinition : context.interpretAtom .meanWorkIsEnsembleAverage) :
    context.interpretAtom .exponentialJensenBound :=
  context.framework.normalized_work_ensemble_derives_exponential_jensen
    context.consequenceProtocol domain meanDefinition

def interpretFormula
    (context :
      SemanticContext Configuration Protocol Realization)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

/-- The isolated canonical-density atom retains a positive physical partition. -/
theorem isolated_canonical_density_atom_retains_positive_partition_and_density
    (context :
      SemanticContext Configuration Protocol Realization)
    (canonical :
      context.interpretAtom .isolatedCanonicalDensityEquation) :
    0 < context.framework.initialPartitionFunction context.isolatedProtocol ∧
      ∀ realization,
        0 < context.framework.initialPhaseDensity
          context.isolatedProtocol realization :=
  ⟨canonical.1, fun realization =>
    context.framework.canonical_initial_density_is_strictly_positive
      context.isolatedProtocol canonical realization⟩

/-- The source canonical density integrates to one once its integral rules apply. -/
theorem isolated_canonical_density_atom_is_normalized
    (context :
      SemanticContext Configuration Protocol Realization)
    (canonical :
      context.interpretAtom .isolatedCanonicalDensityEquation)
    (congruence : context.interpretAtom .phaseSpaceIntegralCongruence)
    (scaling : context.interpretAtom .phaseSpaceIntegralScaling) :
    context.framework.phaseSpaceIntegral context.isolatedProtocol
        (context.framework.initialPhaseDensity context.isolatedProtocol) = 1 :=
  context.framework.canonical_initial_density_integrates_to_one
    context.isolatedProtocol canonical congruence scaling

/-- The source's system ratio is an actual positive `Z1/Z0`. -/
theorem system_partition_ratio_atom_is_strictly_positive
    (context :
      SemanticContext Configuration Protocol Realization)
    (ratio : context.interpretAtom .systemPartitionRatioDefinition) :
    0 < context.framework.systemPartitionRatio context.isolatedProtocol :=
  context.framework.system_partition_ratio_is_strictly_positive
    context.isolatedProtocol ratio

/-- Equation (8)'s certified work average is positive for the selected ensemble. -/
theorem isolated_partition_identity_atom_retains_positive_exponential_average
    (context :
      SemanticContext Configuration Protocol Realization)
    (ratio : context.interpretAtom .systemPartitionRatioDefinition)
    (identity :
      context.interpretAtom .isolatedExponentialAverageEqualsPartitionRatioEq8) :
    0 < context.framework.ExponentialWorkAverage context.isolatedProtocol :=
  context.framework.system_partition_identity_gives_positive_exponential_average
    context.isolatedProtocol ratio identity

/-- Every full-reservoir canonical density has a positive physical `Y0`. -/
theorem full_canonical_density_atom_retains_positive_partition_and_density
    (context :
      SemanticContext Configuration Protocol Realization)
    (canonical : context.interpretAtom .fullCanonicalDensityEquation) :
    ∀ protocol,
      0 < context.framework.fullInitialPartitionFunction protocol ∧
        ∀ realization,
          0 < context.framework.fullInitialPhaseDensity protocol realization := by
  intro protocol
  exact
    ⟨(canonical protocol).1, fun realization =>
      context.framework.full_canonical_initial_density_is_strictly_positive
        protocol (canonical protocol) realization⟩

/-- The combined system-reservoir canonical ensemble is normalized. -/
theorem full_canonical_density_atom_is_normalized
    (context :
      SemanticContext Configuration Protocol Realization)
    (canonical : context.interpretAtom .fullCanonicalDensityEquation)
    (initial :
      context.interpretAtom .fullInitialBoltzmannIntegralEqualsPartitionFunction)
    (congruence : context.interpretAtom .fullPhaseSpaceIntegralCongruence)
    (scaling : context.interpretAtom .fullPhaseSpaceIntegralScaling) :
    ∀ protocol,
      context.framework.fullPhaseSpaceIntegral protocol
        (context.framework.fullInitialPhaseDensity protocol) = 1 := by
  intro protocol
  exact
    context.framework.full_canonical_initial_density_integrates_to_one
      protocol (canonical protocol) (initial protocol)
        (congruence protocol) (scaling protocol)

/-- Every source-resolved full-space ratio is an actual positive `Y1/Y0`. -/
theorem full_partition_ratio_atom_is_strictly_positive
    (context :
      SemanticContext Configuration Protocol Realization)
    (ratio : context.interpretAtom .fullPartitionRatioDefinition) :
    ∀ protocol, 0 < context.framework.fullPartitionRatio protocol :=
  fun protocol =>
    context.framework.full_partition_ratio_is_strictly_positive
      protocol (ratio protocol)

/-- Equation (9)'s exact full-reservoir work average is positive at each protocol. -/
theorem full_partition_identity_atom_retains_positive_exponential_average
    (context :
      SemanticContext Configuration Protocol Realization)
    (ratio : context.interpretAtom .fullPartitionRatioDefinition)
    (identity :
      context.interpretAtom .fullExponentialAverageEqualsPartitionRatioEq9) :
    ∀ protocol, 0 < context.framework.ExponentialWorkAverage protocol :=
  fun protocol =>
    context.framework.full_partition_identity_gives_positive_exponential_average
      protocol (ratio protocol) (identity protocol)

def interpretedClaims
    (context :
      SemanticContext Configuration Protocol Realization) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext Configuration Protocol Realization) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- The isolated Hamiltonian route realizes equations (6)-(8) and eq. (2). -/
theorem isolated_hamiltonian_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (setup :
      context.framework.finiteClassicalSystem context.isolatedProtocol ∧
        context.framework.admissibleSwitchingProtocol
          context.isolatedProtocol ∧
        context.framework.classicalRegime context.isolatedProtocol)
    (isolatedBetaPositive : 0 < context.framework.beta)
    (workDefinition :
      context.framework.workDefinedByGeneralizedForceIntegral
        context.isolatedProtocol)
    (canonical :
      context.framework.canonicalInitialPreparation context.isolatedProtocol)
    (canonicalEquation :
      context.framework.CanonicalInitialDensityEquation
        context.isolatedProtocol)
    (dynamics :
      context.framework.isolatedHamiltonianEvolution
        context.isolatedProtocol)
    (workEnergy :
      context.framework.WorkEnergyDifferenceEquation
        context.isolatedProtocol)
    (liouville :
      context.framework.LiouvilleDensityTransportEquation
        context.isolatedProtocol)
    (averageIntegral :
      context.framework.ExponentialAveragePhaseIntegralEquation
        context.isolatedProtocol)
    (integralCongruence :
      context.framework.PhaseSpaceIntegralCongruence
        context.isolatedProtocol)
    (integralScaling :
      context.framework.PhaseSpaceIntegralScaling context.isolatedProtocol)
    (finalIntegral :
      context.framework.FinalBoltzmannIntegralEquation
        context.isolatedProtocol)
    (ratioDefinition :
      context.framework.SystemPartitionRatioDefinition
        context.isolatedProtocol)
    (partition :
      context.framework.SystemPartitionRatioEncodesFreeEnergy
        context.isolatedProtocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isolatedHamiltonian := by
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .switchingSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .switchingSetup
        (.atom .finiteClassicalSwitchingSetup) (by rfl) setup
  have betaClaim :
      argument.ClaimHolds context.interpretAtom .inverseTemperature :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .inverseTemperature
        (.atom .positiveInverseTemperature) (by rfl) isolatedBetaPositive
  have workClaim :
      argument.ClaimHolds context.interpretAtom .workDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .workDefinition
        (.atom .workIsGeneralizedForceIntegralEq3) (by rfl)
        workDefinition
  have preparationClaim :
      argument.ClaimHolds context.interpretAtom .isolatedPreparation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedPreparation
        (.atom .isolatedCanonicalPreparation) (by rfl) canonical
  have canonicalEquationClaim :
      argument.ClaimHolds context.interpretAtom .isolatedCanonicalDensity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedCanonicalDensity
        (.atom .isolatedCanonicalDensityEquation) (by rfl)
        canonicalEquation
  have dynamicsClaim :
      argument.ClaimHolds context.interpretAtom .isolatedDynamics :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedDynamics
        (.atom .isolatedHamiltonianDynamics) (by rfl) dynamics
  have workEnergyClaim :
      argument.ClaimHolds context.interpretAtom .isolatedWorkEnergy :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedWorkEnergy
        (.atom .isolatedWorkEnergyEquation) (by rfl) workEnergy
  have liouvilleClaim :
      argument.ClaimHolds context.interpretAtom .isolatedLiouville :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedLiouville
        (.atom .isolatedLiouvilleTransportEquation) (by rfl) liouville
  have averageIntegralClaim :
      argument.ClaimHolds context.interpretAtom .isolatedAverageIntegral :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedAverageIntegral
        (.atom .isolatedExponentialAveragePhaseIntegralEq6) (by rfl)
        averageIntegral
  have integralCongruenceClaim :
      argument.ClaimHolds context.interpretAtom .integralCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .integralCongruence
        (.atom .phaseSpaceIntegralCongruence) (by rfl)
        integralCongruence
  have integralScalingClaim :
      argument.ClaimHolds context.interpretAtom .integralScaling :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .integralScaling
        (.atom .phaseSpaceIntegralScaling) (by rfl) integralScaling
  have finalIntegralClaim :
      argument.ClaimHolds context.interpretAtom .finalBoltzmannIntegral :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finalBoltzmannIntegral
        (.atom .finalBoltzmannIntegralEqualsPartitionFunction)
        (by rfl) finalIntegral
  have ratioDefinitionClaim :
      argument.ClaimHolds context.interpretAtom .partitionRatioDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .partitionRatioDefinition
        (.atom .systemPartitionRatioDefinition) (by rfl)
        ratioDefinition
  have partitionClaim :
      argument.ClaimHolds context.interpretAtom .isolatedFreeEnergyRelation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .isolatedFreeEnergyRelation
        (.atom .systemPartitionRatioEncodesFreeEnergy) (by rfl) partition
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        isolatedHamiltonianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specifySwitchingSetup, .statePositiveInverseTemperature,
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
        .deriveIsolatedLogEquality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifySwitchingSetup
          .switchingSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePositiveInverseTemperature
          .inverseTemperature stepIdsNodup (by decide) betaClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineTrajectoryWork
          .workDefinition stepIdsNodup (by decide) workClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .prepareIsolatedCanonicalEnsemble
          .isolatedPreparation stepIdsNodup (by decide) preparationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateIsolatedCanonicalDensityEquation
          .isolatedCanonicalDensity stepIdsNodup (by decide)
            canonicalEquationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .imposeIsolatedHamiltonianDynamics
          .isolatedDynamics stepIdsNodup (by decide) dynamicsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyIsolatedWorkWithEnergyChange
          .isolatedWorkEnergy stepIdsNodup (by decide) workEnergyClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .invokeLiouvilleConservation
          .isolatedLiouville stepIdsNodup (by decide) liouvilleClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateExponentialAveragePhaseIntegral
          .isolatedAverageIntegral stepIdsNodup (by decide)
            averageIntegralClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .derivePointwiseBoltzmannCancellation
          [.isolatedCanonicalDensity, .isolatedWorkEnergy,
            .isolatedLiouville]
          .isolatedPointwiseCancellation stepIdsNodup (by decide)
      intro premises
      have canonicalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedCanonicalDensity
            (.atom .isolatedCanonicalDensityEquation) (by rfl)
            (premises .isolatedCanonicalDensity (by simp))
      have workEnergyFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedWorkEnergy
            (.atom .isolatedWorkEnergyEquation) (by rfl)
            (premises .isolatedWorkEnergy (by simp))
      have liouvilleFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedLiouville
            (.atom .isolatedLiouvilleTransportEquation) (by rfl)
            (premises .isolatedLiouville (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isolatedPointwiseCancellation
          (.atom .isolatedPointwiseBoltzmannCancellation) (by rfl)
          (SwitchingFramework.canonical_liouville_and_work_energy_give_pointwise_cancellation
            context.framework context.isolatedProtocol
              canonicalFromPremises liouvilleFromPremises
                workEnergyFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .statePhaseSpaceIntegralCongruence
          .integralCongruence stepIdsNodup (by decide)
            integralCongruenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePhaseSpaceIntegralScaling
          .integralScaling stepIdsNodup (by decide)
            integralScalingClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyFinalBoltzmannIntegral
          .finalBoltzmannIntegral stepIdsNodup (by decide)
            finalIntegralClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineSystemPartitionRatio
          .partitionRatioDefinition stepIdsNodup (by decide)
            ratioDefinitionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveIsolatedPartitionRatio
          [.isolatedAverageIntegral, .isolatedPointwiseCancellation,
            .integralCongruence, .integralScaling, .finalBoltzmannIntegral,
            .partitionRatioDefinition]
          .isolatedPartitionRatio stepIdsNodup (by decide)
      intro premises
      have averageFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedAverageIntegral
            (.atom .isolatedExponentialAveragePhaseIntegralEq6)
            (by rfl) (premises .isolatedAverageIntegral (by simp))
      have pointwiseFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedPointwiseCancellation
            (.atom .isolatedPointwiseBoltzmannCancellation)
            (by rfl)
            (premises .isolatedPointwiseCancellation (by simp))
      have congruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .integralCongruence
            (.atom .phaseSpaceIntegralCongruence) (by rfl)
            (premises .integralCongruence (by simp))
      have scalingFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .integralScaling
            (.atom .phaseSpaceIntegralScaling) (by rfl)
            (premises .integralScaling (by simp))
      have finalIntegralFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finalBoltzmannIntegral
            (.atom .finalBoltzmannIntegralEqualsPartitionFunction)
            (by rfl) (premises .finalBoltzmannIntegral (by simp))
      have ratioDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partitionRatioDefinition
            (.atom .systemPartitionRatioDefinition) (by rfl)
            (premises .partitionRatioDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isolatedPartitionRatio
          (.atom .isolatedExponentialAverageEqualsPartitionRatioEq8)
          (by rfl)
          (SwitchingFramework.pointwise_cancellation_integrates_to_partition_ratio
            context.framework context.isolatedProtocol
              averageFromPremises congruenceFromPremises
                scalingFromPremises finalIntegralFromPremises
                  ratioDefinitionFromPremises pointwiseFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateIsolatedFreeEnergyRelation
          .isolatedFreeEnergyRelation stepIdsNodup (by decide)
            partitionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeIsolatedEquality
          [.isolatedPartitionRatio, .isolatedFreeEnergyRelation]
          .isolatedEquality stepIdsNodup (by decide)
      intro premises
      have ratioFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedPartitionRatio
            (.atom .isolatedExponentialAverageEqualsPartitionRatioEq8)
            (by rfl) (premises .isolatedPartitionRatio (by simp))
      have partitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedFreeEnergyRelation
            (.atom .systemPartitionRatioEncodesFreeEnergy) (by rfl)
            (premises .isolatedFreeEnergyRelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isolatedEquality
          (.atom .isolatedJarzynskiEquality) (by rfl)
          (ratioFromPremises.trans partitionFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveIsolatedLogEquality
          [.inverseTemperature, .isolatedEquality]
          .isolatedLogEquality stepIdsNodup (by decide)
      intro premises
      have betaFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .inverseTemperature
            (.atom .positiveInverseTemperature) (by rfl)
            (premises .inverseTemperature (by simp))
      have equalityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .isolatedEquality
            (.atom .isolatedJarzynskiEquality) (by rfl)
            (premises .isolatedEquality (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isolatedLogEquality
          (.atom .isolatedJarzynskiLogEqualityEq2b) (by rfl)
          (SwitchingFramework.jarzynski_equality_and_positive_beta_yield_log_form
            context.framework context.isolatedProtocol
              betaFromPremises equalityFromPremises)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .isolatedHamiltonian
      isolatedHamiltonianRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument isolatedHamiltonianRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- The source route is constructed using actual pushforward transport;
equation (6) and integral congruence/scaling are derived, not separately supplied. -/
theorem isolated_route_from_actual_measure_transport
    (context : SemanticContext Configuration Protocol Realization)
    (setup : context.framework.finiteClassicalSystem context.isolatedProtocol ∧
      context.framework.admissibleSwitchingProtocol context.isolatedProtocol ∧
      context.framework.classicalRegime context.isolatedProtocol)
    (positive : 0 < context.framework.beta)
    (workDefinition : context.framework.workDefinedByGeneralizedForceIntegral context.isolatedProtocol)
    (preparation : context.framework.canonicalInitialPreparation context.isolatedProtocol)
    (canonical : context.framework.CanonicalInitialDensityEquation context.isolatedProtocol)
    (dynamics : context.framework.isolatedHamiltonianEvolution context.isolatedProtocol)
    (workEnergy : context.framework.WorkEnergyDifferenceEquation context.isolatedProtocol)
    (liouville : context.framework.LiouvilleDensityTransportEquation context.isolatedProtocol)
    (finalIntegral : context.framework.FinalBoltzmannIntegralEquation context.isolatedProtocol)
    (ratio : context.framework.SystemPartitionRatioDefinition context.isolatedProtocol)
    (partition : context.framework.SystemPartitionRatioEncodesFreeEnergy context.isolatedProtocol) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .isolatedHamiltonian :=
  isolated_hamiltonian_route_is_semantically_realized context setup positive workDefinition preparation
    canonical dynamics workEnergy liouville
    (context.framework.actual_liouville_transport_derives_equation_six context.isolatedProtocol liouville)
    (context.framework.actual_phase_integral_congruence context.isolatedProtocol)
    (context.framework.actual_phase_integral_scaling context.isolatedProtocol) finalIntegral ratio partition

/-- The isolated source route now derives both its work definition and
work-energy balance from one actual Hamiltonian history. -/
theorem isolated_route_from_actual_hamiltonian_history {n : Nat}
    (context : SemanticContext Configuration Protocol (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : context.framework.RepresentsHamiltonianHistory context.isolatedProtocol history)
    (physical : history.RealizesSwitching)
    (selected : context.framework.trajectoryWorkFormulaRepresentsAt history.toTrajectoryWorkFormula context.isolatedProtocol)
    (setup : context.framework.finiteClassicalSystem context.isolatedProtocol ∧
      context.framework.admissibleSwitchingProtocol context.isolatedProtocol ∧
      context.framework.classicalRegime context.isolatedProtocol)
    (positive : 0 < context.framework.beta)
    (preparation : context.framework.canonicalInitialPreparation context.isolatedProtocol)
    (canonical : context.framework.CanonicalInitialDensityEquation context.isolatedProtocol)
    (dynamics : context.framework.isolatedHamiltonianEvolution context.isolatedProtocol)
    (liouville : context.framework.LiouvilleDensityTransportEquation context.isolatedProtocol)
    (finalIntegral : context.framework.FinalBoltzmannIntegralEquation context.isolatedProtocol)
    (ratio : context.framework.SystemPartitionRatioDefinition context.isolatedProtocol)
    (partition : context.framework.SystemPartitionRatioEncodesFreeEnergy context.isolatedProtocol) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .isolatedHamiltonian :=
  context.isolated_route_from_actual_measure_transport setup positive
    (context.framework.actual_hamiltonian_history_supplies_the_selected_work_formula context.isolatedProtocol
      history represented physical selected) preparation canonical dynamics
    (context.framework.actual_hamiltonian_history_supplies_work_energy_balance context.isolatedProtocol
      history represented physical) liouville finalIntegral ratio partition

/-- The exact full-reservoir calculation realizes equation (9). -/
theorem full_reservoir_partition_ratio_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (canonical :
      ∀ protocol,
        context.framework.FullCanonicalInitialDensityEquation protocol)
    (workEnergy :
      ∀ protocol,
        context.framework.FullWorkEnergyDifferenceEquation protocol)
    (liouville :
      ∀ protocol,
        context.framework.FullLiouvilleDensityTransportEquation protocol)
    (averageIntegral :
      ∀ protocol,
        context.framework.FullExponentialAveragePhaseIntegralEquation
          protocol)
    (integralCongruence :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralScaling protocol)
    (initialIntegral :
      ∀ protocol,
        context.framework.FullInitialBoltzmannIntegralEquation protocol)
    (finalIntegral :
      ∀ protocol,
        context.framework.FullFinalBoltzmannIntegralEquation protocol)
    (endpointIntegralCongruence :
      context.framework.FullEndpointBoltzmannIntegralCongruence)
    (ratioDefinition :
      ∀ protocol,
        context.framework.FullPartitionRatioDefinition protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fullReservoirPartitionRatio := by
  have canonicalClaim :
      argument.ClaimHolds context.interpretAtom .reservoirCanonicalDensity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirCanonicalDensity
        (.atom .fullCanonicalDensityEquation) (by rfl) canonical
  have workEnergyClaim :
      argument.ClaimHolds context.interpretAtom .reservoirWorkEnergy :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirWorkEnergy
        (.atom .fullWorkEnergyEquation) (by rfl) workEnergy
  have liouvilleClaim :
      argument.ClaimHolds context.interpretAtom .reservoirLiouville :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirLiouville
        (.atom .fullLiouvilleTransportEquation) (by rfl) liouville
  have averageClaim :
      argument.ClaimHolds context.interpretAtom .reservoirAverageIntegral :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirAverageIntegral
        (.atom .fullExponentialAveragePhaseIntegral) (by rfl)
        averageIntegral
  have congruenceClaim :
      argument.ClaimHolds
        context.interpretAtom .reservoirIntegralCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirIntegralCongruence
        (.atom .fullPhaseSpaceIntegralCongruence) (by rfl)
        integralCongruence
  have scalingClaim :
      argument.ClaimHolds context.interpretAtom .reservoirIntegralScaling :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirIntegralScaling
        (.atom .fullPhaseSpaceIntegralScaling) (by rfl)
        integralScaling
  have initialIntegralClaim :
      argument.ClaimHolds context.interpretAtom .reservoirInitialIntegral :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirInitialIntegral
        (.atom .fullInitialBoltzmannIntegralEqualsPartitionFunction)
        (by rfl) initialIntegral
  have finalIntegralClaim :
      argument.ClaimHolds context.interpretAtom .reservoirFinalIntegral :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirFinalIntegral
        (.atom .fullFinalBoltzmannIntegralEqualsPartitionFunction)
        (by rfl) finalIntegral
  have endpointIntegralCongruenceClaim :
      argument.ClaimHolds
        context.interpretAtom .reservoirEndpointIntegralCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirEndpointIntegralCongruence
        (.atom .fullEndpointBoltzmannIntegralCongruence)
        (by rfl) endpointIntegralCongruence
  have ratioDefinitionClaim :
      argument.ClaimHolds context.interpretAtom .reservoirRatioDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .reservoirRatioDefinition
        (.atom .fullPartitionRatioDefinition) (by rfl)
        ratioDefinition
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fullReservoirPartitionRatioRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReservoirCanonicalDensityEquation,
        .stateReservoirWorkEnergyEquation,
        .stateReservoirLiouvilleTransportEquation,
        .stateReservoirExponentialAveragePhaseIntegral,
        .deriveReservoirPointwiseBoltzmannCancellation,
        .stateReservoirIntegralCongruence,
        .stateReservoirIntegralScaling,
        .identifyReservoirInitialBoltzmannIntegral,
        .identifyReservoirFinalBoltzmannIntegral,
        .stateFullEndpointBoltzmannIntegralCongruence,
        .defineFullPartitionRatio, .deriveFullPartitionRatio,
        .deriveFullPartitionRatioEndpointInvariant]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateReservoirCanonicalDensityEquation
          .reservoirCanonicalDensity stepIdsNodup (by decide)
            canonicalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateReservoirWorkEnergyEquation
          .reservoirWorkEnergy stepIdsNodup (by decide)
            workEnergyClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateReservoirLiouvilleTransportEquation
          .reservoirLiouville stepIdsNodup (by decide) liouvilleClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateReservoirExponentialAveragePhaseIntegral
          .reservoirAverageIntegral stepIdsNodup (by decide)
            averageClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveReservoirPointwiseBoltzmannCancellation
          [.reservoirCanonicalDensity, .reservoirWorkEnergy,
            .reservoirLiouville]
          .reservoirPointwiseCancellation stepIdsNodup (by decide)
      intro premises
      have canonicalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirCanonicalDensity
            (.atom .fullCanonicalDensityEquation) (by rfl)
            (premises .reservoirCanonicalDensity (by simp))
      have workEnergyFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirWorkEnergy
            (.atom .fullWorkEnergyEquation) (by rfl)
            (premises .reservoirWorkEnergy (by simp))
      have liouvilleFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirLiouville
            (.atom .fullLiouvilleTransportEquation) (by rfl)
            (premises .reservoirLiouville (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .reservoirPointwiseCancellation
          (.atom .fullPointwiseBoltzmannCancellation) (by rfl)
          (fun protocol =>
            SwitchingFramework.full_canonical_liouville_and_work_energy_give_pointwise_cancellation
              context.framework protocol
                (canonicalFromPremises protocol)
                (liouvilleFromPremises protocol)
                (workEnergyFromPremises protocol))
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateReservoirIntegralCongruence
          .reservoirIntegralCongruence stepIdsNodup (by decide)
            congruenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateReservoirIntegralScaling
          .reservoirIntegralScaling stepIdsNodup (by decide)
            scalingClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyReservoirInitialBoltzmannIntegral
          .reservoirInitialIntegral stepIdsNodup (by decide)
            initialIntegralClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyReservoirFinalBoltzmannIntegral
          .reservoirFinalIntegral stepIdsNodup (by decide)
            finalIntegralClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateFullEndpointBoltzmannIntegralCongruence
          .reservoirEndpointIntegralCongruence stepIdsNodup (by decide)
            endpointIntegralCongruenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineFullPartitionRatio
          .reservoirRatioDefinition stepIdsNodup (by decide)
            ratioDefinitionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFullPartitionRatio
          [.reservoirAverageIntegral, .reservoirPointwiseCancellation,
            .reservoirIntegralCongruence, .reservoirIntegralScaling,
            .reservoirFinalIntegral, .reservoirRatioDefinition]
          .reservoirPartitionRatio stepIdsNodup (by decide)
      intro premises
      have averageFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirAverageIntegral
            (.atom .fullExponentialAveragePhaseIntegral) (by rfl)
            (premises .reservoirAverageIntegral (by simp))
      have pointwiseFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirPointwiseCancellation
            (.atom .fullPointwiseBoltzmannCancellation) (by rfl)
            (premises .reservoirPointwiseCancellation (by simp))
      have congruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirIntegralCongruence
            (.atom .fullPhaseSpaceIntegralCongruence) (by rfl)
            (premises .reservoirIntegralCongruence (by simp))
      have scalingFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirIntegralScaling
            (.atom .fullPhaseSpaceIntegralScaling) (by rfl)
            (premises .reservoirIntegralScaling (by simp))
      have finalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirFinalIntegral
            (.atom .fullFinalBoltzmannIntegralEqualsPartitionFunction)
            (by rfl) (premises .reservoirFinalIntegral (by simp))
      have ratioDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirRatioDefinition
            (.atom .fullPartitionRatioDefinition) (by rfl)
            (premises .reservoirRatioDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .reservoirPartitionRatio
          (.atom .fullExponentialAverageEqualsPartitionRatioEq9)
          (by rfl)
          (fun protocol =>
            SwitchingFramework.full_pointwise_cancellation_integrates_to_partition_ratio
              context.framework protocol (averageFromPremises protocol)
                (congruenceFromPremises protocol)
                (scalingFromPremises protocol)
                (finalFromPremises protocol)
                (ratioDefinitionFromPremises protocol)
                (pointwiseFromPremises protocol))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveFullPartitionRatioEndpointInvariant
          [.reservoirInitialIntegral, .reservoirFinalIntegral,
            .reservoirEndpointIntegralCongruence, .reservoirRatioDefinition]
          .reservoirEndpointInvariant stepIdsNodup (by decide)
      intro premises
      have initialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirInitialIntegral
            (.atom .fullInitialBoltzmannIntegralEqualsPartitionFunction)
            (by rfl) (premises .reservoirInitialIntegral (by simp))
      have finalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirFinalIntegral
            (.atom .fullFinalBoltzmannIntegralEqualsPartitionFunction)
            (by rfl) (premises .reservoirFinalIntegral (by simp))
      have endpointCongruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirEndpointIntegralCongruence
            (.atom .fullEndpointBoltzmannIntegralCongruence)
            (by rfl)
            (premises .reservoirEndpointIntegralCongruence (by simp))
      have ratioDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirRatioDefinition
            (.atom .fullPartitionRatioDefinition) (by rfl)
            (premises .reservoirRatioDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .reservoirEndpointInvariant
          (.atom .fullPartitionRatioEndpointInvariant) (by rfl)
          (SwitchingFramework.endpoint_boltzmann_integrals_yield_partition_ratio_invariance
            context.framework initialFromPremises finalFromPremises
              ratioDefinitionFromPremises endpointCongruenceFromPremises)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .fullReservoirPartitionRatio
      fullReservoirPartitionRatioRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument fullReservoirPartitionRatioRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- Derive the full-space route's work and averaging inputs from coupled
Hamiltonian histories and actual Liouville transport. -/
theorem full_reservoir_route_from_actual_coupled_histories {n : Nat}
    (context : SemanticContext Configuration Protocol (HamiltonianWork.Phase n))
    (coupling : Protocol → SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : Protocol → HamiltonianWork.SwitchingHistory n)
    (represented : ∀ protocol, context.framework.RepresentsCoupledHamiltonianHistory protocol (coupling protocol) (history protocol))
    (decomposition : ∀ protocol, (coupling protocol).DescribesHamiltonian (history protocol).hamiltonian)
    (physical : ∀ protocol, (history protocol).RealizesSwitching)
    (canonical : ∀ protocol, context.framework.FullCanonicalInitialDensityEquation protocol)
    (liouville : ∀ protocol, context.framework.FullLiouvilleDensityTransportEquation protocol)
    (initialIntegral : ∀ protocol, context.framework.FullInitialBoltzmannIntegralEquation protocol)
    (finalIntegral : ∀ protocol, context.framework.FullFinalBoltzmannIntegralEquation protocol)
    (endpointCongruence : context.framework.FullEndpointBoltzmannIntegralCongruence)
    (ratio : ∀ protocol, context.framework.FullPartitionRatioDefinition protocol) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .fullReservoirPartitionRatio :=
  context.full_reservoir_partition_ratio_route_is_semantically_realized canonical
    (fun protocol => context.framework.actual_coupled_history_supplies_full_work_energy_equation protocol
      (coupling protocol) (history protocol) (represented protocol) (decomposition protocol) (physical protocol))
    liouville
    (fun protocol => context.framework.actual_full_liouville_transport_derives_the_work_integral protocol (liouville protocol))
    context.framework.actual_full_phase_integral_congruence context.framework.actual_full_phase_integral_scaling
    initialIntegral finalIntegral endpointCongruence ratio

/-- The weak-reservoir central-law route consumes the exact equation-(9)
route, then adds endpoint comparison and quasistatic weak-coupling transfer. -/
theorem physical_reservoir_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalReservoirRoute))
    (references :
      context.framework.HasQuasistaticReference)
    (referenceAverageCongruence :
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage protocol left =
            context.framework.ensembleAverage protocol right)
    (referenceAverageConstant :
      ∀ protocol (value : Real),
        context.framework.ensembleAverage protocol (fun _ => value) = value)
    (selectedConditions :
      context.framework.WeakReservoirConditions
        context.selectedReservoirProtocol)
    (sameEndpointSetup :
      context.framework.SameEndpointSetup
        context.selectedReservoirProtocol
          context.comparisonReservoirProtocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalReservoir := by
  have endpointSetupClaim :
      argument.ClaimHolds context.interpretAtom .sameFullEndpointSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .sameFullEndpointSetup
        (.atom .selectedProtocolsHaveSameFullEndpointSetup) (by rfl)
          sameEndpointSetup
  have referencesClaim :
      argument.ClaimHolds context.interpretAtom .quasistaticReferences :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .quasistaticReferences
        (.atom .quasistaticReferenceForEveryProtocol) (by rfl)
        references
  have referenceCongruenceClaim :
      argument.ClaimHolds
        context.interpretAtom .referenceAverageCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .referenceAverageCongruence
        (.atom .allProtocolAverageCongruence) (by rfl)
        referenceAverageCongruence
  have referenceConstantClaim :
      argument.ClaimHolds context.interpretAtom .referenceAverageConstant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .referenceAverageConstant
        (.atom .allProtocolAverageConstant) (by rfl)
        referenceAverageConstant
  have selectedConditionsClaim :
      argument.ClaimHolds context.interpretAtom .selectedReservoirConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectedReservoirConditions
        (.atom .selectedWeakReservoirConditions) (by rfl)
        selectedConditions
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        physicalReservoirRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifySameFullEndpointSetup, .derivePathRateIndependence,
        .stateQuasistaticReferences, .stateReferenceAverageCongruence,
        .stateReferenceAverageConstant,
        .deriveQuasistaticComparisonEquality,
        .deriveCentralWeakReservoirLaw,
        .instantiateSelectedReservoirConditions,
        .deriveSelectedReservoirEquality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifySameFullEndpointSetup
          .sameFullEndpointSetup stepIdsNodup (by decide) endpointSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePathRateIndependence
          [.reservoirPartitionRatio, .reservoirEndpointInvariant,
            .sameFullEndpointSetup]
          .pathRateIndependence stepIdsNodup (by decide)
      intro premises
      have fullRatioFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirPartitionRatio
            (.atom .fullExponentialAverageEqualsPartitionRatioEq9)
            (by rfl) (premises .reservoirPartitionRatio (by simp))
      have endpointInvariantFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirEndpointInvariant
            (.atom .fullPartitionRatioEndpointInvariant) (by rfl)
            (premises .reservoirEndpointInvariant (by simp))
      have endpointSetupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .sameFullEndpointSetup
            (.atom .selectedProtocolsHaveSameFullEndpointSetup) (by rfl)
            (premises .sameFullEndpointSetup (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .pathRateIndependence
          (.atom .exponentialWorkAverageIndependentOfPathAndRate)
          (by rfl)
          (SwitchingFramework.full_partition_ratio_identity_yields_path_rate_independence
            context.framework context.selectedReservoirProtocol
              context.comparisonReservoirProtocol fullRatioFromPremises
                endpointInvariantFromPremises endpointSetupFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateQuasistaticReferences
          .quasistaticReferences stepIdsNodup (by decide) referencesClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateReferenceAverageCongruence
          .referenceAverageCongruence stepIdsNodup (by decide)
            referenceCongruenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateReferenceAverageConstant
          .referenceAverageConstant stepIdsNodup (by decide)
            referenceConstantClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveQuasistaticComparisonEquality
          [.quasistaticReferences, .referenceAverageCongruence,
            .referenceAverageConstant]
          .quasistaticComparisonEquality stepIdsNodup (by decide)
      intro premises
      have referencesFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .quasistaticReferences
            (.atom .quasistaticReferenceForEveryProtocol) (by rfl)
            (premises .quasistaticReferences (by simp))
      have congruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .referenceAverageCongruence
            (.atom .allProtocolAverageCongruence) (by rfl)
            (premises .referenceAverageCongruence (by simp))
      have constantFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .referenceAverageConstant
            (.atom .allProtocolAverageConstant) (by rfl)
            (premises .referenceAverageConstant (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .quasistaticComparisonEquality
          (.atom .quasistaticComparisonEquality) (by rfl)
          (SwitchingFramework.quasistatic_references_yield_comparison_equality
            context.framework referencesFromPremises
              congruenceFromPremises constantFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCentralWeakReservoirLaw
          [.reservoirPartitionRatio, .reservoirEndpointInvariant,
            .quasistaticComparisonEquality]
          .centralWeakReservoirLaw stepIdsNodup (by decide)
      intro premises
      have fullRatioFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirPartitionRatio
            (.atom .fullExponentialAverageEqualsPartitionRatioEq9)
            (by rfl) (premises .reservoirPartitionRatio (by simp))
      have endpointInvariantFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirEndpointInvariant
            (.atom .fullPartitionRatioEndpointInvariant) (by rfl)
            (premises .reservoirEndpointInvariant (by simp))
      have comparisonFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .quasistaticComparisonEquality
            (.atom .quasistaticComparisonEquality) (by rfl)
            (premises .quasistaticComparisonEquality (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .centralWeakReservoirLaw
          (.atom .weakReservoirJarzynskiLaw) (by rfl)
          (SwitchingFramework.full_partition_ratio_and_quasistatic_comparison_yield_jarzynski_law
            context.framework fullRatioFromPremises
              endpointInvariantFromPremises comparisonFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .instantiateSelectedReservoirConditions
          .selectedReservoirConditions stepIdsNodup (by decide)
            selectedConditionsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSelectedReservoirEquality
          [.centralWeakReservoirLaw, .selectedReservoirConditions]
          .selectedReservoirEquality stepIdsNodup (by decide)
      intro premises
      have lawFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralWeakReservoirLaw
            (.atom .weakReservoirJarzynskiLaw) (by rfl)
            (premises .centralWeakReservoirLaw (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .selectedReservoirConditions
            (.atom .selectedWeakReservoirConditions) (by rfl)
            (premises .selectedReservoirConditions (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .selectedReservoirEquality
          (.atom .selectedReservoirJarzynskiEquality) (by rfl)
          (lawFromPremises _ conditionsFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .physicalReservoir
        physicalReservoirRoute (by rfl) (by decide)
          dependencies stepsSound
            (by rfl) (by rfl) (by rfl)

/--
The paper's later direct weak-coupling reduction is a second route to the
central law, distinct from the quasistatic-transfer derivation above.
-/
theorem direct_weak_coupling_reduction_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          directWeakCouplingReductionRoute))
    (weakReduction :
      ∀ protocol,
        context.framework.WeakCouplingPartitionReduction protocol)
    (partition :
      ∀ protocol,
        context.framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directWeakCouplingReduction := by
  have reductionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .weakCouplingReduction
        (.atom .weakCouplingPartitionReductionRule) (by rfl)
        weakReduction
  have partitionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .endpointPartitionRelation
        (.atom .endpointPartitionRelationRule) (by rfl) partition
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        directWeakCouplingReductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakCouplingReduction, .stateEndpointPartitionRelation,
        .deriveDirectReductionLaw]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateWeakCouplingReduction
          .weakCouplingReduction stepIdsNodup (by decide) reductionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateEndpointPartitionRelation
          .endpointPartitionRelation stepIdsNodup (by decide)
            partitionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDirectReductionLaw
          [.reservoirPartitionRatio, .weakCouplingReduction,
            .endpointPartitionRelation]
          .directReductionLaw stepIdsNodup (by decide)
      intro premises
      have fullRatioFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .reservoirPartitionRatio
            (.atom .fullExponentialAverageEqualsPartitionRatioEq9)
            (by rfl) (premises .reservoirPartitionRatio (by simp))
      have reductionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakCouplingReduction
            (.atom .weakCouplingPartitionReductionRule) (by rfl)
            (premises .weakCouplingReduction (by simp))
      have partitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .endpointPartitionRelation
            (.atom .endpointPartitionRelationRule) (by rfl)
            (premises .endpointPartitionRelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .directReductionLaw
          (.atom .directWeakCouplingJarzynskiLaw) (by rfl)
          (SwitchingFramework.weakly_coupled_reservoir_law_from_full_partition_ratio
            context.framework fullRatioFromPremises
              reductionFromPremises partitionFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .directWeakCouplingReduction
        directWeakCouplingReductionRoute (by rfl) (by decide)
          dependencies stepsSound
            (by rfl) (by rfl) (by rfl)

/-- The slow-switching route recovers thermodynamic integration, eq. (4). -/
theorem quasistatic_limit_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasistaticLimitRoute))
    (conditions :
      context.framework.WeakReservoirConditions
        context.quasistaticProtocol)
    (quasistatic :
      context.framework.quasistaticSwitching context.quasistaticProtocol)
    (workFormula :
      context.framework.QuasistaticWorkFormula
        context.quasistaticProtocol)
    (averageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage
              context.quasistaticProtocol left =
            context.framework.ensembleAverage
              context.quasistaticProtocol right)
    (averageConstant :
      ∀ value : Real,
        context.framework.ensembleAverage context.quasistaticProtocol
            (fun _ => value) = value) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasistaticLimit := by
  have conditionsClaim :
      argument.ClaimHolds context.interpretAtom .slowConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowConditions
        (.atom .quasistaticWeakReservoirConditions) (by rfl) conditions
  have regimeClaim :
      argument.ClaimHolds context.interpretAtom .slowRegime :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowRegime
        (.atom .quasistaticSwitching) (by rfl) quasistatic
  have workClaim :
      argument.ClaimHolds context.interpretAtom .slowWorkFormula :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowWorkFormula
        (.atom .quasistaticWorkFormula) (by rfl) workFormula
  have congruenceClaim :
      argument.ClaimHolds context.interpretAtom .slowAverageCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowAverageCongruence
        (.atom .averageRespectsPointwiseEquality) (by rfl)
        averageCongruence
  have constantClaim :
      argument.ClaimHolds context.interpretAtom .slowAverageConstant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowAverageConstant
        (.atom .averageOfConstant) (by rfl) averageConstant
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasistaticLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.instantiateSlowConditions, .deriveSlowEquality,
        .takeQuasistaticLimit, .stateQuasistaticWorkFormula,
        .stateSlowAverageCongruence, .stateSlowAverageConstant,
        .deriveThermodynamicIntegrationIdentity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .instantiateSlowConditions
          .slowConditions stepIdsNodup (by decide) conditionsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSlowEquality
          [.centralWeakReservoirLaw, .slowConditions]
          .slowEquality stepIdsNodup (by decide)
      intro premises
      have lawFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralWeakReservoirLaw
            (.atom .weakReservoirJarzynskiLaw) (by rfl)
            (premises .centralWeakReservoirLaw (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowConditions
            (.atom .quasistaticWeakReservoirConditions) (by rfl)
            (premises .slowConditions (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .slowEquality
          (.atom .quasistaticJarzynskiEquality) (by rfl)
          (lawFromPremises _ conditionsFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .takeQuasistaticLimit
          .slowRegime stepIdsNodup (by decide) regimeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateQuasistaticWorkFormula
          .slowWorkFormula stepIdsNodup (by decide) workClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSlowAverageCongruence
          .slowAverageCongruence stepIdsNodup (by decide)
            congruenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSlowAverageConstant
          .slowAverageConstant stepIdsNodup (by decide) constantClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveThermodynamicIntegrationIdentity
          [.slowEquality, .slowConditions, .slowRegime, .slowWorkFormula,
            .slowAverageCongruence, .slowAverageConstant]
          .thermodynamicIntegrationIdentity stepIdsNodup (by decide)
      intro premises
      have equalityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowEquality
            (.atom .quasistaticJarzynskiEquality) (by rfl)
            (premises .slowEquality (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowConditions
            (.atom .quasistaticWeakReservoirConditions) (by rfl)
            (premises .slowConditions (by simp))
      have regimeFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowRegime
            (.atom .quasistaticSwitching) (by rfl)
            (premises .slowRegime (by simp))
      have workFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowWorkFormula
            (.atom .quasistaticWorkFormula) (by rfl)
            (premises .slowWorkFormula (by simp))
      have congruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowAverageCongruence
            (.atom .averageRespectsPointwiseEquality) (by rfl)
            (premises .slowAverageCongruence (by simp))
      have constantFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowAverageConstant
            (.atom .averageOfConstant) (by rfl)
            (premises .slowAverageConstant (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .thermodynamicIntegrationIdentity
          (.atom .thermodynamicIntegrationIdentityEq4) (by rfl)
          (SwitchingFramework.quasistatic_limit_recovers_thermodynamic_integration
            context.framework context.quasistaticProtocol
              conditionsFromPremises.1
              regimeFromPremises workFromPremises congruenceFromPremises
                constantFromPremises equalityFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .quasistaticLimit
        quasistaticLimitRoute (by rfl) (by decide)
          dependencies stepsSound
            (by rfl) (by rfl) (by rfl)

/-- The instantaneous-switching route recovers eq. (5). -/
theorem sudden_limit_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds suddenLimitRoute))
    (conditions :
      context.framework.WeakReservoirConditions context.suddenProtocol)
    (instantaneous :
      context.framework.instantaneousSwitching context.suddenProtocol)
    (hardWallExcluded :
      context.framework.hardWallSuddenLimitExcluded context.suddenProtocol)
    (workFormula :
      context.framework.SuddenWorkFormula context.suddenProtocol)
    (averageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage context.suddenProtocol left =
            context.framework.ensembleAverage
              context.suddenProtocol right) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suddenLimit := by
  have conditionsClaim :
      argument.ClaimHolds context.interpretAtom .suddenConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .suddenConditions
        (.atom .suddenWeakReservoirConditions) (by rfl) conditions
  have regimeClaim :
      argument.ClaimHolds context.interpretAtom .suddenRegime :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .suddenRegime
        (.atom .instantaneousSwitching) (by rfl) instantaneous
  have hardWallClaim :
      argument.ClaimHolds context.interpretAtom .hardWallScope :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .hardWallScope
        (.atom .hardWallExceptionExcluded) (by rfl) hardWallExcluded
  have workClaim :
      argument.ClaimHolds context.interpretAtom .suddenWorkFormula :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .suddenWorkFormula
        (.atom .suddenWorkFormula) (by rfl) workFormula
  have averageCongruenceClaim :
      argument.ClaimHolds context.interpretAtom .suddenAverageCongruence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .suddenAverageCongruence
        (.atom .suddenAverageRespectsPointwiseEquality) (by rfl)
        averageCongruence
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom suddenLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.instantiateSuddenConditions, .deriveSuddenEquality,
        .takeInstantaneousLimit, .excludeHardWallException,
        .stateSuddenWorkFormula, .stateSuddenAverageCongruence,
        .deriveFreeEnergyPerturbationIdentity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .instantiateSuddenConditions
          .suddenConditions stepIdsNodup (by decide) conditionsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSuddenEquality
          [.centralWeakReservoirLaw, .suddenConditions]
          .suddenEquality stepIdsNodup (by decide)
      intro premises
      have lawFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralWeakReservoirLaw
            (.atom .weakReservoirJarzynskiLaw) (by rfl)
            (premises .centralWeakReservoirLaw (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenConditions
            (.atom .suddenWeakReservoirConditions) (by rfl)
            (premises .suddenConditions (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .suddenEquality
          (.atom .suddenJarzynskiEquality) (by rfl)
          (lawFromPremises _ conditionsFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .takeInstantaneousLimit
          .suddenRegime stepIdsNodup (by decide) regimeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .excludeHardWallException
          .hardWallScope stepIdsNodup (by decide) hardWallClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSuddenWorkFormula
          .suddenWorkFormula stepIdsNodup (by decide) workClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSuddenAverageCongruence
          .suddenAverageCongruence stepIdsNodup (by decide)
            averageCongruenceClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveFreeEnergyPerturbationIdentity
          [.suddenEquality, .suddenConditions, .suddenRegime,
            .hardWallScope, .suddenWorkFormula,
            .suddenAverageCongruence]
          .freeEnergyPerturbationIdentity stepIdsNodup (by decide)
      intro premises
      have equalityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenEquality
            (.atom .suddenJarzynskiEquality) (by rfl)
            (premises .suddenEquality (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenConditions
            (.atom .suddenWeakReservoirConditions) (by rfl)
            (premises .suddenConditions (by simp))
      have regimeFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenRegime
            (.atom .instantaneousSwitching) (by rfl)
            (premises .suddenRegime (by simp))
      have hardWallFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .hardWallScope
            (.atom .hardWallExceptionExcluded) (by rfl)
            (premises .hardWallScope (by simp))
      have workFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenWorkFormula
            (.atom .suddenWorkFormula) (by rfl)
            (premises .suddenWorkFormula (by simp))
      have averageCongruenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .suddenAverageCongruence
            (.atom .suddenAverageRespectsPointwiseEquality) (by rfl)
            (premises .suddenAverageCongruence (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .freeEnergyPerturbationIdentity
          (.atom .freeEnergyPerturbationIdentityEq5) (by rfl)
          (SwitchingFramework.sudden_limit_recovers_free_energy_perturbation
            context.framework context.suddenProtocol
              (ne_of_gt conditionsFromPremises.1)
              regimeFromPremises hardWallFromPremises workFromPremises
                averageCongruenceFromPremises equalityFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .suddenLimit suddenLimitRoute
        (by rfl) (by decide) dependencies stepsSound
          (by rfl) (by rfl) (by rfl)

/--
The ensemble-consequence route derives eq. (1), nonnegative dissipated work,
and the conditional Gaussian fluctuation-dissipation relation.
-/
theorem ensemble_consequences_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ensembleConsequencesRoute))
    (conditions :
      context.framework.WeakReservoirConditions
        context.consequenceProtocol)
    (meanDefinition :
      context.framework.MeanWorkDefinition context.consequenceProtocol)
    (varianceDefinition :
      context.framework.WorkVarianceDefinition context.consequenceProtocol)
    (jensen :
      context.framework.ExponentialJensenBound context.consequenceProtocol)
    (gaussian :
      context.framework.gaussianWorkDistribution context.consequenceProtocol)
    (cumulants :
      context.framework.cumulantExpansionValid context.consequenceProtocol)
    (gaussianCalculation :
      context.framework.GaussianCumulantCalculation
        context.consequenceProtocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleConsequences := by
  have conditionsClaim :
      argument.ClaimHolds context.interpretAtom .consequenceConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .consequenceConditions
        (.atom .consequenceWeakReservoirConditions) (by rfl) conditions
  have meanDefinitionClaim :
      argument.ClaimHolds context.interpretAtom .meanWorkDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .meanWorkDefinition
        (.atom .meanWorkIsEnsembleAverage) (by rfl) meanDefinition
  have varianceDefinitionClaim :
      argument.ClaimHolds context.interpretAtom .workVarianceDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .workVarianceDefinition
        (.atom .workVarianceIsEnsembleVariance) (by rfl) varianceDefinition
  have jensenClaim :
      argument.ClaimHolds context.interpretAtom .jensenBound :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .jensenBound
        (.atom .exponentialJensenBound) (by rfl) jensen
  have gaussianClaim :
      argument.ClaimHolds context.interpretAtom .gaussianDistribution :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .gaussianDistribution
        (.atom .gaussianWorkDistribution) (by rfl) gaussian
  have cumulantClaim :
      argument.ClaimHolds context.interpretAtom .cumulantExpansion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .cumulantExpansion
        (.atom .cumulantExpansionValid) (by rfl) cumulants
  have calculationClaim :
      argument.ClaimHolds context.interpretAtom .gaussianCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .gaussianCalculation
        (.atom .gaussianCumulantCalculation) (by rfl)
        gaussianCalculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        ensembleConsequencesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.instantiateConsequenceConditions, .deriveConsequenceEquality,
        .defineMeanWork, .defineWorkVariance, .invokeExponentialJensenBound,
        .deriveMeanWorkBound, .deriveNonnegativeDissipation,
        .assumeGaussianDistribution, .invokeCumulantExpansion,
        .stateGaussianCalculation,
        .deriveFluctuationDissipationRelation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .instantiateConsequenceConditions
          .consequenceConditions stepIdsNodup (by decide)
            conditionsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConsequenceEquality
          [.centralWeakReservoirLaw, .consequenceConditions]
          .consequenceEquality stepIdsNodup (by decide)
      intro premises
      have lawFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralWeakReservoirLaw
            (.atom .weakReservoirJarzynskiLaw) (by rfl)
            (premises .centralWeakReservoirLaw (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .consequenceConditions
            (.atom .consequenceWeakReservoirConditions) (by rfl)
            (premises .consequenceConditions (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .consequenceEquality
          (.atom .consequenceJarzynskiEquality) (by rfl)
          (lawFromPremises _ conditionsFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineMeanWork
          .meanWorkDefinition stepIdsNodup (by decide)
            meanDefinitionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineWorkVariance
          .workVarianceDefinition stepIdsNodup (by decide) varianceDefinitionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .invokeExponentialJensenBound
          .jensenBound stepIdsNodup (by decide) jensenClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMeanWorkBound
          [.consequenceEquality, .consequenceConditions,
            .meanWorkDefinition, .jensenBound]
          .meanWorkBound
          stepIdsNodup (by decide)
      intro premises
      have equalityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .consequenceEquality
            (.atom .consequenceJarzynskiEquality) (by rfl)
            (premises .consequenceEquality (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .consequenceConditions
            (.atom .consequenceWeakReservoirConditions) (by rfl)
            (premises .consequenceConditions (by simp))
      have jensenFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .jensenBound
            (.atom .exponentialJensenBound) (by rfl)
            (premises .jensenBound (by simp))
      have meanDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .meanWorkDefinition
            (.atom .meanWorkIsEnsembleAverage) (by rfl)
            (premises .meanWorkDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .meanWorkBound
          (.atom .meanWorkBoundEq1) (by rfl)
          (SwitchingFramework.jarzynski_and_jensen_imply_mean_work_bound
            context.framework context.consequenceProtocol
              conditionsFromPremises.1
              equalityFromPremises meanDefinitionFromPremises
                jensenFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonnegativeDissipation
          [.meanWorkBound]
          .nonnegativeDissipation stepIdsNodup (by decide)
      intro premises
      have boundFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .meanWorkBound
            (.atom .meanWorkBoundEq1) (by rfl)
            (premises .meanWorkBound (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nonnegativeDissipation
          (.atom .dissipatedWorkNonnegative) (by rfl)
          (SwitchingFramework.mean_work_bound_gives_nonnegative_dissipated_work
            context.framework context.consequenceProtocol
              boundFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeGaussianDistribution
          .gaussianDistribution stepIdsNodup (by decide) gaussianClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .invokeCumulantExpansion
          .cumulantExpansion stepIdsNodup (by decide) cumulantClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGaussianCalculation
          .gaussianCalculation stepIdsNodup (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveFluctuationDissipationRelation
          [.consequenceEquality, .consequenceConditions,
            .meanWorkDefinition, .workVarianceDefinition,
            .gaussianDistribution, .cumulantExpansion,
            .gaussianCalculation]
          .fluctuationDissipationRelation stepIdsNodup (by decide)
      intro premises
      have equalityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .consequenceEquality
            (.atom .consequenceJarzynskiEquality) (by rfl)
            (premises .consequenceEquality (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .consequenceConditions
            (.atom .consequenceWeakReservoirConditions) (by rfl)
            (premises .consequenceConditions (by simp))
      have meanDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .meanWorkDefinition
            (.atom .meanWorkIsEnsembleAverage) (by rfl)
            (premises .meanWorkDefinition (by simp))
      have gaussianFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gaussianDistribution
            (.atom .gaussianWorkDistribution) (by rfl)
            (premises .gaussianDistribution (by simp))
      have varianceDefinitionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .workVarianceDefinition
            (.atom .workVarianceIsEnsembleVariance) (by rfl)
            (premises .workVarianceDefinition (by simp))
      have cumulantsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .cumulantExpansion
            (.atom .cumulantExpansionValid) (by rfl)
            (premises .cumulantExpansion (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gaussianCalculation
            (.atom .gaussianCumulantCalculation) (by rfl)
            (premises .gaussianCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .fluctuationDissipationRelation
          (.atom .gaussianFluctuationDissipationRelationEq12)
          (by rfl)
          (SwitchingFramework.jarzynski_and_gaussian_cumulants_give_fluctuation_dissipation_relation
            context.framework context.consequenceProtocol
              conditionsFromPremises.1 equalityFromPremises
                meanDefinitionFromPremises varianceDefinitionFromPremises gaussianFromPremises
                  cumulantsFromPremises calculationFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .ensembleConsequences
        ensembleConsequencesRoute (by rfl) (by decide)
          dependencies stepsSound
            (by rfl) (by rfl) (by rfl)

/-- The Nosé-Hoover and Metropolis calculations remain separate extensions. -/
theorem thermostat_extensions_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (noseDynamics :
      context.framework.noseHooverDynamics context.noseHooverProtocol)
    (noseCanonical :
      context.framework.noseHooverCanonicalInitialDensity
        context.noseHooverProtocol)
    (noseDensity :
      context.framework.noseHooverDensityEvolutionEquation
        context.noseHooverProtocol)
    (noseWork :
      context.framework.noseHooverAccumulatedWorkEquation
        context.noseHooverProtocol)
    (noseCalculation :
      context.framework.NoseHooverPhaseSpaceCalculation
        context.noseHooverProtocol)
    (metropolisDynamics :
      context.framework.metropolisDynamics context.metropolisProtocol)
    (metropolisCanonical :
      context.framework.metropolisCanonicalInitialDistribution
        context.metropolisProtocol)
    (metropolisWork :
      context.framework.discreteWorkSumDefinition context.metropolisProtocol)
    (metropolisCalculation :
      context.framework.MetropolisCalculation context.metropolisProtocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermostatExtensions := by
  have noseDynamicsClaim :
      argument.ClaimHolds context.interpretAtom .noseHooverEquations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noseHooverEquations
        (.atom .noseHooverDynamics) (by rfl) noseDynamics
  have noseCanonicalClaim :
      argument.ClaimHolds context.interpretAtom .noseHooverPreparation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noseHooverPreparation
        (.atom .noseHooverCanonicalInitialDensityEq15) (by rfl)
        noseCanonical
  have noseDensityClaim :
      argument.ClaimHolds context.interpretAtom .noseHooverDensityEquation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noseHooverDensityEquation
        (.atom .noseHooverDensityEvolutionEq16) (by rfl) noseDensity
  have noseWorkClaim :
      argument.ClaimHolds context.interpretAtom .noseHooverWorkEquation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noseHooverWorkEquation
        (.atom .noseHooverAccumulatedWorkEq17) (by rfl) noseWork
  have noseCalculationClaim :
      argument.ClaimHolds context.interpretAtom .noseHooverCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noseHooverCalculation
        (.atom .noseHooverPhaseSpaceCalculation) (by rfl)
        noseCalculation
  have metropolisDynamicsClaim :
      argument.ClaimHolds context.interpretAtom .metropolisEquations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .metropolisEquations
        (.atom .metropolisDynamics) (by rfl) metropolisDynamics
  have metropolisCanonicalClaim :
      argument.ClaimHolds context.interpretAtom .metropolisPreparation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .metropolisPreparation
        (.atom .metropolisCanonicalPreparation) (by rfl)
        metropolisCanonical
  have metropolisWorkClaim :
      argument.ClaimHolds context.interpretAtom .metropolisWorkDefinition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .metropolisWorkDefinition
        (.atom .metropolisDiscreteWorkSum) (by rfl) metropolisWork
  have metropolisCalculationClaim :
      argument.ClaimHolds
        context.interpretAtom .metropolisCalculationOutput :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .metropolisCalculationOutput
        (.atom .metropolisCalculation) (by rfl) metropolisCalculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermostatExtensionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNoseHooverDynamics, .prepareNoseHooverEnsemble,
        .deriveNoseHooverDensityEvolution,
        .deriveNoseHooverWorkEquation,
        .stateNoseHooverCalculation, .concludeNoseHooverEquality,
        .stateMetropolisDynamics, .prepareMetropolisEnsemble,
        .defineMetropolisWorkSum, .stateMetropolisCalculation,
        .concludeMetropolisEquality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateNoseHooverDynamics
          .noseHooverEquations stepIdsNodup (by decide)
            noseDynamicsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .prepareNoseHooverEnsemble
          .noseHooverPreparation stepIdsNodup (by decide)
            noseCanonicalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .deriveNoseHooverDensityEvolution
          .noseHooverDensityEquation stepIdsNodup (by decide)
            noseDensityClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .deriveNoseHooverWorkEquation
          .noseHooverWorkEquation stepIdsNodup (by decide)
            noseWorkClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateNoseHooverCalculation
          .noseHooverCalculation stepIdsNodup (by decide)
            noseCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeNoseHooverEquality
          [.noseHooverEquations, .noseHooverPreparation,
            .noseHooverDensityEquation, .noseHooverWorkEquation,
            .noseHooverCalculation]
          .noseHooverEquality stepIdsNodup (by decide)
      intro premises
      have dynamicsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noseHooverEquations
            (.atom .noseHooverDynamics) (by rfl)
            (premises .noseHooverEquations (by simp))
      have canonicalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noseHooverPreparation
            (.atom .noseHooverCanonicalInitialDensityEq15) (by rfl)
            (premises .noseHooverPreparation (by simp))
      have densityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noseHooverDensityEquation
            (.atom .noseHooverDensityEvolutionEq16) (by rfl)
            (premises .noseHooverDensityEquation (by simp))
      have workFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noseHooverWorkEquation
            (.atom .noseHooverAccumulatedWorkEq17) (by rfl)
            (premises .noseHooverWorkEquation (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noseHooverCalculation
            (.atom .noseHooverPhaseSpaceCalculation) (by rfl)
            (premises .noseHooverCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .noseHooverEquality
          (.atom .noseHooverJarzynskiEqualityWithoutWeakCoupling)
          (by rfl)
          (SwitchingFramework.nose_hoover_switching_yields_jarzynski_without_weak_coupling
            context.framework context.noseHooverProtocol
              dynamicsFromPremises canonicalFromPremises
                densityFromPremises workFromPremises
                  calculationFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateMetropolisDynamics
          .metropolisEquations stepIdsNodup (by decide)
            metropolisDynamicsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .prepareMetropolisEnsemble
          .metropolisPreparation stepIdsNodup (by decide)
            metropolisCanonicalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineMetropolisWorkSum
          .metropolisWorkDefinition stepIdsNodup (by decide)
            metropolisWorkClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateMetropolisCalculation
          .metropolisCalculationOutput stepIdsNodup (by decide)
            metropolisCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeMetropolisEquality
          [.metropolisEquations, .metropolisPreparation,
            .metropolisWorkDefinition, .metropolisCalculationOutput]
          .metropolisEquality stepIdsNodup (by decide)
      intro premises
      have dynamicsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .metropolisEquations
            (.atom .metropolisDynamics) (by rfl)
            (premises .metropolisEquations (by simp))
      have canonicalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .metropolisPreparation
            (.atom .metropolisCanonicalPreparation) (by rfl)
            (premises .metropolisPreparation (by simp))
      have workFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .metropolisWorkDefinition
            (.atom .metropolisDiscreteWorkSum) (by rfl)
            (premises .metropolisWorkDefinition (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .metropolisCalculationOutput
            (.atom .metropolisCalculation) (by rfl)
            (premises .metropolisCalculationOutput (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .metropolisEquality
          (.atom .metropolisJarzynskiEquality) (by rfl)
          (SwitchingFramework.metropolis_switching_yields_jarzynski
            context.framework context.metropolisProtocol
              dynamicsFromPremises canonicalFromPremises
                workFromPremises calculationFromPremises)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .thermostatExtensions
      thermostatExtensionsRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument thermostatExtensionsRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/--
The practical-scope route separates exact validity from reliable finite
sampling when rare low-work realizations dominate the exponential average.
-/
theorem practical_scope_route_is_semantically_realized
    (context :
      SemanticContext Configuration Protocol Realization)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds practicalScopeRoute))
    (conditions :
      context.framework.WeakReservoirConditions context.practicalProtocol)
    (samplingDomain : context.practicalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.practicalProtocol))
    (largeFluctuations :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol))
    (largeFluctuationBridge :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol) →
        context.practicalSampling.RareLowWorkDominance
        context.framework.beta (context.framework.work context.practicalProtocol))
    (samplingRiskAssessment :
      context.framework.RareEventSamplingRiskAssessment
        context.practicalProtocol context.practicalSampling) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalScope := by
  have conditionsClaim :
      argument.ClaimHolds context.interpretAtom .practicalConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .practicalConditions
        (.atom .practicalWeakReservoirConditions) (by rfl) conditions
  have samplingDomainClaim : argument.ClaimHolds context.interpretAtom .practicalSamplingDomain :=
    PaperArgument.claimHolds_of_formula argument context.interpretAtom .practicalSamplingDomain
      (.atom .practicalSamplingDomain) (by rfl) samplingDomain
  have largeConditionClaim :
      argument.ClaimHolds context.interpretAtom .largeFluctuationCondition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .largeFluctuationCondition
        (.atom .largeFluctuationsComparedWithThermalScale) (by rfl)
        largeFluctuations
  have bridgeClaim :
      argument.ClaimHolds context.interpretAtom .largeFluctuationBridge :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .largeFluctuationBridge
        (.atom .largeFluctuationsProduceRareEventDominance)
        (by rfl) largeFluctuationBridge
  have obstructionClaim :
      argument.ClaimHolds context.interpretAtom .samplingRiskAssessment :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .samplingRiskAssessment
        (.atom .rareEventBudgetRiskAssessment) (by rfl)
        samplingRiskAssessment
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom practicalScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.instantiatePracticalConditions, .derivePracticalEquality,
        .specifyPracticalSamplingDomain,
        .stateLargeFluctuationCondition, .stateLargeFluctuationBridge,
        .inferRareEventDominance, .stateSamplingRiskAssessment,
        .concludeBudgetLimitedSampling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .instantiatePracticalConditions
          .practicalConditions stepIdsNodup (by decide) conditionsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePracticalEquality
          [.centralWeakReservoirLaw, .practicalConditions]
          .practicalEquality stepIdsNodup (by decide)
      intro premises
      have lawFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralWeakReservoirLaw
            (.atom .weakReservoirJarzynskiLaw) (by rfl)
            (premises .centralWeakReservoirLaw (by simp))
      have conditionsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .practicalConditions
            (.atom .practicalWeakReservoirConditions) (by rfl)
            (premises .practicalConditions (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .practicalEquality
          (.atom .practicalJarzynskiEquality) (by rfl)
          (lawFromPremises _ conditionsFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifyPracticalSamplingDomain
          .practicalSamplingDomain stepIdsNodup (by decide) samplingDomainClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateLargeFluctuationCondition
          .largeFluctuationCondition stepIdsNodup (by decide)
            largeConditionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateLargeFluctuationBridge
          .largeFluctuationBridge stepIdsNodup (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferRareEventDominance
          [.largeFluctuationCondition, .largeFluctuationBridge]
          .rareEventDominance
          stepIdsNodup (by decide)
      intro premises
      have conditionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .largeFluctuationCondition
            (.atom .largeFluctuationsComparedWithThermalScale)
            (by rfl) (premises .largeFluctuationCondition (by simp))
      have bridgeFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .largeFluctuationBridge
            (.atom .largeFluctuationsProduceRareEventDominance)
            (by rfl) (premises .largeFluctuationBridge (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .rareEventDominance
          (.atom .rareEventDominance) (by rfl)
          (bridgeFromPremises conditionFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSamplingRiskAssessment
          .samplingRiskAssessment stepIdsNodup (by decide) obstructionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .concludeBudgetLimitedSampling
          [.practicalSamplingDomain, .rareEventDominance, .samplingRiskAssessment]
          .budgetLimitedSampling stepIdsNodup (by decide)
      intro premises
      have domainFromPremises :=
        PaperArgument.formula_eval_of_claimHolds argument context.interpretAtom .practicalSamplingDomain
          (.atom .practicalSamplingDomain) (by rfl) (premises .practicalSamplingDomain (by simp))
      have rareFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rareEventDominance
            (.atom .rareEventDominance) (by rfl)
            (premises .rareEventDominance (by simp))
      have obstructionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .samplingRiskAssessment
            (.atom .rareEventBudgetRiskAssessment)
            (by rfl) (premises .samplingRiskAssessment (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .budgetLimitedSampling
          (.atom .budgetLimitedSampling) (by rfl)
          (context.framework.rare_event_risk_bounds_obstruct_only_sampling_within_the_declared_budget
            context.practicalProtocol context.practicalSampling domainFromPremises rareFromPremises obstructionFromPremises)
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .practicalScope practicalScopeRoute
        (by rfl) (by decide) dependencies stepsSound
          (by rfl) (by rfl) (by rfl)

/-- The p. 9 estimator limit uses the numerical-thermostat identity and a
separate repeated-sampling convergence input, with no rare-event premise. -/
theorem finite_sampling_consistency_route_is_semantically_realized
    (context : SemanticContext Configuration Protocol Realization)
    (dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds finiteSamplingConsistencyRoute))
    (domain : context.computationalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.metropolisProtocol))
    (calculation : context.framework.ExponentialSamplingConsistencyCalculation
      context.metropolisProtocol context.computationalSampling) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .finiteSamplingConsistency := by
  have domainClaim : argument.ClaimHolds context.interpretAtom .computationalSamplingDomain :=
    PaperArgument.claimHolds_of_formula argument context.interpretAtom .computationalSamplingDomain
      (.atom .computationalSamplingDomain) (by rfl) domain
  have calculationClaim : argument.ClaimHolds context.interpretAtom .samplingConsistencyCalculation :=
    PaperArgument.claimHolds_of_formula argument context.interpretAtom .samplingConsistencyCalculation
      (.atom .exponentialSamplingConsistencyCalculation) (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound : argument.StepsSound context.interpretAtom finiteSamplingConsistencyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specifyComputationalSamplingDomain, .stateSamplingConsistencyCalculation,
        .deriveExponentialSampleMeanConsistency, .deriveFreeEnergySamplingConsistency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup argument context.interpretAtom
        .specifyComputationalSamplingDomain .computationalSamplingDomain stepIdsNodup (by decide) domainClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup argument context.interpretAtom
        .stateSamplingConsistencyCalculation .samplingConsistencyCalculation stepIdsNodup (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup argument context.interpretAtom
        .deriveExponentialSampleMeanConsistency [.computationalSamplingDomain, .samplingConsistencyCalculation]
        .exponentialSampleMeanConsistency stepIdsNodup (by decide)
      intro premises
      have domainFromPremises := PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .computationalSamplingDomain (.atom .computationalSamplingDomain)
        (by rfl) (premises .computationalSamplingDomain (by simp))
      have calculationFromPremises := PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .samplingConsistencyCalculation (.atom .exponentialSamplingConsistencyCalculation)
        (by rfl) (premises .samplingConsistencyCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula argument context.interpretAtom .exponentialSampleMeanConsistency
        (.atom .exponentialSampleMeanConsistent) (by rfl) (calculationFromPremises domainFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup argument context.interpretAtom
        .deriveFreeEnergySamplingConsistency [.metropolisEquality, .computationalSamplingDomain, .exponentialSampleMeanConsistency]
        .freeEnergySamplingConsistency stepIdsNodup (by decide)
      intro premises
      have equalityFromPremises := PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .metropolisEquality (.atom .metropolisJarzynskiEquality)
        (by rfl) (premises .metropolisEquality (by simp))
      have domainFromPremises := PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .computationalSamplingDomain (.atom .computationalSamplingDomain)
        (by rfl) (premises .computationalSamplingDomain (by simp))
      have meanFromPremises := PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .exponentialSampleMeanConsistency (.atom .exponentialSampleMeanConsistent)
        (by rfl) (premises .exponentialSampleMeanConsistency (by simp))
      exact PaperArgument.claimHolds_of_formula argument context.interpretAtom .freeEnergySamplingConsistency
        (.atom .freeEnergyEstimatorConsistent) (by rfl)
        (context.computationalSampling.consistency_of_the_exponential_mean_transfers_through_the_logarithm
          context.framework.beta (context.framework.FreeEnergyDifference context.metropolisProtocol)
          (context.framework.work context.metropolisProtocol) domainFromPremises.1 equalityFromPremises meanFromPremises)
  exact RoutedArgument.routeSemanticallyCertified_of_certified_dependencies routedArgument context.interpretAtom
    .finiteSamplingConsistency finiteSamplingConsistencyRoute (by rfl) (by decide) dependencies stepsSound
    (by rfl) (by rfl) (by rfl)

/--
Every route certificate is built from the paper's raw physical, mathematical,
approximation, and interpretive hypotheses in source dependency order.
-/
theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext Configuration Protocol Realization)
    (isolatedSetup :
      context.framework.finiteClassicalSystem context.isolatedProtocol ∧
        context.framework.admissibleSwitchingProtocol
          context.isolatedProtocol ∧
        context.framework.classicalRegime context.isolatedProtocol)
    (isolatedBetaPositive : 0 < context.framework.beta)
    (isolatedWorkDefinition :
      context.framework.workDefinedByGeneralizedForceIntegral
        context.isolatedProtocol)
    (isolatedCanonical :
      context.framework.canonicalInitialPreparation context.isolatedProtocol)
    (isolatedCanonicalEquation :
      context.framework.CanonicalInitialDensityEquation
        context.isolatedProtocol)
    (isolatedDynamics :
      context.framework.isolatedHamiltonianEvolution
        context.isolatedProtocol)
    (isolatedWorkEnergy :
      context.framework.WorkEnergyDifferenceEquation context.isolatedProtocol)
    (isolatedLiouville :
      context.framework.LiouvilleDensityTransportEquation
        context.isolatedProtocol)
    (isolatedAverageIntegral :
      context.framework.ExponentialAveragePhaseIntegralEquation
        context.isolatedProtocol)
    (isolatedIntegralCongruence :
      context.framework.PhaseSpaceIntegralCongruence
        context.isolatedProtocol)
    (isolatedIntegralScaling :
      context.framework.PhaseSpaceIntegralScaling context.isolatedProtocol)
    (isolatedFinalIntegral :
      context.framework.FinalBoltzmannIntegralEquation
        context.isolatedProtocol)
    (isolatedRatioDefinition :
      context.framework.SystemPartitionRatioDefinition
        context.isolatedProtocol)
    (isolatedPartition :
      context.framework.SystemPartitionRatioEncodesFreeEnergy
        context.isolatedProtocol)
    (fullCanonical :
      ∀ protocol,
        context.framework.FullCanonicalInitialDensityEquation protocol)
    (fullWorkEnergy :
      ∀ protocol,
        context.framework.FullWorkEnergyDifferenceEquation protocol)
    (fullLiouville :
      ∀ protocol,
        context.framework.FullLiouvilleDensityTransportEquation protocol)
    (fullAverageIntegral :
      ∀ protocol,
        context.framework.FullExponentialAveragePhaseIntegralEquation
          protocol)
    (fullIntegralCongruence :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralCongruence protocol)
    (fullIntegralScaling :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralScaling protocol)
    (fullInitialIntegral :
      ∀ protocol,
        context.framework.FullInitialBoltzmannIntegralEquation protocol)
    (fullFinalIntegral :
      ∀ protocol,
        context.framework.FullFinalBoltzmannIntegralEquation protocol)
    (fullEndpointIntegralCongruence :
      context.framework.FullEndpointBoltzmannIntegralCongruence)
    (fullRatioDefinition :
      ∀ protocol,
        context.framework.FullPartitionRatioDefinition protocol)
    (references :
      context.framework.HasQuasistaticReference)
    (referenceAverageCongruence :
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage protocol left =
            context.framework.ensembleAverage protocol right)
    (referenceAverageConstant :
      ∀ protocol (value : Real),
        context.framework.ensembleAverage protocol (fun _ => value) = value)
    (selectedConditions :
      context.framework.WeakReservoirConditions
        context.selectedReservoirProtocol)
    (sameEndpointSetup :
      context.framework.SameEndpointSetup
        context.selectedReservoirProtocol
          context.comparisonReservoirProtocol)
    (weakReduction :
      ∀ protocol,
        context.framework.WeakCouplingPartitionReduction protocol)
    (endpointPartition :
      ∀ protocol,
        context.framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (quasistaticConditions :
      context.framework.WeakReservoirConditions
        context.quasistaticProtocol)
    (quasistatic :
      context.framework.quasistaticSwitching context.quasistaticProtocol)
    (quasistaticWorkFormula :
      context.framework.QuasistaticWorkFormula
        context.quasistaticProtocol)
    (quasistaticAverageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage
              context.quasistaticProtocol left =
            context.framework.ensembleAverage
              context.quasistaticProtocol right)
    (quasistaticAverageConstant :
      ∀ value : Real,
        context.framework.ensembleAverage context.quasistaticProtocol
            (fun _ => value) = value)
    (suddenConditions :
      context.framework.WeakReservoirConditions context.suddenProtocol)
    (instantaneous :
      context.framework.instantaneousSwitching context.suddenProtocol)
    (hardWallExcluded :
      context.framework.hardWallSuddenLimitExcluded context.suddenProtocol)
    (suddenWorkFormula :
      context.framework.SuddenWorkFormula context.suddenProtocol)
    (suddenAverageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage context.suddenProtocol left =
            context.framework.ensembleAverage
              context.suddenProtocol right)
    (consequenceConditions :
      context.framework.WeakReservoirConditions
        context.consequenceProtocol)
    (meanDefinition :
      context.framework.MeanWorkDefinition context.consequenceProtocol)
    (varianceDefinition :
      context.framework.WorkVarianceDefinition context.consequenceProtocol)
    (jensen :
      context.framework.ExponentialJensenBound context.consequenceProtocol)
    (gaussian :
      context.framework.gaussianWorkDistribution context.consequenceProtocol)
    (cumulants :
      context.framework.cumulantExpansionValid context.consequenceProtocol)
    (gaussianCalculation :
      context.framework.GaussianCumulantCalculation
        context.consequenceProtocol)
    (noseDynamics :
      context.framework.noseHooverDynamics context.noseHooverProtocol)
    (noseCanonical :
      context.framework.noseHooverCanonicalInitialDensity
        context.noseHooverProtocol)
    (noseDensity :
      context.framework.noseHooverDensityEvolutionEquation
        context.noseHooverProtocol)
    (noseWork :
      context.framework.noseHooverAccumulatedWorkEquation
        context.noseHooverProtocol)
    (noseCalculation :
      context.framework.NoseHooverPhaseSpaceCalculation
        context.noseHooverProtocol)
    (metropolisDynamics :
      context.framework.metropolisDynamics context.metropolisProtocol)
    (metropolisCanonical :
      context.framework.metropolisCanonicalInitialDistribution
        context.metropolisProtocol)
    (metropolisWork :
      context.framework.discreteWorkSumDefinition context.metropolisProtocol)
    (metropolisCalculation :
      context.framework.MetropolisCalculation context.metropolisProtocol)
    (practicalConditions :
      context.framework.WeakReservoirConditions context.practicalProtocol)
    (practicalSamplingDomain : context.practicalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.practicalProtocol))
    (computationalSamplingDomain : context.computationalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.metropolisProtocol))
    (samplingConsistencyCalculation : context.framework.ExponentialSamplingConsistencyCalculation
      context.metropolisProtocol context.computationalSampling)
    (largeFluctuations :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol))
    (largeFluctuationBridge :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol) →
        context.practicalSampling.RareLowWorkDominance
        context.framework.beta (context.framework.work context.practicalProtocol))
    (samplingRiskAssessment :
      context.framework.RareEventSamplingRiskAssessment
        context.practicalProtocol context.practicalSampling) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have isolatedCertificate :=
    isolated_hamiltonian_route_is_semantically_realized context
      isolatedSetup isolatedBetaPositive isolatedWorkDefinition isolatedCanonical
        isolatedCanonicalEquation isolatedDynamics isolatedWorkEnergy
          isolatedLiouville isolatedAverageIntegral
            isolatedIntegralCongruence isolatedIntegralScaling
              isolatedFinalIntegral isolatedRatioDefinition
                isolatedPartition
  have fullCertificate :=
    full_reservoir_partition_ratio_route_is_semantically_realized context
      fullCanonical fullWorkEnergy fullLiouville fullAverageIntegral
        fullIntegralCongruence fullIntegralScaling fullInitialIntegral
          fullFinalIntegral fullEndpointIntegralCongruence
            fullRatioDefinition
  have physicalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalReservoirRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact fullCertificate
  have physicalCertificate :=
    physical_reservoir_route_is_semantically_realized context
      physicalDependencies references referenceAverageCongruence
        referenceAverageConstant selectedConditions sameEndpointSetup
  have directDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          directWeakCouplingReductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact fullCertificate
  have directCertificate :=
    direct_weak_coupling_reduction_route_is_semantically_realized context
      directDependencies weakReduction endpointPartition
  have quasistaticDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasistaticLimitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.physicalReservoir, .fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact fullCertificate
  have quasistaticCertificate :=
    quasistatic_limit_route_is_semantically_realized context
      quasistaticDependencies quasistaticConditions quasistatic
        quasistaticWorkFormula quasistaticAverageCongruence
          quasistaticAverageConstant
  have suddenDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds suddenLimitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.physicalReservoir, .fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact fullCertificate
  have suddenCertificate :=
    sudden_limit_route_is_semantically_realized context suddenDependencies
      suddenConditions instantaneous hardWallExcluded suddenWorkFormula
        suddenAverageCongruence
  have consequenceDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ensembleConsequencesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.physicalReservoir, .fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact fullCertificate
  have consequenceCertificate :=
    ensemble_consequences_route_is_semantically_realized context
      consequenceDependencies consequenceConditions meanDefinition varianceDefinition jensen
        gaussian cumulants gaussianCalculation
  have thermostatCertificate :=
    thermostat_extensions_route_is_semantically_realized context
      noseDynamics noseCanonical noseDensity noseWork noseCalculation
        metropolisDynamics metropolisCanonical metropolisWork
          metropolisCalculation
  have practicalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds practicalScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.physicalReservoir, .fullReservoirPartitionRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact fullCertificate
  have practicalCertificate :=
    practical_scope_route_is_semantically_realized context
      practicalDependencies practicalConditions practicalSamplingDomain largeFluctuations
        largeFluctuationBridge samplingRiskAssessment
  have consistencyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteSamplingConsistencyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thermostatExtensions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact thermostatCertificate
  have consistencyCertificate :=
    finite_sampling_consistency_route_is_semantically_realized context
      consistencyDependencies computationalSamplingDomain samplingConsistencyCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.isolatedHamiltonian, .fullReservoirPartitionRatio,
      .physicalReservoir, .directWeakCouplingReduction,
      .quasistaticLimit, .suddenLimit, .ensembleConsequences,
      .thermostatExtensions, .practicalScope, .finiteSamplingConsistency]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isolatedCertificate
  · exact fullCertificate
  · exact physicalCertificate
  · exact directCertificate
  · exact quasistaticCertificate
  · exact suddenCertificate
  · exact consequenceCertificate
  · exact thermostatCertificate
  · exact practicalCertificate
  · exact consistencyCertificate

/-- The raw constructor covers every Jarzynski route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext Configuration Protocol Realization)
    (isolatedSetup :
      context.framework.finiteClassicalSystem context.isolatedProtocol ∧
        context.framework.admissibleSwitchingProtocol
          context.isolatedProtocol ∧
        context.framework.classicalRegime context.isolatedProtocol)
    (isolatedBetaPositive : 0 < context.framework.beta)
    (isolatedWorkDefinition :
      context.framework.workDefinedByGeneralizedForceIntegral
        context.isolatedProtocol)
    (isolatedCanonical :
      context.framework.canonicalInitialPreparation context.isolatedProtocol)
    (isolatedCanonicalEquation :
      context.framework.CanonicalInitialDensityEquation
        context.isolatedProtocol)
    (isolatedDynamics :
      context.framework.isolatedHamiltonianEvolution
        context.isolatedProtocol)
    (isolatedWorkEnergy :
      context.framework.WorkEnergyDifferenceEquation context.isolatedProtocol)
    (isolatedLiouville :
      context.framework.LiouvilleDensityTransportEquation
        context.isolatedProtocol)
    (isolatedAverageIntegral :
      context.framework.ExponentialAveragePhaseIntegralEquation
        context.isolatedProtocol)
    (isolatedIntegralCongruence :
      context.framework.PhaseSpaceIntegralCongruence
        context.isolatedProtocol)
    (isolatedIntegralScaling :
      context.framework.PhaseSpaceIntegralScaling context.isolatedProtocol)
    (isolatedFinalIntegral :
      context.framework.FinalBoltzmannIntegralEquation
        context.isolatedProtocol)
    (isolatedRatioDefinition :
      context.framework.SystemPartitionRatioDefinition
        context.isolatedProtocol)
    (isolatedPartition :
      context.framework.SystemPartitionRatioEncodesFreeEnergy
        context.isolatedProtocol)
    (fullCanonical :
      ∀ protocol,
        context.framework.FullCanonicalInitialDensityEquation protocol)
    (fullWorkEnergy :
      ∀ protocol,
        context.framework.FullWorkEnergyDifferenceEquation protocol)
    (fullLiouville :
      ∀ protocol,
        context.framework.FullLiouvilleDensityTransportEquation protocol)
    (fullAverageIntegral :
      ∀ protocol,
        context.framework.FullExponentialAveragePhaseIntegralEquation
          protocol)
    (fullIntegralCongruence :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralCongruence protocol)
    (fullIntegralScaling :
      ∀ protocol,
        context.framework.FullPhaseSpaceIntegralScaling protocol)
    (fullInitialIntegral :
      ∀ protocol,
        context.framework.FullInitialBoltzmannIntegralEquation protocol)
    (fullFinalIntegral :
      ∀ protocol,
        context.framework.FullFinalBoltzmannIntegralEquation protocol)
    (fullEndpointIntegralCongruence :
      context.framework.FullEndpointBoltzmannIntegralCongruence)
    (fullRatioDefinition :
      ∀ protocol,
        context.framework.FullPartitionRatioDefinition protocol)
    (references :
      context.framework.HasQuasistaticReference)
    (referenceAverageCongruence :
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage protocol left =
            context.framework.ensembleAverage protocol right)
    (referenceAverageConstant :
      ∀ protocol (value : Real),
        context.framework.ensembleAverage protocol (fun _ => value) = value)
    (selectedConditions :
      context.framework.WeakReservoirConditions
        context.selectedReservoirProtocol)
    (sameEndpointSetup :
      context.framework.SameEndpointSetup
        context.selectedReservoirProtocol
          context.comparisonReservoirProtocol)
    (weakReduction :
      ∀ protocol,
        context.framework.WeakCouplingPartitionReduction protocol)
    (endpointPartition :
      ∀ protocol,
        context.framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (quasistaticConditions :
      context.framework.WeakReservoirConditions
        context.quasistaticProtocol)
    (quasistatic :
      context.framework.quasistaticSwitching context.quasistaticProtocol)
    (quasistaticWorkFormula :
      context.framework.QuasistaticWorkFormula
        context.quasistaticProtocol)
    (quasistaticAverageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage
              context.quasistaticProtocol left =
            context.framework.ensembleAverage
              context.quasistaticProtocol right)
    (quasistaticAverageConstant :
      ∀ value : Real,
        context.framework.ensembleAverage context.quasistaticProtocol
            (fun _ => value) = value)
    (suddenConditions :
      context.framework.WeakReservoirConditions context.suddenProtocol)
    (instantaneous :
      context.framework.instantaneousSwitching context.suddenProtocol)
    (hardWallExcluded :
      context.framework.hardWallSuddenLimitExcluded context.suddenProtocol)
    (suddenWorkFormula :
      context.framework.SuddenWorkFormula context.suddenProtocol)
    (suddenAverageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          context.framework.ensembleAverage context.suddenProtocol left =
            context.framework.ensembleAverage
              context.suddenProtocol right)
    (consequenceConditions :
      context.framework.WeakReservoirConditions
        context.consequenceProtocol)
    (meanDefinition :
      context.framework.MeanWorkDefinition context.consequenceProtocol)
    (varianceDefinition :
      context.framework.WorkVarianceDefinition context.consequenceProtocol)
    (jensen :
      context.framework.ExponentialJensenBound context.consequenceProtocol)
    (gaussian :
      context.framework.gaussianWorkDistribution context.consequenceProtocol)
    (cumulants :
      context.framework.cumulantExpansionValid context.consequenceProtocol)
    (gaussianCalculation :
      context.framework.GaussianCumulantCalculation
        context.consequenceProtocol)
    (noseDynamics :
      context.framework.noseHooverDynamics context.noseHooverProtocol)
    (noseCanonical :
      context.framework.noseHooverCanonicalInitialDensity
        context.noseHooverProtocol)
    (noseDensity :
      context.framework.noseHooverDensityEvolutionEquation
        context.noseHooverProtocol)
    (noseWork :
      context.framework.noseHooverAccumulatedWorkEquation
        context.noseHooverProtocol)
    (noseCalculation :
      context.framework.NoseHooverPhaseSpaceCalculation
        context.noseHooverProtocol)
    (metropolisDynamics :
      context.framework.metropolisDynamics context.metropolisProtocol)
    (metropolisCanonical :
      context.framework.metropolisCanonicalInitialDistribution
        context.metropolisProtocol)
    (metropolisWork :
      context.framework.discreteWorkSumDefinition context.metropolisProtocol)
    (metropolisCalculation :
      context.framework.MetropolisCalculation context.metropolisProtocol)
    (practicalConditions :
      context.framework.WeakReservoirConditions context.practicalProtocol)
    (practicalSamplingDomain : context.practicalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.practicalProtocol))
    (computationalSamplingDomain : context.computationalSampling.SamplingDomain
      context.framework.beta (context.framework.work context.metropolisProtocol))
    (samplingConsistencyCalculation : context.framework.ExponentialSamplingConsistencyCalculation
      context.metropolisProtocol context.computationalSampling)
    (largeFluctuations :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol))
    (largeFluctuationBridge :
      context.practicalSampling.LargeWorkFluctuations
        context.framework.beta (context.framework.work context.practicalProtocol) →
        context.practicalSampling.RareLowWorkDominance
        context.framework.beta (context.framework.work context.practicalProtocol))
    (samplingRiskAssessment :
      context.framework.RareEventSamplingRiskAssessment
        context.practicalProtocol context.practicalSampling) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context isolatedSetup
    isolatedBetaPositive isolatedWorkDefinition isolatedCanonical isolatedCanonicalEquation
      isolatedDynamics isolatedWorkEnergy isolatedLiouville
        isolatedAverageIntegral isolatedIntegralCongruence
          isolatedIntegralScaling isolatedFinalIntegral
            isolatedRatioDefinition isolatedPartition fullCanonical
              fullWorkEnergy fullLiouville fullAverageIntegral
                fullIntegralCongruence fullIntegralScaling
                  fullInitialIntegral fullFinalIntegral
                    fullEndpointIntegralCongruence fullRatioDefinition
                      references referenceAverageCongruence
                        referenceAverageConstant selectedConditions
                          sameEndpointSetup weakReduction endpointPartition
                            quasistaticConditions quasistatic
                              quasistaticWorkFormula
                                quasistaticAverageCongruence
                                  quasistaticAverageConstant
                                    suddenConditions instantaneous
                                      hardWallExcluded suddenWorkFormula
                                        suddenAverageCongruence
                                          consequenceConditions
                                            meanDefinition varianceDefinition jensen gaussian
                                              cumulants gaussianCalculation
                                                noseDynamics noseCanonical
                                                  noseDensity noseWork
                                                    noseCalculation
                                                      metropolisDynamics
                                                        metropolisCanonical
                                                          metropolisWork
                                                            metropolisCalculation
                                                              practicalConditions
                                                                practicalSamplingDomain
                                                                computationalSamplingDomain
                                                                samplingConsistencyCalculation
                                                                largeFluctuations
                                                                  largeFluctuationBridge
                                                                    samplingRiskAssessment

end SemanticContext

end PhysicsLogic.Papers.Jarzynski1997
