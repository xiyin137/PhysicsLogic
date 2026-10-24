import PhysicsLogic.Papers.Crooks1999.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Crooks's 1999 Fluctuation Theorem

The reviewed ledgers distinguish protocol-indexed microscopic path
reversal, distribution transport, integrated entropy identities,
normalization and Jensen premises, equilibrium endpoint work, steady-state
reversal, and explicitly qualified long-time/Gaussian approximations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Crooks1999

open PhysicsLogic.Logic

namespace Fidelity

open PhysicsLogic.Framework.FiniteDrivenWork.Countermodels
open PhysicsLogic.Framework.FiniteDrivenWork.Data (reverseHistory)

open PhysicsLogic.Framework.NonequilibriumWorkIdentityContext.Countermodels
  (unnormalizedWorkIdentityModel
    scalar_identity_and_mean_bound_do_not_supply_normalized_work_ensemble)

universe uState uPath uProtocol uEnsemble

def microscopicPathStateBalanceDistinctionDependencySteps : List StepId :=
  [.distinguishPathReversibilityFromStateDetailedBalance,
    .stateMicroscopicReversibility]

def microscopicPathRatioDependencySteps : List StepId :=
  [.derivePathRatio, .stateMicroscopicReversibility,
    .stateEntropyDefinition, .stateEntropyOddness,
    .statePathRatioCalculation]

def finiteTimeFluctuationRelationDependencySteps : List StepId :=
  [.deriveFluctuationRelation, .stateGeneralSetup, .derivePathRatio,
    .stateMicroscopicReversibility, .stateEntropyDefinition,
    .stateEntropyOddness, .statePathRatioCalculation,
    .stateDistributionCalculation]

def integratedEntropyIdentityDependencySteps : List StepId :=
  [.deriveEntropyIdentity, .deriveFluctuationRelation, .stateGeneralSetup,
    .derivePathRatio, .stateMicroscopicReversibility,
    .stateEntropyDefinition, .stateEntropyOddness,
    .statePathRatioCalculation, .stateDistributionCalculation,
    .stateReverseNormalization, .stateEntropyAverageDefinition,
    .stateEntropyIntegralCalculation]

def jensenMeanEntropySecondLawDependencySteps : List StepId :=
  [.deriveMeanSecondLaw, .deriveEntropyIdentity,
    .deriveFluctuationRelation, .stateGeneralSetup, .derivePathRatio,
    .stateMicroscopicReversibility, .stateEntropyDefinition,
    .stateEntropyOddness, .statePathRatioCalculation,
    .stateDistributionCalculation, .stateReverseNormalization,
    .stateEntropyAverageDefinition, .stateEntropyIntegralCalculation,
    .stateMeanEntropyDefinition, .stateEntropyJensenCalculation]

def equilibriumEntropyWorkReductionDependencySteps : List StepId :=
  [.deriveEntropyWork, .stateEquilibriumSetup, .stateCanonicalDensities,
    .stateEndpointEnergyDifference, .stateFirstLaw, .stateBathEntropy,
    .stateHeatOddness, .stateEntropyDefinition,
    .stateEquilibriumReduction]

def equilibriumWorkFluctuationDependencySteps : List StepId :=
  [.deriveWorkFluctuation, .deriveFluctuationRelation,
    .stateGeneralSetup, .derivePathRatio, .stateMicroscopicReversibility,
    .stateEntropyDefinition, .stateEntropyOddness,
    .statePathRatioCalculation, .stateDistributionCalculation,
    .deriveEntropyWork, .stateEquilibriumSetup,
    .stateCanonicalDensities, .stateEndpointEnergyDifference,
    .stateFirstLaw, .stateBathEntropy, .stateHeatOddness,
    .stateEquilibriumReduction, .stateWorkDistributionCalculation]

def jarzynskiWorkIdentityDependencySteps : List StepId :=
  [.deriveWorkIdentity, .deriveEntropyIdentity,
    .deriveFluctuationRelation, .stateGeneralSetup, .derivePathRatio,
    .stateMicroscopicReversibility, .stateEntropyDefinition,
    .stateEntropyOddness, .statePathRatioCalculation,
    .stateDistributionCalculation, .stateReverseNormalization,
    .stateEntropyAverageDefinition, .stateEntropyIntegralCalculation,
    .stateWorkAverageDefinition, .deriveEntropyWork,
    .stateEquilibriumSetup, .stateCanonicalDensities,
    .stateEndpointEnergyDifference, .stateFirstLaw, .stateBathEntropy,
    .stateHeatOddness, .stateEquilibriumReduction,
    .stateWorkIdentityCalculation]

def jensenMeanWorkBoundDependencySteps : List StepId :=
  [.deriveMeanWorkBound, .deriveWorkIdentity, .deriveEntropyIdentity,
    .deriveFluctuationRelation, .stateGeneralSetup, .derivePathRatio,
    .stateMicroscopicReversibility, .stateEntropyDefinition,
    .stateEntropyOddness, .statePathRatioCalculation,
    .stateDistributionCalculation, .stateReverseNormalization,
    .stateEntropyAverageDefinition, .stateEntropyIntegralCalculation,
    .stateWorkAverageDefinition, .deriveEntropyWork,
    .stateEquilibriumSetup, .stateCanonicalDensities,
    .stateEndpointEnergyDifference, .stateFirstLaw, .stateBathEntropy,
    .stateHeatOddness, .stateEquilibriumReduction,
    .stateWorkIdentityCalculation, .statePositiveBeta,
    .stateMeanWorkDefinition, .stateWorkJensenCalculation]

def steadyStateFluctuationDependencySteps : List StepId :=
  [.deriveSteadyFluctuation, .deriveFluctuationRelation,
    .stateGeneralSetup, .derivePathRatio, .stateMicroscopicReversibility,
    .stateEntropyDefinition, .stateEntropyOddness,
    .statePathRatioCalculation, .stateDistributionCalculation,
    .deriveSelfReverseDistributions, .stateSteadySetup,
    .stateSteadyReversalCalculation]

def longTimeHeatApproximationDependencySteps : List StepId :=
  [.deriveHeatApproximation, .deriveSteadyFluctuation,
    .deriveFluctuationRelation, .stateGeneralSetup, .derivePathRatio,
    .stateMicroscopicReversibility, .stateEntropyDefinition,
    .stateEntropyOddness, .statePathRatioCalculation,
    .stateDistributionCalculation, .deriveSelfReverseDistributions,
    .stateSteadySetup, .stateSteadyReversalCalculation,
    .stateLongTimeRegime, .stateHeatDominance,
    .stateHeatApproximationCalculation]

def gaussianFluctuationDissipationDependencySteps : List StepId :=
  [.deriveFluctuationDissipation, .stateSteadySetup,
    .deriveSteadyFluctuation, .deriveFluctuationRelation,
    .stateGeneralSetup, .derivePathRatio, .stateMicroscopicReversibility,
    .stateEntropyDefinition, .stateEntropyOddness,
    .statePathRatioCalculation, .stateDistributionCalculation,
    .deriveSelfReverseDistributions, .stateSteadyReversalCalculation,
    .stateLongTimeRegime, .stateWeakCorrelation,
    .stateGaussianDistribution, .stateGaussianCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .pathStateBalanceDistinction,
     expectedSteps := microscopicPathStateBalanceDistinctionDependencySteps },
   { claim := .pathRatio,
     expectedSteps := microscopicPathRatioDependencySteps },
   { claim := .fluctuationTheorem,
     expectedSteps := finiteTimeFluctuationRelationDependencySteps },
   { claim := .exponentialEntropyIdentity,
     expectedSteps := integratedEntropyIdentityDependencySteps },
   { claim := .secondLawMean,
     expectedSteps := jensenMeanEntropySecondLawDependencySteps },
   { claim := .entropyWork,
     expectedSteps := equilibriumEntropyWorkReductionDependencySteps },
   { claim := .workFluctuation,
     expectedSteps := equilibriumWorkFluctuationDependencySteps },
   { claim := .jarzynskiRelation,
     expectedSteps := jarzynskiWorkIdentityDependencySteps },
   { claim := .workBound,
     expectedSteps := jensenMeanWorkBoundDependencySteps },
   { claim := .steadyFluctuation,
     expectedSteps := steadyStateFluctuationDependencySteps },
   { claim := .heatApproximation,
     expectedSteps := longTimeHeatApproximationDependencySteps },
   { claim := .fluctuationDissipation,
     expectedSteps := gaussianFluctuationDissipationDependencySteps },
   { claim := .selfReverseDistributions,
     expectedSteps :=
       [.deriveSelfReverseDistributions, .stateSteadySetup, .stateSteadyReversalCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .pathStateBalanceDistinction,
     expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .pathRatio,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation] },
   { claim := .fluctuationTheorem,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation] },
   { claim := .exponentialEntropyIdentity,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .importedResult] },
   { claim := .secondLawMean,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .importedResult] },
   { claim := .entropyWork,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .definition, .deferredCalculation] },
   { claim := .workFluctuation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .importedResult] },
   { claim := .jarzynskiRelation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .importedResult] },
   { claim := .workBound,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .importedResult] },
   { claim := .steadyFluctuation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .deferredCalculation, .controlledApproximation] },
   { claim := .heatApproximation,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple,
         .definition, .deferredCalculation] },
   { claim := .fluctuationDissipation,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple,
         .definition, .deferredCalculation, .authorExpectation] },
   { claim := .selfReverseDistributions,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .generalFluctuation, expectedRoutes := [] },
   { route := .entropyIdentity,
     expectedRoutes := [.generalFluctuation] },
   { route := .meanEntropySecondLaw,
     expectedRoutes := [.entropyIdentity] },
   { route := .equilibriumWork,
     expectedRoutes := [.generalFluctuation, .entropyIdentity] },
   { route := .steadyState,
     expectedRoutes := [.generalFluctuation] },
   { route := .longTimeApproximations,
     expectedRoutes := [.steadyState] }]

inductive BoundaryId where
  | barePathNotProtocolIndependentEntropy
  | microscopicPathReversibilityNotStateDetailedBalance
  | microscopicReversibilityNotStateDetailedBalanceProhibition
  | reversiblePathWeightsNotMarkovNormalization
  | normalizedReverseKernelNotPositivePathSupport
  | sameProtocolSubstitutionNotReversedPathProbability
  | normalizedPopulationNotStationaryDistribution
  | stationaryCirculationNotStateDetailedBalance
  | microscopicReversibilityNotInvolutiveReversalTransport
  | exactFluctuationSymmetryNotPathwiseNonnegativeEntropy
  | bareIntegratedIdentityNotMeanEntropySecondLaw
  | integratedIdentityNotPointwiseFluctuationRelation
  | finiteTimeEntropyNotHeatDominanceReplacement
  | timeSymmetricDrivingNotSteadyStateInvariance
  | scalarWorkIdentityNotNormalizedEnsemble
  | actualMeasureNotArbitraryPointwiseDensity
  | actualPathMeasureNotPathwiseSecondLaw
  | printedWorkCoefficientNotDerivedWorkCoefficient
  | finiteWorkWindowNotTerminalEquilibration
  | combinedUpdateNotPhysicalWorkReversal
  | canonicalReferenceNotActualEndpointEntropy
deriving DecidableEq, Repr

open FluctuationFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .barePathNotProtocolIndependentEntropy =>
      PaperFidelity.Separates
        (protocolIndexedEntropyProduction .forward .forward = 1)
        (protocolIndexedEntropyProduction .forward .forward =
          protocolIndexedEntropyProduction .reverse .forward)
  | .microscopicPathReversibilityNotStateDetailedBalance =>
      PaperFidelity.Separates microscopicPathRelation stateDetailedBalance
  | .microscopicReversibilityNotStateDetailedBalanceProhibition =>
      PaperFidelity.Separates
        (balancedDrivenMarkovReadout.PhysicalForwardReverseMarkovProcessAt)
        (¬balancedDrivenMarkovReadout.SameProtocolStateDetailedBalanceAt)
  | .reversiblePathWeightsNotMarkovNormalization =>
      PaperFidelity.Separates
        (unnormalizedDrivenMarkovReadout.MicroscopicPathReversibilityAt ∧
          unnormalizedDrivenMarkovReadout.StrictlyPositiveKernelAt .forward)
        (unnormalizedDrivenMarkovReadout.NormalizedKernelAt .forward)
  | .normalizedReverseKernelNotPositivePathSupport =>
      PaperFidelity.Separates
        (missingReverseSupportMarkovReadout.NormalizedKernelAt .reverse)
        (missingReverseSupportMarkovReadout.StrictlyPositiveKernelAt .reverse)
  | .sameProtocolSubstitutionNotReversedPathProbability =>
      PaperFidelity.Separates
        (sameProtocolSubstitutedMarkovReadout.NormalizedKernelAt .forward ∧
          sameProtocolSubstitutedMarkovReadout.NormalizedKernelAt .reverse)
        (sameProtocolSubstitutedMarkovReadout.MicroscopicPathReversibilityAt)
  | .normalizedPopulationNotStationaryDistribution =>
      PaperFidelity.Separates
        (nonstationaryDrivenMarkovReadout.PositiveNormalizedPopulationAt ∧
          nonstationaryDrivenMarkovReadout.StrictlyPositiveKernelAt .forward ∧
            nonstationaryDrivenMarkovReadout.NormalizedKernelAt .forward)
        (nonstationaryDrivenMarkovReadout.StationaryPopulationAt .forward)
  | .stationaryCirculationNotStateDetailedBalance =>
      PaperFidelity.Separates
        (circulatingDrivenMarkovReadout.PositiveNormalizedPopulationAt ∧
          circulatingDrivenMarkovReadout.StationaryPopulationAt .forward ∧
            0 <
              circulatingDrivenMarkovReadout.selectedClockwisePopulationCurrent)
        stateDetailedBalance
  | .microscopicReversibilityNotInvolutiveReversalTransport =>
      PaperFidelity.Separates collapsedMicroscopicPathRelation
        collapsedReversalTransport
  | .exactFluctuationSymmetryNotPathwiseNonnegativeEntropy =>
      PaperFidelity.Separates exactTwoPointFluctuationRelation
        (twoPointDensity .negative = 0)
  | .bareIntegratedIdentityNotMeanEntropySecondLaw =>
      PaperFidelity.Separates
        (BareEntropyIdentity identityWithUnrelatedNegativeMean)
        (BareMeanEntropySecondLaw identityWithUnrelatedNegativeMean)
  | .integratedIdentityNotPointwiseFluctuationRelation =>
      PaperFidelity.Separates
        (unitExponentialAverage = 1)
        PointwiseTestFluctuationRelation
  | .finiteTimeEntropyNotHeatDominanceReplacement =>
      PaperFidelity.Separates
        (finiteTimeEntropyProduction = 1)
        EntropyEqualsNegativeHeat
  | .timeSymmetricDrivingNotSteadyStateInvariance =>
      PaperFidelity.Separates SelectedTimeSymmetricPeriodicDriving
        ForwardReverseSteadyDensitiesCoincide
  | .scalarWorkIdentityNotNormalizedEnsemble =>
      PaperFidelity.Separates
        (unnormalizedWorkIdentityModel.ExponentialWorkIdentity ∧
          unnormalizedWorkIdentityModel.MeanWorkDefinition ∧
            unnormalizedWorkIdentityModel.MeanWorkBound)
        unnormalizedWorkIdentityModel.NormalizedExponentialWorkEnsembleAt
  | .actualMeasureNotArbitraryPointwiseDensity =>
      PaperFidelity.Separates
        (EntropyDistributionReadout.nullSetChangedDensity.PresentationAt ∧
          MeasureTheory.IsProbabilityMeasure
            EntropyDistributionReadout.nullSetChangedDensity.forwardLaw ∧
          MeasureTheory.IsProbabilityMeasure
            EntropyDistributionReadout.nullSetChangedDensity.reverseLaw ∧
          EntropyDistributionReadout.nullSetChangedDensity.MeasureRelationAt)
        EntropyDistributionReadout.nullSetChangedDensity.PrintedRelationAt
  | .actualPathMeasureNotPathwiseSecondLaw =>
      PaperFidelity.Separates
        (PathMeasure.Countermodels.twoPathEnsemble.NormalizedAt ∧
          PathMeasure.Countermodels.twoPathEnsemble.expectation
            (fun path => Real.exp (-PathMeasure.Countermodels.twoPathEntropy path)) = 1 ∧
          PathMeasure.Countermodels.twoPathEnsemble.measure {false} = (1 / 3 : ENNReal))
        (0 ≤ PathMeasure.Countermodels.twoPathEntropy false)
  | .printedWorkCoefficientNotDerivedWorkCoefficient =>
      PaperFidelity.Separates
        (WorkFluctuationCoefficientReadout.nonunitTemperatureControl.PhysicalDomainAt ∧
          WorkFluctuationCoefficientReadout.nonunitTemperatureControl.derivedForwardDensity =
            Real.exp (-2) ∧
          WorkFluctuationCoefficientReadout.nonunitTemperatureControl.printedForwardDensity =
            Real.exp (-1))
        (WorkFluctuationCoefficientReadout.nonunitTemperatureControl.printedForwardDensity =
          WorkFluctuationCoefficientReadout.nonunitTemperatureControl.derivedForwardDensity)
  | .finiteWorkWindowNotTerminalEquilibration =>
      PaperFidelity.Separates pureQuench.NonvacuousFiniteReverseWorkAt
        (pureQuench.terminalProbability = (pureQuench.canonicalAt 1).probability)
  | .combinedUpdateNotPhysicalWorkReversal =>
      PaperFidelity.Separates
        (combinedStep.NonvacuousFiniteDrivenWorkAt ∧ combinedStep.DetailedBalanceStepsAt ∧
          combinedStep.SupportedHistoryAt heatPath)
        (combinedStep.reverse.work (reverseHistory heatPath) = -combinedStep.work heatPath)
  | .canonicalReferenceNotActualEndpointEntropy =>
      PaperFidelity.Separates
        (pureQuench.NonvacuousFiniteReverseWorkAt ∧ pureQuench.EndpointEntropyDomainAt (fun _ => true))
        (pureQuench.actualEndpointEntropy (fun _ => true) = pureQuench.canonicalReferenceEntropy (fun _ => true))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | barePathNotProtocolIndependentEntropy =>
      exact ⟨rfl,
        bare_path_does_not_determine_protocol_indexed_entropy_production⟩
  | microscopicPathReversibilityNotStateDetailedBalance =>
      exact path_microscopic_reversibility_does_not_supply_state_detailed_balance
  | microscopicReversibilityNotStateDetailedBalanceProhibition =>
      obtain ⟨physical, detailed, _⟩ :=
        microscopic_reversibility_also_allows_equilibrium_detailed_balance
      exact ⟨physical, fun notDetailed => notDetailed detailed⟩
  | reversiblePathWeightsNotMarkovNormalization =>
      obtain ⟨reversible, positive, notNormalized⟩ :=
        reversible_path_weights_do_not_supply_markov_normalization
      exact ⟨⟨reversible, positive⟩, notNormalized⟩
  | normalizedReverseKernelNotPositivePathSupport =>
      obtain ⟨normalized, notPositive, _⟩ :=
        normalized_reverse_kernel_does_not_supply_positive_path_support
      exact ⟨normalized, notPositive⟩
  | sameProtocolSubstitutionNotReversedPathProbability =>
      obtain ⟨forward, reverse, notReversible⟩ :=
        same_protocol_substitution_destroys_reversed_path_microreversibility
      exact ⟨⟨forward, reverse⟩, notReversible⟩
  | normalizedPopulationNotStationaryDistribution =>
      obtain ⟨population, positive, normalized, notStationary⟩ :=
        normalized_state_populations_do_not_supply_stationarity
      exact ⟨⟨population, positive, normalized⟩, notStationary⟩
  | stationaryCirculationNotStateDetailedBalance =>
      obtain ⟨population, stationary, current, notDetailed⟩ :=
        stationary_probability_current_does_not_supply_state_detailed_balance
      exact ⟨⟨population, stationary, current⟩, notDetailed⟩
  | microscopicReversibilityNotInvolutiveReversalTransport =>
      exact microscopic_reversibility_does_not_supply_reversal_transport
  | exactFluctuationSymmetryNotPathwiseNonnegativeEntropy =>
      obtain ⟨symmetry, positiveNegativeProbability⟩ :=
        exact_fluctuation_relation_allows_negative_entropy_production
      exact ⟨symmetry, ne_of_gt positiveNegativeProbability⟩
  | bareIntegratedIdentityNotMeanEntropySecondLaw =>
      exact bare_entropy_identity_does_not_supply_mean_second_law
  | integratedIdentityNotPointwiseFluctuationRelation =>
      exact exponential_identity_does_not_reconstruct_pointwise_fluctuation_relation
  | finiteTimeEntropyNotHeatDominanceReplacement =>
      exact exact_entropy_statement_does_not_justify_finite_time_heat_replacement
  | timeSymmetricDrivingNotSteadyStateInvariance =>
      exact time_symmetric_driving_label_does_not_supply_steady_state_invariance
  | scalarWorkIdentityNotNormalizedEnsemble =>
      obtain ⟨identity, meanDefinition, bound, notNormalized, _⟩ :=
        scalar_identity_and_mean_bound_do_not_supply_normalized_work_ensemble
      exact ⟨⟨identity, meanDefinition, bound⟩, notNormalized⟩
  | actualMeasureNotArbitraryPointwiseDensity =>
      obtain ⟨presentation, forward, reverse, relation, notPrinted⟩ :=
        EntropyDistributionReadout.actual_measure_law_does_not_fix_arbitrary_density_versions
      exact ⟨⟨presentation, forward, reverse, relation⟩, notPrinted⟩
  | actualPathMeasureNotPathwiseSecondLaw =>
      obtain ⟨normalized, _relation, average, probability, negative⟩ :=
        PathMeasure.Countermodels.actual_two_path_fluctuation_allows_negative_production
      exact ⟨⟨normalized, average, probability⟩, not_le_of_gt negative⟩
  | printedWorkCoefficientNotDerivedWorkCoefficient =>
      obtain ⟨physical, derived, printed, different⟩ :=
        WorkFluctuationCoefficientReadout.original_equation_nine_differs_from_entropy_work_substitution
      exact ⟨⟨physical, derived, printed⟩, different⟩
  | finiteWorkWindowNotTerminalEquilibration =>
      exact actual_canonical_work_identity_does_not_force_terminal_equilibration
  | combinedUpdateNotPhysicalWorkReversal =>
      obtain ⟨physical, balanced, supported, different⟩ :=
        combined_control_then_heat_does_not_reverse_the_physical_work
      exact ⟨⟨physical, balanced, supported⟩, different⟩
  | canonicalReferenceNotActualEndpointEntropy =>
      obtain ⟨physical, domain, different⟩ :=
        actual_finite_endpoint_entropy_need_not_be_the_canonical_reference_entropy
      exact ⟨⟨physical, domain⟩, different⟩

theorem fidelity_certificate
    {State : Type uState}
    {Path : Type uPath}
    {Protocol : Type uProtocol}
    {Ensemble : Type uEnsemble}
    (context : SemanticContext State Path Protocol Ensemble)
    (fluctuation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFluctuation)
    (entropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyIdentity)
    (secondLaw : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .meanEntropySecondLaw)
    (work : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumWork)
    (steady : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .steadyState)
    (longTime : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longTimeApproximations) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | generalFluctuation => exact fluctuation
  | entropyIdentity => exact entropy
  | meanEntropySecondLaw => exact secondLaw
  | equilibriumWork => exact work
  | steadyState => exact steady
  | longTimeApproximations => exact longTime

end Fidelity

end PhysicsLogic.Papers.Crooks1999
