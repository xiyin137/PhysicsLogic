import PhysicsLogic.Papers.Crooks1999
import PhysicsLogic.Papers.Crooks1999.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Crooks 1999

Every source-map atom is interpreted by the paper-local fluctuation framework.
The six route certificates derive their declared outputs from explicit
physical premises and imported calculations.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Crooks1999

open PhysicsLogic.Logic

universe uState uPath uProtocol uEnsemble

structure SemanticContext
    (State : Type uState)
    (Path : Type uPath)
    (Protocol : Type uProtocol)
    (Ensemble : Type uEnsemble) where
  framework : FluctuationFramework State Path Protocol Ensemble
  protocol : Protocol
  tolerance : Real

namespace SemanticContext

variable
  {State : Type uState}
  {Path : Type uPath}
  {Protocol : Type uProtocol}
  {Ensemble : Type uEnsemble}

def interpretAtom
    (context : SemanticContext State Path Protocol Ensemble) :
    Atom → Prop
  | .generalSetup =>
      context.framework.GeneralFluctuationSetup context.protocol
  | .microscopicReversibility =>
      context.framework.MicroscopicReversibilityEquation context.protocol
  | .microscopicPathStateBalanceDistinction =>
      context.framework.MicroscopicPathStateBalanceDistinctionAt
        context.protocol
  | .entropyDefinition =>
      context.framework.EntropyProductionEquation context.protocol
  | .entropyOddness =>
      context.framework.EntropyProductionOddUnderReversal context.protocol
  | .pathRatioCalculation =>
      context.framework.PathWeightRatioCalculation context.protocol
  | .distributionCalculation =>
      context.framework.DistributionPushforwardCalculation context.protocol
  | .pathWeightRatio =>
      context.framework.PathWeightRatioEquation context.protocol
  | .fluctuationRelation =>
      context.framework.FluctuationRelation context.protocol

  | .reverseDistributionNormalized =>
      context.framework.ReverseEntropyDistributionNormalized context.protocol
  | .entropyAverageDefinition =>
      context.framework.EntropyExponentialAverageDefinition context.protocol
  | .entropyIntegralCalculation =>
      context.framework.EntropyIntegralCalculation context.protocol
  | .entropyIdentity =>
      context.framework.EntropyExponentialIdentity context.protocol
  | .entropyJensenCalculation =>
      context.framework.EntropyJensenCalculation context.protocol
  | .meanEntropyDefinition =>
      context.framework.MeanEntropyDefinition context.protocol
  | .meanEntropyNonnegative =>
      context.framework.MeanEntropyNonnegative context.protocol

  | .equilibriumSetup =>
      context.framework.EquilibriumEndpointSetup context.protocol
  | .canonicalEndpointDensities =>
      context.framework.CanonicalEndpointDensityEquations context.protocol
  | .energyDifferenceEquation =>
      context.framework.EnergyChangeEndpointEquation context.protocol
  | .firstLawEquation =>
      context.framework.FirstLawEquation context.protocol
  | .bathEntropyEquation =>
      context.framework.SingleHeatBathEntropyEquation context.protocol
  | .heatOddness =>
      context.framework.HeatIsOddUnderReversal context.protocol
  | .equilibriumReductionCalculation =>
      context.framework.EquilibriumEntropyWorkCalculation context.protocol
  | .entropyWorkEquation =>
      context.framework.EntropyWorkEquation context.protocol
  | .workDistributionCalculation =>
      context.framework.WorkDistributionTransferCalculation context.protocol
  | .workFluctuationRelation =>
      context.framework.WorkFluctuationRelation context.protocol
  | .printedWorkCoefficientComparison =>
      context.framework.PrintedWorkCoefficientComparison context.protocol
  | .workAverageDefinition =>
      context.framework.WorkExponentialAverageDefinition context.protocol
  | .workIdentityCalculation =>
      context.framework.EntropyIdentityToWorkRelationCalculation
        context.protocol
  | .nonequilibriumWorkRelation =>
      context.framework.NonequilibriumWorkRelation context.protocol
  | .betaPositive =>
      0 < context.framework.beta
  | .meanWorkDefinition =>
      context.framework.MeanWorkDefinition context.protocol
  | .workJensenCalculation =>
      context.framework.WorkJensenCalculation context.protocol
  | .meanWorkBound =>
      context.framework.MeanWorkBound context.protocol

  | .steadyStateSetup =>
      context.framework.TimeSymmetricSteadyStateSetup context.protocol
  | .steadyStateReversalCalculation =>
      context.framework.SteadyStateReversalCalculation context.protocol
  | .steadyStateEntropyOddness =>
      context.framework.EntropyProductionOddUnderReversal context.protocol
  | .forwardReverseDistributionsCoincide =>
      context.framework.ForwardReverseEntropyDistributionsCoincide
        context.protocol
  | .steadyStateFluctuationRelation =>
      context.framework.SteadyStateFluctuationRelation context.protocol

  | .longTimeSetup =>
      context.framework.measuredLongComparedWithRelaxation context.protocol
  | .heatDominance =>
      context.framework.LongTimeHeatDominance
        context.protocol context.tolerance
  | .heatApproximationCalculation =>
      context.framework.LongTimeHeatApproximationCalculation
        context.protocol context.tolerance
  | .heatFluctuationApproximation =>
      context.framework.HeatFluctuationApproximation
        context.protocol context.tolerance
  | .weaklyCorrelatedIncrements =>
      context.framework.weaklyCorrelatedEntropyIncrements context.protocol
  | .gaussianEntropyProduction =>
      context.framework.gaussianEntropyProduction context.protocol
  | .gaussianCalculation =>
      context.framework.GaussianLongTimeCalculation context.protocol
  | .gaussianFluctuationDissipation =>
      context.framework.GaussianFluctuationDissipationRelation
        context.protocol

theorem actual_path_work_moments_realize_source_jensen
    (context : SemanticContext State Path Protocol Ensemble)
    (domain : context.framework.NormalizedExponentialWorkEnsembleAt context.protocol) :
    context.interpretAtom .workJensenCalculation :=
  context.framework.normalized_path_ensemble_derives_work_jensen context.protocol domain

theorem actual_path_measure_realizes_source_calculations
    (context : SemanticContext State Path Protocol Ensemble)
    (setup : context.framework.GeneralFluctuationSetup context.protocol)
    (presentation : context.framework.EntropyDistributionPresentationAt context.protocol)
    (versions : context.framework.ContinuousEntropyDensityVersionsAt context.protocol) :
    context.interpretAtom .pathRatioCalculation ∧
      context.interpretAtom .distributionCalculation ∧
        context.interpretAtom .reverseDistributionNormalized ∧
          context.interpretAtom .entropyIntegralCalculation := by
  obtain ⟨endpoints, domain⟩ :=
    context.framework.general_setup_retains_actual_path_integral context.protocol setup
  exact ⟨context.framework.source_endpoint_data_derives_path_weight_ratio_calculation
      context.protocol domain.2.2.2.2.2.2.1 endpoints,
    context.framework.source_path_integral_derives_continuous_density_fluctuation_calculation
      context.protocol domain presentation versions,
    context.framework.source_path_integral_normalizes_reverse_entropy_law context.protocol domain,
    context.framework.actual_measure_law_derives_entropy_integral_calculation context.protocol⟩

def interpretFormula
    (context : SemanticContext State Path Protocol Ensemble)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext State Path Protocol Ensemble) :
    List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext State Path Protocol Ensemble) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext State Path Protocol Ensemble)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext State Path Protocol Ensemble)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext State Path Protocol Ensemble)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext State Path Protocol Ensemble)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext State Path Protocol Ensemble)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem general_fluctuation_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (setup :
      context.framework.GeneralFluctuationSetup context.protocol)
    (microscopic :
      context.framework.MicroscopicReversibilityEquation context.protocol)
    (entropy :
      context.framework.EntropyProductionEquation context.protocol)
    (oddness :
      context.framework.EntropyProductionOddUnderReversal context.protocol)
    (pathCalculation :
      context.framework.PathWeightRatioCalculation context.protocol)
    (distributionCalculation :
      context.framework.DistributionPushforwardCalculation context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFluctuation := by
  have setupClaim := atomClaim context .setup .generalSetup (by rfl) setup
  have microscopicClaim := atomClaim context .microReversibility
    .microscopicReversibility (by rfl) microscopic
  have entropyClaim := atomClaim context .entropyEquation .entropyDefinition
    (by rfl) entropy
  have oddnessClaim := atomClaim context .oddness .entropyOddness
    (by rfl) oddness
  have pathCalculationClaim := atomClaim context .pathCalculation
    .pathRatioCalculation (by rfl) pathCalculation
  have distributionCalculationClaim := atomClaim context
    .distributionPushforward .distributionCalculation
      (by rfl) distributionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalFluctuationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralSetup, .stateMicroscopicReversibility,
        .distinguishPathReversibilityFromStateDetailedBalance,
        .stateEntropyDefinition, .stateEntropyOddness,
        .statePathRatioCalculation, .stateDistributionCalculation,
        .derivePathRatio, .deriveFluctuationRelation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGeneralSetup
        .setup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateMicroscopicReversibility
        .microReversibility (by decide) microscopicClaim
    · apply certifyPremiseAwareStep context
        .distinguishPathReversibilityFromStateDetailedBalance
          [.microReversibility] .pathStateBalanceDistinction (by decide)
      intro premises
      have microscopicFromPremises := atomOfPremise context
        [.microReversibility] premises .microReversibility
          .microscopicReversibility (by simp) (by rfl)
      exact atomClaim context .pathStateBalanceDistinction
        .microscopicPathStateBalanceDistinction (by rfl)
        (context.framework
          |>.microscopic_reversibility_retains_physical_state_balance_independence
            context.protocol microscopicFromPremises)
    · exact certifyPremiseFreeStep context .stateEntropyDefinition
        .entropyEquation (by decide) entropyClaim
    · exact certifyPremiseFreeStep context .stateEntropyOddness
        .oddness (by decide) oddnessClaim
    · exact certifyPremiseFreeStep context .statePathRatioCalculation
        .pathCalculation (by decide) pathCalculationClaim
    · exact certifyPremiseFreeStep context .stateDistributionCalculation
        .distributionPushforward (by decide) distributionCalculationClaim
    · apply certifyPremiseAwareStep context .derivePathRatio
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation]
          .pathRatio (by decide)
      intro premises
      have microscopicFromPremises := atomOfPremise context
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation]
          premises .microReversibility .microscopicReversibility
            (by simp) (by rfl)
      have entropyFromPremises := atomOfPremise context
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation]
          premises .entropyEquation .entropyDefinition (by simp) (by rfl)
      have oddnessFromPremises := atomOfPremise context
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation]
          premises .oddness .entropyOddness (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.microReversibility, .entropyEquation, .oddness, .pathCalculation]
          premises .pathCalculation .pathRatioCalculation (by simp) (by rfl)
      exact atomClaim context .pathRatio .pathWeightRatio (by rfl)
        (calculationFromPremises microscopicFromPremises
          entropyFromPremises oddnessFromPremises)
    · apply certifyPremiseAwareStep context .deriveFluctuationRelation
        [.setup, .pathRatio, .oddness, .distributionPushforward]
          .fluctuationTheorem (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .pathRatio, .oddness, .distributionPushforward]
          premises .setup .generalSetup (by simp) (by rfl)
      have pathRatioFromPremises := atomOfPremise context
        [.setup, .pathRatio, .oddness, .distributionPushforward]
          premises .pathRatio .pathWeightRatio (by simp) (by rfl)
      have oddnessFromPremises := atomOfPremise context
        [.setup, .pathRatio, .oddness, .distributionPushforward]
          premises .oddness .entropyOddness (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.setup, .pathRatio, .oddness, .distributionPushforward]
          premises .distributionPushforward .distributionCalculation
            (by simp) (by rfl)
      exact atomClaim context .fluctuationTheorem .fluctuationRelation
        (by rfl)
        (calculationFromPremises
          (context.framework.general_setup_retains_reversal_transport
            context.protocol setupFromPremises)
          pathRatioFromPremises oddnessFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalFluctuationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .generalFluctuation generalFluctuationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem actual_path_measure_realizes_general_fluctuation_route
    (context : SemanticContext State Path Protocol Ensemble)
    (setup : context.framework.GeneralFluctuationSetup context.protocol)
    (microscopic : context.framework.MicroscopicReversibilityEquation context.protocol)
    (entropy : context.framework.EntropyProductionEquation context.protocol)
    (oddness : context.framework.EntropyProductionOddUnderReversal context.protocol)
    (presentation : context.framework.EntropyDistributionPresentationAt context.protocol)
    (versions : context.framework.ContinuousEntropyDensityVersionsAt context.protocol) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .generalFluctuation := by
  have calculations := context.actual_path_measure_realizes_source_calculations
    setup presentation versions
  exact context.general_fluctuation_route_is_semantically_realized
    setup microscopic entropy oddness calculations.1 calculations.2.1

theorem entropy_identity_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFluctuation)
    (normalized :
      context.framework.ReverseEntropyDistributionNormalized
        context.protocol)
    (averageDefinition :
      context.framework.EntropyExponentialAverageDefinition
        context.protocol)
    (integralCalculation :
      context.framework.EntropyIntegralCalculation context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyIdentity := by
  have normalizedClaim := atomClaim context .reverseNormalization
    .reverseDistributionNormalized (by rfl) normalized
  have averageClaim := atomClaim context .entropyAverage
    .entropyAverageDefinition (by rfl) averageDefinition
  have integralClaim := atomClaim context .entropyIntegration
    .entropyIntegralCalculation (by rfl) integralCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        entropyIdentityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReverseNormalization, .stateEntropyAverageDefinition,
        .stateEntropyIntegralCalculation, .deriveEntropyIdentity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReverseNormalization
        .reverseNormalization (by decide) normalizedClaim
    · exact certifyPremiseFreeStep context .stateEntropyAverageDefinition
        .entropyAverage (by decide) averageClaim
    · exact certifyPremiseFreeStep context .stateEntropyIntegralCalculation
        .entropyIntegration (by decide) integralClaim
    · apply certifyPremiseAwareStep context .deriveEntropyIdentity
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration]
          .exponentialEntropyIdentity (by decide)
      intro premises
      have relationFromPremises := atomOfPremise context
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration]
          premises .fluctuationTheorem .fluctuationRelation
            (by simp) (by rfl)
      have normalizedFromPremises := atomOfPremise context
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration]
          premises .reverseNormalization .reverseDistributionNormalized
            (by simp) (by rfl)
      have averageFromPremises := atomOfPremise context
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration]
          premises .entropyAverage .entropyAverageDefinition
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fluctuationTheorem, .reverseNormalization, .entropyAverage,
          .entropyIntegration]
          premises .entropyIntegration .entropyIntegralCalculation
            (by simp) (by rfl)
      exact atomClaim context .exponentialEntropyIdentity .entropyIdentity
        (by rfl)
        (calculationFromPremises relationFromPremises
          normalizedFromPremises averageFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.generalFluctuation] := by
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using generalCertificate
  exact certifyRoute context .entropyIdentity entropyIdentityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem actual_path_measure_realizes_entropy_identity_route
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFluctuation)
    (domain : context.framework.PathIntegralRealizationAt context.protocol)
    (averageDefinition : context.framework.EntropyExponentialAverageDefinition context.protocol) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .entropyIdentity :=
  context.entropy_identity_route_is_semantically_realized generalCertificate
    (context.framework.source_path_integral_normalizes_reverse_entropy_law context.protocol domain)
    averageDefinition
    (context.framework.actual_measure_law_derives_entropy_integral_calculation context.protocol)

theorem mean_entropy_second_law_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFluctuation)
    (entropyIdentityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyIdentity)
    (jensenCalculation :
      context.framework.EntropyJensenCalculation context.protocol)
    (meanDefinition :
      context.framework.MeanEntropyDefinition context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .meanEntropySecondLaw := by
  have jensenClaim := atomClaim context .entropyJensen
    .entropyJensenCalculation (by rfl) jensenCalculation
  have meanClaim := atomClaim context .entropyMean .meanEntropyDefinition
    (by rfl) meanDefinition
  have stepsSound :
      argument.StepsSound context.interpretAtom
        meanEntropySecondLawRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEntropyJensenCalculation, .stateMeanEntropyDefinition,
        .deriveMeanSecondLaw]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEntropyJensenCalculation
        .entropyJensen (by decide) jensenClaim
    · exact certifyPremiseFreeStep context .stateMeanEntropyDefinition
        .entropyMean (by decide) meanClaim
    · apply certifyPremiseAwareStep context .deriveMeanSecondLaw
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen]
          .secondLawMean (by decide)
      intro premises
      have identityFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen]
          premises .exponentialEntropyIdentity .entropyIdentity
            (by simp) (by rfl)
      have averageFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen]
          premises .entropyAverage .entropyAverageDefinition
            (by simp) (by rfl)
      have meanFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen]
          premises .entropyMean .meanEntropyDefinition (by simp) (by rfl)
      have jensenFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .entropyMean,
          .entropyJensen]
          premises .entropyJensen .entropyJensenCalculation
            (by simp) (by rfl)
      exact atomClaim context .secondLawMean .meanEntropyNonnegative
        (by rfl)
        (context.framework
          |>.entropy_identity_implies_nonnegative_mean_through_shared_convexity
            context.protocol identityFromPremises averageFromPremises
              meanFromPremises jensenFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.entropyIdentity, .generalFluctuation] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact entropyIdentityCertificate
    · exact generalCertificate
  exact certifyRoute context .meanEntropySecondLaw meanEntropySecondLawRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem equilibrium_work_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFluctuation)
    (entropyIdentityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyIdentity)
    (equilibriumSetup :
      context.framework.EquilibriumEndpointSetup context.protocol)
    (canonical :
      context.framework.CanonicalEndpointDensityEquations context.protocol)
    (energyDifference :
      context.framework.EnergyChangeEndpointEquation context.protocol)
    (firstLaw :
      context.framework.FirstLawEquation context.protocol)
    (bathEntropy :
      context.framework.SingleHeatBathEntropyEquation context.protocol)
    (heatOdd :
      context.framework.HeatIsOddUnderReversal context.protocol)
    (equilibriumCalculation :
      context.framework.EquilibriumEntropyWorkCalculation context.protocol)
    (workDistributionCalculation :
      context.framework.WorkDistributionTransferCalculation context.protocol)
    (workAverageDefinition :
      context.framework.WorkExponentialAverageDefinition context.protocol)
    (workIdentityCalculation :
      context.framework.EntropyIdentityToWorkRelationCalculation
        context.protocol)
    (betaPositive : 0 < context.framework.beta)
    (meanWorkDefinition :
      context.framework.MeanWorkDefinition context.protocol)
    (workJensenCalculation :
      context.framework.WorkJensenCalculation context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumWork := by
  have equilibriumSetupClaim :=
    atomClaim context .equilibriumEndpoints .equilibriumSetup
      (by rfl) equilibriumSetup
  have canonicalClaim :=
    atomClaim context .canonicalDensities .canonicalEndpointDensities
      (by rfl) canonical
  have energyClaim :=
    atomClaim context .endpointEnergyDifference .energyDifferenceEquation
      (by rfl) energyDifference
  have firstLawClaim :=
    atomClaim context .firstLaw .firstLawEquation (by rfl) firstLaw
  have bathClaim :=
    atomClaim context .bathEntropy .bathEntropyEquation
      (by rfl) bathEntropy
  have heatOddClaim :=
    atomClaim context .heatOdd .heatOddness (by rfl) heatOdd
  have reductionCalculationClaim :=
    atomClaim context .equilibriumReduction
      .equilibriumReductionCalculation (by rfl) equilibriumCalculation
  have workDistributionCalculationClaim :=
    atomClaim context .workDistributionTransfer
      .workDistributionCalculation (by rfl) workDistributionCalculation
  have workCoefficientClaim :=
    atomClaim context .workCoefficientComparison .printedWorkCoefficientComparison
      (by rfl) (context.framework.original_work_coefficient_comparison context.protocol)
  have workAverageClaim :=
    atomClaim context .workAverage .workAverageDefinition
      (by rfl) workAverageDefinition
  have workIdentityCalculationClaim :=
    atomClaim context .workIdentityTransfer .workIdentityCalculation
      (by rfl) workIdentityCalculation
  have betaClaim :=
    atomClaim context .positiveBeta .betaPositive (by rfl) betaPositive
  have meanWorkClaim :=
    atomClaim context .workMean .meanWorkDefinition
      (by rfl) meanWorkDefinition
  have workJensenClaim :=
    atomClaim context .workJensen .workJensenCalculation
      (by rfl) workJensenCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        equilibriumWorkRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquilibriumSetup, .stateCanonicalDensities,
        .stateEndpointEnergyDifference, .stateFirstLaw, .stateBathEntropy,
        .stateHeatOddness, .stateEquilibriumReduction, .deriveEntropyWork,
        .stateWorkDistributionCalculation, .deriveWorkFluctuation,
        .comparePrintedWorkCoefficient,
        .stateWorkAverageDefinition, .stateWorkIdentityCalculation,
        .deriveWorkIdentity, .statePositiveBeta, .stateMeanWorkDefinition,
        .stateWorkJensenCalculation, .deriveMeanWorkBound]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEquilibriumSetup
        .equilibriumEndpoints (by decide) equilibriumSetupClaim
    · exact certifyPremiseFreeStep context .stateCanonicalDensities
        .canonicalDensities (by decide) canonicalClaim
    · exact certifyPremiseFreeStep context .stateEndpointEnergyDifference
        .endpointEnergyDifference (by decide) energyClaim
    · exact certifyPremiseFreeStep context .stateFirstLaw
        .firstLaw (by decide) firstLawClaim
    · exact certifyPremiseFreeStep context .stateBathEntropy
        .bathEntropy (by decide) bathClaim
    · exact certifyPremiseFreeStep context .stateHeatOddness
        .heatOdd (by decide) heatOddClaim
    · exact certifyPremiseFreeStep context .stateEquilibriumReduction
        .equilibriumReduction (by decide) reductionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveEntropyWork
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          .entropyWork (by decide)
      intro premises
      have equilibriumFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .equilibriumEndpoints .equilibriumSetup
            (by simp) (by rfl)
      have canonicalFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .canonicalDensities .canonicalEndpointDensities
            (by simp) (by rfl)
      have energyFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .endpointEnergyDifference .energyDifferenceEquation
            (by simp) (by rfl)
      have firstLawFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .firstLaw .firstLawEquation (by simp) (by rfl)
      have bathFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .bathEntropy .bathEntropyEquation (by simp) (by rfl)
      have heatOddFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .heatOdd .heatOddness (by simp) (by rfl)
      have entropyFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .entropyEquation .entropyDefinition (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumEndpoints, .canonicalDensities,
          .endpointEnergyDifference, .firstLaw, .bathEntropy, .heatOdd,
          .entropyEquation, .equilibriumReduction]
          premises .equilibriumReduction .equilibriumReductionCalculation
            (by simp) (by rfl)
      have result := calculationFromPremises equilibriumFromPremises
        canonicalFromPremises entropyFromPremises energyFromPremises
          firstLawFromPremises bathFromPremises heatOddFromPremises
      exact atomClaim context .entropyWork .entropyWorkEquation
        (by rfl) result.2
    · exact certifyPremiseFreeStep context .stateWorkDistributionCalculation
        .workDistributionTransfer (by decide) workDistributionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveWorkFluctuation
        [.fluctuationTheorem, .entropyWork, .workDistributionTransfer]
          .workFluctuation (by decide)
      intro premises
      have relationFromPremises := atomOfPremise context
        [.fluctuationTheorem, .entropyWork, .workDistributionTransfer]
          premises .fluctuationTheorem .fluctuationRelation
            (by simp) (by rfl)
      have entropyWorkFromPremises := atomOfPremise context
        [.fluctuationTheorem, .entropyWork, .workDistributionTransfer]
          premises .entropyWork .entropyWorkEquation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fluctuationTheorem, .entropyWork, .workDistributionTransfer]
          premises .workDistributionTransfer .workDistributionCalculation
            (by simp) (by rfl)
      exact atomClaim context .workFluctuation .workFluctuationRelation
        (by rfl)
        (calculationFromPremises relationFromPremises
          entropyWorkFromPremises)
    · exact certifyPremiseFreeStep context .comparePrintedWorkCoefficient
        .workCoefficientComparison (by decide) workCoefficientClaim
    · exact certifyPremiseFreeStep context .stateWorkAverageDefinition
        .workAverage (by decide) workAverageClaim
    · exact certifyPremiseFreeStep context .stateWorkIdentityCalculation
        .workIdentityTransfer (by decide) workIdentityCalculationClaim
    · apply certifyPremiseAwareStep context .deriveWorkIdentity
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          .jarzynskiRelation (by decide)
      intro premises
      have identityFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          premises .exponentialEntropyIdentity .entropyIdentity
            (by simp) (by rfl)
      have entropyAverageFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          premises .entropyAverage .entropyAverageDefinition
            (by simp) (by rfl)
      have workAverageFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          premises .workAverage .workAverageDefinition (by simp) (by rfl)
      have entropyWorkFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          premises .entropyWork .entropyWorkEquation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exponentialEntropyIdentity, .entropyAverage, .workAverage,
          .entropyWork, .workIdentityTransfer]
          premises .workIdentityTransfer .workIdentityCalculation
            (by simp) (by rfl)
      exact atomClaim context .jarzynskiRelation .nonequilibriumWorkRelation
        (by rfl)
        (calculationFromPremises entropyAverageFromPremises
          workAverageFromPremises identityFromPremises entropyWorkFromPremises)
    · exact certifyPremiseFreeStep context .statePositiveBeta
        .positiveBeta (by decide) betaClaim
    · exact certifyPremiseFreeStep context .stateMeanWorkDefinition
        .workMean (by decide) meanWorkClaim
    · exact certifyPremiseFreeStep context .stateWorkJensenCalculation
        .workJensen (by decide) workJensenClaim
    · apply certifyPremiseAwareStep context .deriveMeanWorkBound
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          .workBound (by decide)
      intro premises
      have relationFromPremises := atomOfPremise context
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          premises .jarzynskiRelation .nonequilibriumWorkRelation
            (by simp) (by rfl)
      have betaFromPremises := atomOfPremise context
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          premises .positiveBeta .betaPositive (by simp) (by rfl)
      have averageFromPremises := atomOfPremise context
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          premises .workAverage .workAverageDefinition (by simp) (by rfl)
      have meanFromPremises := atomOfPremise context
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          premises .workMean .meanWorkDefinition (by simp) (by rfl)
      have jensenFromPremises := atomOfPremise context
        [.jarzynskiRelation, .positiveBeta, .workAverage, .workMean,
          .workJensen]
          premises .workJensen .workJensenCalculation (by simp) (by rfl)
      exact atomClaim context .workBound .meanWorkBound (by rfl)
        (context.framework
          |>.nonequilibrium_work_relation_implies_mean_work_bound_through_shared_convexity
            context.protocol relationFromPremises betaFromPremises
              averageFromPremises meanFromPremises jensenFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.generalFluctuation, .entropyIdentity] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact generalCertificate
    · exact entropyIdentityCertificate
  exact certifyRoute context .equilibriumWork equilibriumWorkRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem steady_state_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFluctuation)
    (steadySetup :
      context.framework.TimeSymmetricSteadyStateSetup context.protocol)
    (steadyCalculation :
      context.framework.SteadyStateReversalCalculation context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .steadyState := by
  have setupClaim := atomClaim context .steadySetup .steadyStateSetup
    (by rfl) steadySetup
  have calculationClaim := atomClaim context .steadyReversal
    .steadyStateReversalCalculation (by rfl) steadyCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        steadyStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSteadySetup, .stateSteadyReversalCalculation,
        .deriveSteadyOddness, .deriveSelfReverseDistributions,
        .deriveSteadyFluctuation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSteadySetup
        .steadySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateSteadyReversalCalculation
        .steadyReversal (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSteadyOddness
        [.steadySetup, .steadyReversal] .steadyOddness (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.steadySetup, .steadyReversal] premises .steadySetup
          .steadyStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.steadySetup, .steadyReversal] premises .steadyReversal
          .steadyStateReversalCalculation (by simp) (by rfl)
      exact atomClaim context .steadyOddness .steadyStateEntropyOddness
        (by rfl) (calculationFromPremises setupFromPremises).1
    · apply certifyPremiseAwareStep context .deriveSelfReverseDistributions
        [.steadySetup, .steadyReversal] .selfReverseDistributions
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.steadySetup, .steadyReversal] premises .steadySetup
          .steadyStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.steadySetup, .steadyReversal] premises .steadyReversal
          .steadyStateReversalCalculation (by simp) (by rfl)
      exact atomClaim context .selfReverseDistributions
        .forwardReverseDistributionsCoincide (by rfl)
        (calculationFromPremises setupFromPremises).2
    · apply certifyPremiseAwareStep context .deriveSteadyFluctuation
        [.fluctuationTheorem, .selfReverseDistributions]
          .steadyFluctuation (by decide)
      intro premises
      have relationFromPremises := atomOfPremise context
        [.fluctuationTheorem, .selfReverseDistributions]
          premises .fluctuationTheorem .fluctuationRelation
            (by simp) (by rfl)
      have distributionsFromPremises := atomOfPremise context
        [.fluctuationTheorem, .selfReverseDistributions]
          premises .selfReverseDistributions
            .forwardReverseDistributionsCoincide (by simp) (by rfl)
      exact atomClaim context .steadyFluctuation
        .steadyStateFluctuationRelation (by rfl) (by
          intro production
          rw [relationFromPremises.2.2 production,
            distributionsFromPremises (-production)])
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.generalFluctuation] := by
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using generalCertificate
  exact certifyRoute context .steadyState steadyStateRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem long_time_approximations_route_is_semantically_realized
    (context : SemanticContext State Path Protocol Ensemble)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFluctuation)
    (steadyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .steadyState)
    (longTime :
      context.framework.measuredLongComparedWithRelaxation
        context.protocol)
    (dominance :
      context.framework.LongTimeHeatDominance
        context.protocol context.tolerance)
    (heatCalculation :
      context.framework.LongTimeHeatApproximationCalculation
        context.protocol context.tolerance)
    (weakCorrelation :
      context.framework.weaklyCorrelatedEntropyIncrements context.protocol)
    (gaussian :
      context.framework.gaussianEntropyProduction context.protocol)
    (gaussianCalculation :
      context.framework.GaussianLongTimeCalculation context.protocol) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longTimeApproximations := by
  have longTimeClaim := atomClaim context .longTimeRegime .longTimeSetup
    (by rfl) longTime
  have dominanceClaim := atomClaim context .heatDominates .heatDominance
    (by rfl) dominance
  have heatCalculationClaim := atomClaim context .heatTransfer
    .heatApproximationCalculation (by rfl) heatCalculation
  have weakClaim := atomClaim context .weakCorrelation
    .weaklyCorrelatedIncrements (by rfl) weakCorrelation
  have gaussianClaim := atomClaim context .gaussianDistribution
    .gaussianEntropyProduction (by rfl) gaussian
  have gaussianCalculationClaim := atomClaim context .gaussianTransfer
    .gaussianCalculation (by rfl) gaussianCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        longTimeApproximationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLongTimeRegime, .stateHeatDominance,
        .stateHeatApproximationCalculation, .deriveHeatApproximation,
        .stateWeakCorrelation, .stateGaussianDistribution,
        .stateGaussianCalculation, .deriveFluctuationDissipation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLongTimeRegime
        .longTimeRegime (by decide) longTimeClaim
    · exact certifyPremiseFreeStep context .stateHeatDominance
        .heatDominates (by decide) dominanceClaim
    · exact certifyPremiseFreeStep context .stateHeatApproximationCalculation
        .heatTransfer (by decide) heatCalculationClaim
    · apply certifyPremiseAwareStep context .deriveHeatApproximation
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer]
          .heatApproximation (by decide)
      intro premises
      have steadyFromPremises := atomOfPremise context
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer]
          premises .steadyFluctuation .steadyStateFluctuationRelation
            (by simp) (by rfl)
      have longFromPremises := atomOfPremise context
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer]
          premises .longTimeRegime .longTimeSetup (by simp) (by rfl)
      have dominanceFromPremises := atomOfPremise context
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer]
          premises .heatDominates .heatDominance (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.steadyFluctuation, .longTimeRegime, .heatDominates, .heatTransfer]
          premises .heatTransfer .heatApproximationCalculation
            (by simp) (by rfl)
      exact atomClaim context .heatApproximation
        .heatFluctuationApproximation (by rfl)
        (calculationFromPremises longFromPremises dominanceFromPremises
          steadyFromPremises)
    · exact certifyPremiseFreeStep context .stateWeakCorrelation
        .weakCorrelation (by decide) weakClaim
    · exact certifyPremiseFreeStep context .stateGaussianDistribution
        .gaussianDistribution (by decide) gaussianClaim
    · exact certifyPremiseFreeStep context .stateGaussianCalculation
        .gaussianTransfer (by decide) gaussianCalculationClaim
    · apply certifyPremiseAwareStep context .deriveFluctuationDissipation
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          .fluctuationDissipation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .steadySetup .steadyStateSetup (by simp) (by rfl)
      have steadyFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .steadyFluctuation .steadyStateFluctuationRelation
            (by simp) (by rfl)
      have longFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .longTimeRegime .longTimeSetup (by simp) (by rfl)
      have weakFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .weakCorrelation .weaklyCorrelatedIncrements
            (by simp) (by rfl)
      have gaussianFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .gaussianDistribution .gaussianEntropyProduction
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.steadySetup, .steadyFluctuation, .longTimeRegime,
          .weakCorrelation, .gaussianDistribution, .gaussianTransfer]
          premises .gaussianTransfer .gaussianCalculation
            (by simp) (by rfl)
      exact atomClaim context .fluctuationDissipation
        .gaussianFluctuationDissipation (by rfl)
        (calculationFromPremises longFromPremises weakFromPremises
          gaussianFromPremises setupFromPremises.2.1 steadyFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.steadyState, .generalFluctuation] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact steadyCertificate
    · exact generalCertificate
  exact certifyRoute context .longTimeApproximations
    longTimeApproximationsRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext State Path Protocol Ensemble)
    (generalSetup :
      context.framework.GeneralFluctuationSetup context.protocol)
    (microscopic :
      context.framework.MicroscopicReversibilityEquation context.protocol)
    (entropy :
      context.framework.EntropyProductionEquation context.protocol)
    (oddness :
      context.framework.EntropyProductionOddUnderReversal context.protocol)
    (pathCalculation :
      context.framework.PathWeightRatioCalculation context.protocol)
    (distributionCalculation :
      context.framework.DistributionPushforwardCalculation context.protocol)
    (normalized :
      context.framework.ReverseEntropyDistributionNormalized context.protocol)
    (entropyAverageDefinition :
      context.framework.EntropyExponentialAverageDefinition context.protocol)
    (integralCalculation :
      context.framework.EntropyIntegralCalculation context.protocol)
    (entropyJensenCalculation :
      context.framework.EntropyJensenCalculation context.protocol)
    (meanEntropyDefinition :
      context.framework.MeanEntropyDefinition context.protocol)
    (equilibriumSetup :
      context.framework.EquilibriumEndpointSetup context.protocol)
    (canonical :
      context.framework.CanonicalEndpointDensityEquations context.protocol)
    (energyDifference :
      context.framework.EnergyChangeEndpointEquation context.protocol)
    (firstLaw :
      context.framework.FirstLawEquation context.protocol)
    (bathEntropy :
      context.framework.SingleHeatBathEntropyEquation context.protocol)
    (heatOdd :
      context.framework.HeatIsOddUnderReversal context.protocol)
    (equilibriumCalculation :
      context.framework.EquilibriumEntropyWorkCalculation context.protocol)
    (workDistributionCalculation :
      context.framework.WorkDistributionTransferCalculation context.protocol)
    (workAverageDefinition :
      context.framework.WorkExponentialAverageDefinition context.protocol)
    (workIdentityCalculation :
      context.framework.EntropyIdentityToWorkRelationCalculation
        context.protocol)
    (betaPositive : 0 < context.framework.beta)
    (meanWorkDefinition :
      context.framework.MeanWorkDefinition context.protocol)
    (workJensenCalculation :
      context.framework.WorkJensenCalculation context.protocol)
    (steadySetup :
      context.framework.TimeSymmetricSteadyStateSetup context.protocol)
    (steadyCalculation :
      context.framework.SteadyStateReversalCalculation context.protocol)
    (longTime :
      context.framework.measuredLongComparedWithRelaxation context.protocol)
    (dominance :
      context.framework.LongTimeHeatDominance
        context.protocol context.tolerance)
    (heatCalculation :
      context.framework.LongTimeHeatApproximationCalculation
        context.protocol context.tolerance)
    (weakCorrelation :
      context.framework.weaklyCorrelatedEntropyIncrements context.protocol)
    (gaussian :
      context.framework.gaussianEntropyProduction context.protocol)
    (gaussianCalculation :
      context.framework.GaussianLongTimeCalculation context.protocol) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have generalCertificate :=
    general_fluctuation_route_is_semantically_realized context generalSetup
      microscopic entropy oddness pathCalculation distributionCalculation
  have entropyIdentityCertificate :=
    entropy_identity_route_is_semantically_realized context
      generalCertificate normalized entropyAverageDefinition integralCalculation
  have meanEntropyCertificate :=
    mean_entropy_second_law_route_is_semantically_realized context
      generalCertificate entropyIdentityCertificate entropyJensenCalculation
        meanEntropyDefinition
  have equilibriumCertificate :=
    equilibrium_work_route_is_semantically_realized context generalCertificate
      entropyIdentityCertificate equilibriumSetup canonical energyDifference
        firstLaw bathEntropy heatOdd equilibriumCalculation
          workDistributionCalculation workAverageDefinition
            workIdentityCalculation betaPositive meanWorkDefinition
              workJensenCalculation
  have steadyCertificate :=
    steady_state_route_is_semantically_realized context generalCertificate
      steadySetup steadyCalculation
  have longTimeCertificate :=
    long_time_approximations_route_is_semantically_realized context
      generalCertificate steadyCertificate longTime dominance heatCalculation
        weakCorrelation gaussian gaussianCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.generalFluctuation, .entropyIdentity, .meanEntropySecondLaw,
      .equilibriumWork, .steadyState, .longTimeApproximations]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact generalCertificate
  · exact entropyIdentityCertificate
  · exact meanEntropyCertificate
  · exact equilibriumCertificate
  · exact steadyCertificate
  · exact longTimeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext State Path Protocol Ensemble)
    (generalSetup :
      context.framework.GeneralFluctuationSetup context.protocol)
    (microscopic :
      context.framework.MicroscopicReversibilityEquation context.protocol)
    (entropy :
      context.framework.EntropyProductionEquation context.protocol)
    (oddness :
      context.framework.EntropyProductionOddUnderReversal context.protocol)
    (pathCalculation :
      context.framework.PathWeightRatioCalculation context.protocol)
    (distributionCalculation :
      context.framework.DistributionPushforwardCalculation context.protocol)
    (normalized :
      context.framework.ReverseEntropyDistributionNormalized context.protocol)
    (entropyAverageDefinition :
      context.framework.EntropyExponentialAverageDefinition context.protocol)
    (integralCalculation :
      context.framework.EntropyIntegralCalculation context.protocol)
    (entropyJensenCalculation :
      context.framework.EntropyJensenCalculation context.protocol)
    (meanEntropyDefinition :
      context.framework.MeanEntropyDefinition context.protocol)
    (equilibriumSetup :
      context.framework.EquilibriumEndpointSetup context.protocol)
    (canonical :
      context.framework.CanonicalEndpointDensityEquations context.protocol)
    (energyDifference :
      context.framework.EnergyChangeEndpointEquation context.protocol)
    (firstLaw :
      context.framework.FirstLawEquation context.protocol)
    (bathEntropy :
      context.framework.SingleHeatBathEntropyEquation context.protocol)
    (heatOdd :
      context.framework.HeatIsOddUnderReversal context.protocol)
    (equilibriumCalculation :
      context.framework.EquilibriumEntropyWorkCalculation context.protocol)
    (workDistributionCalculation :
      context.framework.WorkDistributionTransferCalculation context.protocol)
    (workAverageDefinition :
      context.framework.WorkExponentialAverageDefinition context.protocol)
    (workIdentityCalculation :
      context.framework.EntropyIdentityToWorkRelationCalculation
        context.protocol)
    (betaPositive : 0 < context.framework.beta)
    (meanWorkDefinition :
      context.framework.MeanWorkDefinition context.protocol)
    (workJensenCalculation :
      context.framework.WorkJensenCalculation context.protocol)
    (steadySetup :
      context.framework.TimeSymmetricSteadyStateSetup context.protocol)
    (steadyCalculation :
      context.framework.SteadyStateReversalCalculation context.protocol)
    (longTime :
      context.framework.measuredLongComparedWithRelaxation context.protocol)
    (dominance :
      context.framework.LongTimeHeatDominance
        context.protocol context.tolerance)
    (heatCalculation :
      context.framework.LongTimeHeatApproximationCalculation
        context.protocol context.tolerance)
    (weakCorrelation :
      context.framework.weaklyCorrelatedEntropyIncrements context.protocol)
    (gaussian :
      context.framework.gaussianEntropyProduction context.protocol)
    (gaussianCalculation :
      context.framework.GaussianLongTimeCalculation context.protocol) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context generalSetup microscopic
    entropy oddness pathCalculation distributionCalculation normalized
      entropyAverageDefinition integralCalculation entropyJensenCalculation
        meanEntropyDefinition equilibriumSetup canonical energyDifference
          firstLaw bathEntropy heatOdd equilibriumCalculation
            workDistributionCalculation workAverageDefinition
              workIdentityCalculation betaPositive meanWorkDefinition
                workJensenCalculation steadySetup steadyCalculation
                  longTime dominance heatCalculation weakCorrelation gaussian
                    gaussianCalculation

end SemanticContext

end PhysicsLogic.Papers.Crooks1999
