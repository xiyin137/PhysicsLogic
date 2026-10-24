import PhysicsLogic.Papers.Miller1964
import PhysicsLogic.Papers.Miller1964.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Miller 1964

Every source-map atom is interpreted through Miller's paper-local stellar
dynamics, numerical, force-law, interpretation, and scope semantics. Every
named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Miller1964

open PhysicsLogic.Logic

structure SemanticContext (T : MillerTypes) where
  framework : MillerFramework T

namespace SemanticContext

variable {T : MillerTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .parallelExperimentSetup =>
      context.framework.ParallelExperimentSetup
  | .trajectoryDeterminismRealization =>
      context.framework.StellarDynamicsDeterminismRealization
  | .parallelSeparationCalculation =>
      context.framework.ParallelSeparationCalculation
  | .parallelSeparationSourceFormula =>
      context.framework.ParallelSeparationSourceFormulaAt
  | .trajectoryDivergence =>
      context.framework.EstablishedParallelTrajectoryDivergence
  | .encounterAmplificationCalculation =>
      context.framework.EncounterAmplificationCalculation
  | .encounterAmplificationSourceFormula =>
      context.framework.EncounterAmplificationSourceFormulaAt
  | .closeEncounterAmplification =>
      context.framework.closeEncounterAmplificationAt
        context.framework.selectedSystem context.framework.stellarRegime
  | .collectiveScalingCalculation =>
      context.framework.CollectiveScalingCalculation
  | .collectiveInverseSquareScaling =>
      context.framework.EstablishedCollectiveInverseSquareDivergence
  | .shortRangeComparisonCalculation =>
      context.framework.ShortRangeForceComparisonCalculation
  | .noShortRangeCollectiveScaling =>
      ¬context.framework.shortRangeCollectiveScalingAt
        context.framework.selectedSystem
          context.framework.shortRangeRepulsiveForce
            context.framework.stellarRegime
  | .irreversibilityInterpretationBridge =>
      context.framework.IrreversibilityInterpretationBridge
  | .qualifiedMacroscopicIrreversibility =>
      context.framework.EstablishedQualifiedIrreversibility
  | .pointPredictionReliabilityBridge =>
      context.framework.PointPredictionReliabilityBridge
  | .individualPredictionLimitation =>
      context.framework.IndividualPredictionLimitation
  | .ensembleValidityUnresolved =>
      context.framework.EnsembleAverageValidityUnresolved
  | .sharedFinitePrecisionPredictabilityLimit =>
      context.framework.toSharedTrajectoryContext
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          context.framework.selectedFinitePrecisionTrajectoryModel

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- The collective source atom retains every actual particle-count sample. -/
theorem collective_atom_retains_all_six_reported_particle_counts
    (context : SemanticContext T)
    (collective : context.interpretAtom .collectiveInverseSquareScaling) :
    ∀ countValue ∈ MillerFramework.reportedCollectiveParticleCounts,
      ∃ sampledCount,
        context.framework.particleCountValueAt sampledCount = countValue ∧
          context.framework.CollectiveRateSampleAt sampledCount
            context.framework.stellarRegime :=
  context.framework
    |>.collective_divergence_retains_all_reported_particle_counts collective

/-- The selected collective source claim contains the actual measured band. -/
theorem collective_atom_retains_measured_dimensionless_growth_band
    (context : SemanticContext T)
    (collective : context.interpretAtom .collectiveInverseSquareScaling) :
    (1 / 5 : Real) ≤
        context.framework.meanEncounterIntervalValueAt
              context.framework.selectedSystem *
            context.framework.separationRateValueAt
              context.framework.measuredSeparationRate /
              (context.framework.particleCountValueAt
                context.framework.selectedParticleCount : Real) ∧
      context.framework.meanEncounterIntervalValueAt
              context.framework.selectedSystem *
            context.framework.separationRateValueAt
              context.framework.measuredSeparationRate /
              (context.framework.particleCountValueAt
                context.framework.selectedParticleCount : Real) ≤
        (3 / 10 : Real) :=
  context.framework
    |>.collective_divergence_retains_reported_dimensionless_rate_band collective

/-- The reported relaxation scale is positive and bounded, not exact. -/
theorem collective_atom_retains_bounded_positive_relaxation_time
    (context : SemanticContext T)
    (collective : context.interpretAtom .collectiveInverseSquareScaling) :
    0 < context.framework.collectiveRelaxationTimeValueAt
          context.framework.selectedParticleCount ∧
      (10 / 3 : Real) *
            context.framework.meanEncounterIntervalForParticleCountValueAt
              context.framework.selectedParticleCount /
              (context.framework.particleCountValueAt
                context.framework.selectedParticleCount : Real) ≤
          context.framework.collectiveRelaxationTimeValueAt
            context.framework.selectedParticleCount ∧
        context.framework.collectiveRelaxationTimeValueAt
            context.framework.selectedParticleCount ≤
          5 * context.framework.meanEncounterIntervalForParticleCountValueAt
                context.framework.selectedParticleCount /
              (context.framework.particleCountValueAt
                context.framework.selectedParticleCount : Real) :=
  context.framework
    |>.collective_divergence_retains_bounded_relaxation_time collective

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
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

theorem parallel_trajectory_divergence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ParallelExperimentSetup)
    (calculation : context.framework.ParallelSeparationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parallelTrajectoryDivergence := by
  have setupClaim :=
    atomClaim context .parallelSetup .parallelExperimentSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .separationCalculation
      .parallelSeparationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom parallelRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParallelSetup, .supplySeparationCalculation,
        .retainParallelSeparationSourceFormula, .deriveTrajectoryDivergence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParallelSetup
        .parallelSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySeparationCalculation
        .separationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainParallelSeparationSourceFormula
          [.parallelSetup, .separationCalculation]
            .separationSourceFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.parallelSetup, .separationCalculation]
          premises .parallelSetup .parallelExperimentSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.parallelSetup, .separationCalculation]
          premises .separationCalculation .parallelSeparationCalculation
            (by simp) (by rfl)
      exact atomClaim context .separationSourceFormula
        .parallelSeparationSourceFormula (by rfl)
          (context.framework
            |>.parallel_separation_calculation_retains_equation_two_source_formula
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveTrajectoryDivergence
        [.parallelSetup, .separationCalculation] .divergence
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.parallelSetup, .separationCalculation]
          premises .parallelSetup .parallelExperimentSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.parallelSetup, .separationCalculation]
          premises .separationCalculation .parallelSeparationCalculation
            (by simp) (by rfl)
      exact atomClaim context .divergence .trajectoryDivergence (by rfl)
        (context.framework
          |>.parallel_calculation_establishes_trajectory_divergence
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parallelRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .parallelTrajectoryDivergence
      parallelRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem parallel_route_exposes_equation_two_source_formula
    (context : SemanticContext T)
    (setup : context.framework.ParallelExperimentSetup)
    (calculation : context.framework.ParallelSeparationCalculation) :
    context.interpretAtom .parallelSeparationSourceFormula :=
  context.framework
    |>.parallel_separation_calculation_retains_equation_two_source_formula
      setup calculation

theorem collective_force_law_mechanism_route_is_semantically_realized
    (context : SemanticContext T)
    (parallelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parallelTrajectoryDivergence)
    (encounters : context.framework.EncounterAmplificationCalculation)
    (collective : context.framework.CollectiveScalingCalculation)
    (comparison : context.framework.ShortRangeForceComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveForceLawMechanism := by
  have encounterCalculationClaim :=
    atomClaim context .encounterCalculation
      .encounterAmplificationCalculation (by rfl) encounters
  have collectiveCalculationClaim :=
    atomClaim context .collectiveCalculation
      .collectiveScalingCalculation (by rfl) collective
  have comparisonCalculationClaim :=
    atomClaim context .shortRangeCalculation
      .shortRangeComparisonCalculation (by rfl) comparison
  have stepsSound :
      argument.StepsSound context.interpretAtom collectiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyEncounterCalculation,
        .retainEncounterAmplificationSourceFormula,
        .deriveEncounterAmplification,
        .supplyCollectiveCalculation, .supplyShortRangeCalculation,
        .deriveShortRangeComparison, .deriveCollectiveScaling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyEncounterCalculation
        .encounterCalculation (by decide) encounterCalculationClaim
    · apply certifyPremiseAwareStep context
        .retainEncounterAmplificationSourceFormula
          [.divergence, .encounterCalculation]
            .encounterSourceFormula (by decide)
      intro premises
      have divergenceFromPremises :=
        atomOfPremise context [.divergence, .encounterCalculation]
          premises .divergence .trajectoryDivergence (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.divergence, .encounterCalculation]
          premises .encounterCalculation .encounterAmplificationCalculation
            (by simp) (by rfl)
      exact atomClaim context .encounterSourceFormula
        .encounterAmplificationSourceFormula (by rfl)
          (context.framework
            |>.encounter_calculation_retains_equation_one_source_formula
              divergenceFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveEncounterAmplification
        [.divergence, .encounterCalculation] .encounterAmplification
          (by decide)
      intro premises
      have divergenceFromPremises :=
        atomOfPremise context [.divergence, .encounterCalculation]
          premises .divergence .trajectoryDivergence (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.divergence, .encounterCalculation]
          premises .encounterCalculation .encounterAmplificationCalculation
            (by simp) (by rfl)
      exact atomClaim context .encounterAmplification
        .closeEncounterAmplification (by rfl)
          (calculationFromPremises divergenceFromPremises).2.1
    · exact certifyPremiseFreeStep context .supplyCollectiveCalculation
        .collectiveCalculation (by decide) collectiveCalculationClaim
    · exact certifyPremiseFreeStep context .supplyShortRangeCalculation
        .shortRangeCalculation (by decide) comparisonCalculationClaim
    · apply certifyPremiseAwareStep context .deriveShortRangeComparison
        [.divergence, .shortRangeCalculation] .shortRangeComparison
          (by decide)
      intro premises
      have divergenceFromPremises :=
        atomOfPremise context [.divergence, .shortRangeCalculation]
          premises .divergence .trajectoryDivergence (by simp) (by rfl)
      have comparisonFromPremises :=
        atomOfPremise context [.divergence, .shortRangeCalculation]
          premises .shortRangeCalculation .shortRangeComparisonCalculation
            (by simp) (by rfl)
      exact atomClaim context .shortRangeComparison
        .noShortRangeCollectiveScaling (by rfl)
          (comparisonFromPremises divergenceFromPremises)
    · apply certifyPremiseAwareStep context .deriveCollectiveScaling
        [.divergence, .encounterCalculation, .encounterAmplification,
          .collectiveCalculation, .shortRangeComparison]
        .collectiveScaling (by decide)
      intro premises
      have divergenceFromPremises :=
        atomOfPremise context
          [.divergence, .encounterCalculation, .encounterAmplification,
            .collectiveCalculation, .shortRangeComparison]
          premises .divergence .trajectoryDivergence (by simp) (by rfl)
      have encounterCalculationFromPremises :=
        atomOfPremise context
          [.divergence, .encounterCalculation, .encounterAmplification,
            .collectiveCalculation, .shortRangeComparison]
          premises .encounterCalculation .encounterAmplificationCalculation
            (by simp) (by rfl)
      have encounterFromPremises :=
        atomOfPremise context
          [.divergence, .encounterCalculation, .encounterAmplification,
            .collectiveCalculation, .shortRangeComparison]
          premises .encounterAmplification .closeEncounterAmplification
            (by simp) (by rfl)
      have collectiveFromPremises :=
        atomOfPremise context
          [.divergence, .encounterCalculation, .encounterAmplification,
            .collectiveCalculation, .shortRangeComparison]
          premises .collectiveCalculation .collectiveScalingCalculation
            (by simp) (by rfl)
      have shortRangeFromPremises :=
        atomOfPremise context
          [.divergence, .encounterCalculation, .encounterAmplification,
            .collectiveCalculation, .shortRangeComparison]
          premises .shortRangeComparison .noShortRangeCollectiveScaling
            (by simp) (by rfl)
      have encounterResult :=
        encounterCalculationFromPremises divergenceFromPremises
      have collectiveResult :=
        collectiveFromPremises divergenceFromPremises encounterFromPremises
      exact atomClaim context .collectiveScaling
        .collectiveInverseSquareScaling (by rfl)
          ⟨divergenceFromPremises, encounterFromPremises,
            encounterResult.2.2, collectiveResult.1, collectiveResult.2,
            shortRangeFromPremises, encounterResult.1⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds collectiveRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.parallelTrajectoryDivergence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact parallelCertificate
  exact
    certifyRoute context .collectiveForceLawMechanism
      collectiveRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem collective_route_exposes_equation_one_source_formula
    (context : SemanticContext T)
    (divergence : context.framework.EstablishedParallelTrajectoryDivergence)
    (calculation : context.framework.EncounterAmplificationCalculation) :
    context.interpretAtom .encounterAmplificationSourceFormula :=
  context.framework
    |>.encounter_calculation_retains_equation_one_source_formula
      divergence calculation

theorem irreversibility_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (collectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collectiveForceLawMechanism)
    (parallelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parallelTrajectoryDivergence)
    (bridge : context.framework.IrreversibilityInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .irreversibilityInterpretation := by
  have bridgeClaim :=
    atomClaim context .irreversibilityBridge
      .irreversibilityInterpretationBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound
        context.interpretAtom irreversibilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyIrreversibilityBridge, .deriveQualifiedIrreversibility]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyIrreversibilityBridge
        .irreversibilityBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedIrreversibility
        [.collectiveScaling, .irreversibilityBridge] .irreversibility
          (by decide)
      intro premises
      have collectiveFromPremises :=
        atomOfPremise context
          [.collectiveScaling, .irreversibilityBridge]
          premises .collectiveScaling .collectiveInverseSquareScaling
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.collectiveScaling, .irreversibilityBridge]
          premises .irreversibilityBridge .irreversibilityInterpretationBridge
            (by simp) (by rfl)
      exact atomClaim context .irreversibility
        .qualifiedMacroscopicIrreversibility (by rfl)
          (context.framework
            |>.collective_divergence_supports_qualified_irreversibility
              collectiveFromPremises bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds irreversibilityRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          [.collectiveForceLawMechanism, .parallelTrajectoryDivergence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact collectiveCertificate
    · exact parallelCertificate
  exact
    certifyRoute context .irreversibilityInterpretation
      irreversibilityRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem prediction_and_ensemble_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (parallelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parallelTrajectoryDivergence)
    (determinism : context.framework.StellarDynamicsDeterminismRealization)
    (bridge : context.framework.PointPredictionReliabilityBridge)
    (ensembleOpen : context.framework.EnsembleAverageValidityUnresolved) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .predictionAndEnsembleScope := by
  have determinismClaim :=
    atomClaim context .trajectoryDeterminism
      .trajectoryDeterminismRealization (by rfl) determinism
  have bridgeClaim :=
    atomClaim context .predictionBridge
      .pointPredictionReliabilityBridge (by rfl) bridge
  have ensembleClaim :=
    atomClaim context .ensembleOpen .ensembleValidityUnresolved
      (by rfl) ensembleOpen
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyTrajectoryDeterminism, .supplyPredictionBridge,
        .deriveIndividualLimitation, .stateEnsembleQuestionOpen,
        .realizeSharedPredictabilityLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyTrajectoryDeterminism
        .trajectoryDeterminism (by decide) determinismClaim
    · exact certifyPremiseFreeStep context .supplyPredictionBridge
        .predictionBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveIndividualLimitation
        [.divergence, .predictionBridge] .individualLimitation
          (by decide)
      intro premises
      have divergenceFromPremises :=
        atomOfPremise context [.divergence, .predictionBridge]
          premises .divergence .trajectoryDivergence (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context [.divergence, .predictionBridge]
          premises .predictionBridge .pointPredictionReliabilityBridge
            (by simp) (by rfl)
      exact atomClaim context .individualLimitation
        .individualPredictionLimitation (by rfl)
          (context.framework
            |>.divergence_and_reliability_bridge_limit_individual_prediction
              divergenceFromPremises bridgeFromPremises)
    · exact certifyPremiseFreeStep context .stateEnsembleQuestionOpen
        .ensembleOpen (by decide) ensembleClaim
    · apply certifyPremiseAwareStep context .realizeSharedPredictabilityLimit
        [.parallelSetup, .trajectoryDeterminism,
          .separationCalculation, .predictionBridge]
          .sharedLimit (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.parallelSetup, .trajectoryDeterminism,
            .separationCalculation, .predictionBridge]
          premises .parallelSetup .parallelExperimentSetup
            (by simp) (by rfl)
      have determinismFromPremises :=
        atomOfPremise context
          [.parallelSetup, .trajectoryDeterminism,
            .separationCalculation, .predictionBridge]
          premises .trajectoryDeterminism .trajectoryDeterminismRealization
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.parallelSetup, .trajectoryDeterminism,
            .separationCalculation, .predictionBridge]
          premises .separationCalculation .parallelSeparationCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.parallelSetup, .trajectoryDeterminism,
            .separationCalculation, .predictionBridge]
          premises .predictionBridge .pointPredictionReliabilityBridge
            (by simp) (by rfl)
      exact atomClaim context .sharedLimit
        .sharedFinitePrecisionPredictabilityLimit (by rfl)
          (context.framework
            |>.miller_parallel_experiment_realizes_shared_predictability_limit
              setupFromPremises determinismFromPremises
                calculationFromPremises bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.parallelTrajectoryDivergence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact parallelCertificate
  exact
    certifyRoute context .predictionAndEnsembleScope
      scopeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.ParallelExperimentSetup)
    (separationCalculation : context.framework.ParallelSeparationCalculation)
    (encounters : context.framework.EncounterAmplificationCalculation)
    (collectiveCalculation : context.framework.CollectiveScalingCalculation)
    (shortRangeCalculation :
      context.framework.ShortRangeForceComparisonCalculation)
    (irreversibilityBridge :
      context.framework.IrreversibilityInterpretationBridge)
    (determinism : context.framework.StellarDynamicsDeterminismRealization)
    (predictionBridge : context.framework.PointPredictionReliabilityBridge)
    (ensembleOpen : context.framework.EnsembleAverageValidityUnresolved) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have parallel :=
    parallel_trajectory_divergence_route_is_semantically_realized
      context setup separationCalculation
  have collective :=
    collective_force_law_mechanism_route_is_semantically_realized
      context parallel encounters collectiveCalculation shortRangeCalculation
  have irreversibility :=
    irreversibility_interpretation_route_is_semantically_realized
      context collective parallel irreversibilityBridge
  have scope :=
    prediction_and_ensemble_scope_route_is_semantically_realized
      context parallel determinism predictionBridge ensembleOpen
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.parallelTrajectoryDivergence, .collectiveForceLawMechanism,
      .irreversibilityInterpretation, .predictionAndEnsembleScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl
  · exact parallel
  · exact collective
  · exact irreversibility
  · exact scope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Miller1964
