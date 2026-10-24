import PhysicsLogic.Papers.Dieks1982
import PhysicsLogic.Papers.Dieks1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Dieks 1982

Every source-map atom receives proposition-valued paper-local semantics.
Route certificates establish dependency availability only; every dependent
setup, result, obstruction, interpretation, and synthesis step reconstructs
its semantics from the exact declared premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dieks1982

open PhysicsLogic.Logic

structure SemanticContext (T : DieksTypes) where
  framework : DieksFramework T

namespace SemanticContext

variable {T : DieksTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .repeatedExperimentSetup =>
      context.framework.RepeatedExperimentSetup
  | .spacelikeCommutativityCalculation =>
      context.framework.SpacelikeCommutativityCalculation
  | .repeatedReadoutObstruction =>
      context.framework.ExpectationIndependencePrecludesRepeatedReadout
  | .repeatedSignalReadoutBridge =>
      context.framework.RepeatedSignallingRequiresReadout
  | .repeatedExperimentNoSignal =>
      context.framework.EstablishedRepeatedExperimentNoSignal ∧
        (context.framework.toSelectedEPRSignallingContext
          |>.NonvacuousNoSuperluminalSignalling)
  | .herbertMultiplierLocalSetup =>
      context.framework.HerbertMultiplierLocalSetup
  | .herbertMultiplierSetup =>
      context.framework.HerbertMultiplierSetup
  | .naiveXChoicePrediction =>
      context.framework.NaiveXChoicePrediction
  | .naiveZChoicePrediction =>
      context.framework.NaiveZChoicePrediction
  | .naivePatternDistinguishability =>
      context.framework.NaivePatternsWouldBeDistinguishable
  | .conditionalHerbertSignalling =>
      context.framework.ConditionalHerbertSignallingPrediction
  | .conditionalHerbertPrediction =>
      context.framework.EstablishedConditionalHerbertPrediction
  | .xBasisMultiplierSetup =>
      context.framework.XBasisMultiplierSetup
  | .unitaryOutputUniqueness =>
      context.framework.UnitaryOutputUniqueness
  | .zStateLinearityCalculation =>
      context.framework.ZStateLinearityCalculation
  | .requiredZCloneCalculation =>
      context.framework.RequiredZCloneCalculation
  | .burstMismatchCalculation =>
      context.framework.LinearAndRequiredBurstMismatchCalculation
  | .arbitraryMultiplierExcluded =>
      ¬(context.framework.toLinearStateReplicationContext
        |>.ArbitraryStateReplicatorAt context.framework.sharedReplicationModel)
  | .sharedLinearReplicationObstruction =>
      context.framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          context.framework.sharedReplicationModel
  | .linearBurstStatisticsCalculation =>
      context.framework.LinearBurstStatisticsCalculation
  | .bornMultiplierOutcomeProbabilities =>
      context.framework.linearMultiplierOccupationReadout
        |>.OutcomeProbabilitiesAt
  | .linearMultiplierOccupationSourceFormula =>
      context.framework.LinearMultiplierOccupationSourceFormulaAt
  | .sameDistributionCalculation =>
      context.framework.LinearStatisticsGiveSameChoiceDistribution
  | .sameChoiceDistribution =>
      context.framework.sameRemoteDistributionForChoicesAt
        context.framework.secondParticle context.framework.xMeasurementChoice
          context.framework.zMeasurementChoice context.framework.selectedRegime
  | .singleRunReadoutObstruction =>
      context.framework.SameDistributionPrecludesSingleRunReadout
  | .singleRunSignalReadoutBridge =>
      context.framework.SingleRunSignallingRequiresReadout
  | .linearMultiplierNoSignal =>
      context.framework.EstablishedLinearMultiplierNoSignal ∧
        (context.framework.toSelectedEPRSignallingContext
          |>.NonvacuousNoSuperluminalSignalling)
  | .causalAssessmentCalculation =>
      context.framework.CausalRoleAssessment
  | .causalRoleAssessment =>
      context.framework.EstablishedCausalRoleAssessment
  | .completePaperResult =>
      context.framework.CompletePaperResult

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
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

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

theorem repeated_experiment_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RepeatedExperimentSetup)
    (calculation : context.framework.SpacelikeCommutativityCalculation)
    (noReadout :
      context.framework.ExpectationIndependencePrecludesRepeatedReadout)
    (signalNeedsReadout : context.framework.RepeatedSignallingRequiresReadout) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .repeatedExperimentCommutativity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom repeatedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRepeatedSetup, .supplyCommutativityCalculation,
        .supplyRepeatedNoReadoutBridge, .supplyRepeatedSignalReadoutBridge,
        .deriveRepeatedNoSignal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRepeatedSetup
        .repeatedSetup .repeatedExperimentSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyCommutativityCalculation .commutativityCalculation
          .spacelikeCommutativityCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyRepeatedNoReadoutBridge .repeatedNoReadoutBridge
          .repeatedReadoutObstruction
            (by decide) (by rfl) noReadout
    · exact certifyPremiseFreeAtomStep context
        .supplyRepeatedSignalReadoutBridge .repeatedSignalReadoutBridge
          .repeatedSignalReadoutBridge
            (by decide) (by rfl) signalNeedsReadout
    · exact certifyPremiseAwareStep context .deriveRepeatedNoSignal
        [.repeatedSetup, .commutativityCalculation,
          .repeatedNoReadoutBridge, .repeatedSignalReadoutBridge]
        .repeatedNoSignal .repeatedExperimentNoSignal
          (by decide) (by rfl) fun premises => by
            let result :=
              context.framework
                |>.commuting_spacelike_observables_block_repeated_experiment_signal
                  (atomOfPremise context premises .repeatedSetup
                    .repeatedExperimentSetup (by simp) (by rfl))
                  (atomOfPremise context premises .commutativityCalculation
                    .spacelikeCommutativityCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .repeatedNoReadoutBridge
                    .repeatedReadoutObstruction (by simp) (by rfl))
                  (atomOfPremise context premises
                    .repeatedSignalReadoutBridge
                      .repeatedSignalReadoutBridge (by simp) (by rfl))
            exact
              ⟨result,
                context.framework
                  |>.repeated_experiment_route_realizes_shared_signal_exclusion
                    result⟩
  exact
    certifyIndependentRoute context .repeatedExperimentCommutativity
      repeatedRoute (by rfl) (by rfl) stepsSound
        (by rfl) (by rfl) (by rfl)

theorem conditional_herbert_proposal_route_is_semantically_realized
    (context : SemanticContext T)
    (repeatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedExperimentCommutativity)
    (localSetup : context.framework.HerbertMultiplierLocalSetup)
    (xPrediction : context.framework.NaiveXChoicePrediction)
    (zPrediction : context.framework.NaiveZChoicePrediction)
    (distinguishable : context.framework.NaivePatternsWouldBeDistinguishable)
    (conditionalSignal :
      context.framework.ConditionalHerbertSignallingPrediction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalHerbertProposal := by
  have stepsSound :
      argument.StepsSound context.interpretAtom proposalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMultiplierLocalSetup, .deriveMultiplierSetup,
        .supplyNaiveXPrediction, .supplyNaiveZPrediction,
        .supplyPatternDistinguishability, .supplyConditionalSignal,
        .assembleConditionalProposal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMultiplierLocalSetup
        .multiplierLocalSetup .herbertMultiplierLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveMultiplierSetup
        [.repeatedSetup, .multiplierLocalSetup]
        .multiplierSetup .herbertMultiplierSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.repeated_setup_and_multiplier_local_setup_yield_multiplier_setup
                (atomOfPremise context premises .repeatedSetup
                  .repeatedExperimentSetup (by simp) (by rfl))
                (atomOfPremise context premises .multiplierLocalSetup
                  .herbertMultiplierLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyNaiveXPrediction
        .naiveXPrediction .naiveXChoicePrediction
          (by decide) (by rfl) xPrediction
    · exact certifyPremiseFreeAtomStep context .supplyNaiveZPrediction
        .naiveZPrediction .naiveZChoicePrediction
          (by decide) (by rfl) zPrediction
    · exact certifyPremiseFreeAtomStep context
        .supplyPatternDistinguishability .patternsDistinguishable
          .naivePatternDistinguishability
            (by decide) (by rfl) distinguishable
    · exact certifyPremiseFreeAtomStep context .supplyConditionalSignal
        .conditionalSignal .conditionalHerbertSignalling
          (by decide) (by rfl) conditionalSignal
    · exact certifyPremiseAwareStep context .assembleConditionalProposal
        [.multiplierSetup, .naiveXPrediction, .naiveZPrediction,
          .patternsDistinguishable, .conditionalSignal]
        .conditionalProposal .conditionalHerbertPrediction
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.naive_multiplier_assumptions_retain_conditional_signalling_prediction
                (atomOfPremise context premises .multiplierSetup
                  .herbertMultiplierSetup (by simp) (by rfl))
                (atomOfPremise context premises .naiveXPrediction
                  .naiveXChoicePrediction (by simp) (by rfl))
                (atomOfPremise context premises .naiveZPrediction
                  .naiveZChoicePrediction (by simp) (by rfl))
                (atomOfPremise context premises .patternsDistinguishable
                  .naivePatternDistinguishability (by simp) (by rfl))
                (atomOfPremise context premises .conditionalSignal
                  .conditionalHerbertSignalling (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds proposalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.repeatedExperimentCommutativity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact repeatedCertificate
  exact
    certifyRoute context .conditionalHerbertProposal proposalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem linearity_replication_obstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.XBasisMultiplierSetup)
    (unique : context.framework.UnitaryOutputUniqueness)
    (linearCalculation : context.framework.ZStateLinearityCalculation)
    (requiredCalculation : context.framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      context.framework.LinearAndRequiredBurstMismatchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearityReplicationObstruction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom linearityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateXBasisSetup, .supplyOutputUniqueness,
        .supplyZLinearityCalculation, .supplyRequiredZCalculation,
        .supplyBurstMismatch, .deriveNoArbitraryMultiplier,
        .realizeSharedObstruction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateXBasisSetup
        .xBasisSetup .xBasisMultiplierSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyOutputUniqueness
        .outputUniqueness .unitaryOutputUniqueness
          (by decide) (by rfl) unique
    · exact certifyPremiseFreeAtomStep context
        .supplyZLinearityCalculation .zLinearityCalculation
          .zStateLinearityCalculation
            (by decide) (by rfl) linearCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyRequiredZCalculation .requiredZCalculation
          .requiredZCloneCalculation
            (by decide) (by rfl) requiredCalculation
    · exact certifyPremiseFreeAtomStep context .supplyBurstMismatch
        .burstMismatch .burstMismatchCalculation
          (by decide) (by rfl) mismatchCalculation
    · exact certifyPremiseAwareStep context .deriveNoArbitraryMultiplier
        [.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
          .requiredZCalculation, .burstMismatch]
        .noArbitraryMultiplier .arbitraryMultiplierExcluded
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.multiplier_inputs_exclude_arbitrary_state_replication
                (atomOfPremise context premises .xBasisSetup
                  .xBasisMultiplierSetup (by simp) (by rfl))
                (atomOfPremise context premises .outputUniqueness
                  .unitaryOutputUniqueness (by simp) (by rfl))
                (atomOfPremise context premises .zLinearityCalculation
                  .zStateLinearityCalculation (by simp) (by rfl))
                (atomOfPremise context premises .requiredZCalculation
                  .requiredZCloneCalculation (by simp) (by rfl))
                (atomOfPremise context premises .burstMismatch
                  .burstMismatchCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .realizeSharedObstruction
        [.xBasisSetup, .outputUniqueness, .zLinearityCalculation,
          .requiredZCalculation, .burstMismatch]
        .sharedObstruction .sharedLinearReplicationObstruction
          (by decide) (by rfl) fun premises =>
            context.framework.arbitrary_spin_state_multiplier_is_excluded
              (atomOfPremise context premises .xBasisSetup
                .xBasisMultiplierSetup (by simp) (by rfl))
              (atomOfPremise context premises .outputUniqueness
                .unitaryOutputUniqueness (by simp) (by rfl))
              (atomOfPremise context premises .zLinearityCalculation
                .zStateLinearityCalculation (by simp) (by rfl))
              (atomOfPremise context premises .requiredZCalculation
                .requiredZCloneCalculation (by simp) (by rfl))
              (atomOfPremise context premises .burstMismatch
                .burstMismatchCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .linearityReplicationObstruction
      linearityRoute (by rfl) (by rfl) stepsSound
        (by rfl) (by rfl) (by rfl)

theorem actual_multiplier_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (repeatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedExperimentCommutativity)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalHerbertProposal)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (statistics : context.framework.LinearBurstStatisticsCalculation)
    (sameDistributionCalculation :
      context.framework.LinearStatisticsGiveSameChoiceDistribution)
    (noReadout : context.framework.SameDistributionPrecludesSingleRunReadout)
    (signalNeedsReadout :
      context.framework.SingleRunSignallingRequiresReadout) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actualMultiplierStatistics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom statisticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyActualStatistics, .deriveBornOutcomeProbabilities,
        .deriveOccupationSourceFormula,
        .supplySameDistributionCalculation, .deriveSameDistribution,
        .supplySingleRunNoReadoutBridge,
        .supplySingleRunSignalReadoutBridge, .deriveSingleRunNoSignal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyActualStatistics
        .actualStatistics .linearBurstStatisticsCalculation
          (by decide) (by rfl) statistics
    · exact certifyPremiseAwareStep context .deriveBornOutcomeProbabilities
        [.multiplierSetup, .zLinearityCalculation, .actualStatistics]
        .bornOutcomeProbabilities .bornMultiplierOutcomeProbabilities
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.linear_statistics_derive_exact_born_outcome_probabilities
                (atomOfPremise context premises .multiplierSetup
                  .herbertMultiplierSetup (by simp) (by rfl))
                (atomOfPremise context premises .zLinearityCalculation
                  .zStateLinearityCalculation (by simp) (by rfl))
                (atomOfPremise context premises .actualStatistics
                  .linearBurstStatisticsCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveOccupationSourceFormula
        [.multiplierSetup, .zLinearityCalculation, .actualStatistics,
          .bornOutcomeProbabilities]
        .occupationSourceFormula .linearMultiplierOccupationSourceFormula
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.linear_statistics_and_born_outcomes_retain_printed_multiplier_source_formula
                (atomOfPremise context premises .multiplierSetup
                  .herbertMultiplierSetup (by simp) (by rfl))
                (atomOfPremise context premises .zLinearityCalculation
                  .zStateLinearityCalculation (by simp) (by rfl))
                (atomOfPremise context premises .actualStatistics
                  .linearBurstStatisticsCalculation (by simp) (by rfl))
                (atomOfPremise context premises .bornOutcomeProbabilities
                  .bornMultiplierOutcomeProbabilities (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplySameDistributionCalculation .sameDistributionCalculation
          .sameDistributionCalculation
            (by decide) (by rfl) sameDistributionCalculation
    · exact certifyPremiseAwareStep context .deriveSameDistribution
        [.multiplierSetup, .actualStatistics, .occupationSourceFormula,
          .sameDistributionCalculation]
        .sameDistribution .sameChoiceDistribution
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.statistics_and_distribution_rule_yield_same_distribution
                (atomOfPremise context premises .multiplierSetup
                  .herbertMultiplierSetup (by simp) (by rfl))
                (atomOfPremise context premises .actualStatistics
                  .linearBurstStatisticsCalculation (by simp) (by rfl))
                (atomOfPremise context premises .occupationSourceFormula
                  .linearMultiplierOccupationSourceFormula (by simp) (by rfl))
                (atomOfPremise context premises .sameDistributionCalculation
                  .sameDistributionCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplySingleRunNoReadoutBridge .singleRunNoReadoutBridge
          .singleRunReadoutObstruction
            (by decide) (by rfl) noReadout
    · exact certifyPremiseFreeAtomStep context
        .supplySingleRunSignalReadoutBridge
          .singleRunSignalReadoutBridge .singleRunSignalReadoutBridge
            (by decide) (by rfl) signalNeedsReadout
    · exact certifyPremiseAwareStep context .deriveSingleRunNoSignal
        [.multiplierSetup, .zLinearityCalculation, .actualStatistics,
          .occupationSourceFormula, .sameDistribution,
          .singleRunNoReadoutBridge, .singleRunSignalReadoutBridge]
        .singleRunNoSignal .linearMultiplierNoSignal
          (by decide) (by rfl) fun premises => by
            let result :=
              context.framework
                |>.linear_statistics_and_same_distribution_yield_single_run_no_signal
                  (atomOfPremise context premises .multiplierSetup
                    .herbertMultiplierSetup (by simp) (by rfl))
                  (atomOfPremise context premises .zLinearityCalculation
                    .zStateLinearityCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .actualStatistics
                    .linearBurstStatisticsCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .occupationSourceFormula
                    .linearMultiplierOccupationSourceFormula (by simp) (by rfl))
                  (atomOfPremise context premises .sameDistribution
                    .sameChoiceDistribution (by simp) (by rfl))
                  (atomOfPremise context premises .singleRunNoReadoutBridge
                    .singleRunReadoutObstruction (by simp) (by rfl))
                  (atomOfPremise context premises
                    .singleRunSignalReadoutBridge
                      .singleRunSignalReadoutBridge (by simp) (by rfl))
            exact
              ⟨result,
                context.framework
                  |>.single_run_linearity_route_realizes_shared_signal_exclusion
                    result⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.conditionalHerbertProposal, .linearityReplicationObstruction,
        .repeatedExperimentCommutativity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact proposalCertificate
    · exact linearityCertificate
    · exact repeatedCertificate
  exact
    certifyRoute context .actualMultiplierStatistics statisticsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem causal_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (repeatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedExperimentCommutativity)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalHerbertProposal)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (statisticsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actualMultiplierStatistics)
    (assessment : context.framework.CausalRoleAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalInterpretation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom causalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCausalAssessmentCalculation, .interpretCausalRole]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyCausalAssessmentCalculation .causalAssessmentCalculation
          .causalAssessmentCalculation
            (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .interpretCausalRole
        [.repeatedNoSignal, .singleRunNoSignal,
          .causalAssessmentCalculation]
        .causalAssessment .causalRoleAssessment
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.repeated_and_single_run_routes_establish_linearitys_causal_role
                (atomOfPremise context premises .repeatedNoSignal
                  .repeatedExperimentNoSignal (by simp) (by rfl)).1
                (atomOfPremise context premises .singleRunNoSignal
                  .linearMultiplierNoSignal (by simp) (by rfl)).1
                (atomOfPremise context premises .causalAssessmentCalculation
                  .causalAssessmentCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds causalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.repeatedExperimentCommutativity, .actualMultiplierStatistics,
        .conditionalHerbertProposal, .linearityReplicationObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact repeatedCertificate
    · exact statisticsCertificate
    · exact proposalCertificate
    · exact linearityCertificate
  exact
    certifyRoute context .causalInterpretation causalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (repeatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedExperimentCommutativity)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalHerbertProposal)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (statisticsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actualMultiplierStatistics)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .assembleCompleteResult
      [.repeatedNoSignal, .conditionalProposal, .sharedObstruction,
        .singleRunNoSignal, .causalAssessment]
      .completeResult .completePaperResult
        (by decide) (by rfl) fun premises =>
          context.framework
            |>.complete_logic_from_distinct_commutativity_linearity_and_statistics_routes
              (atomOfPremise context premises .repeatedNoSignal
                .repeatedExperimentNoSignal (by simp) (by rfl)).1
              (atomOfPremise context premises .conditionalProposal
                .conditionalHerbertPrediction (by simp) (by rfl))
              (atomOfPremise context premises .sharedObstruction
                .sharedLinearReplicationObstruction (by simp) (by rfl))
              (atomOfPremise context premises .singleRunNoSignal
                .linearMultiplierNoSignal (by simp) (by rfl)).1
              (atomOfPremise context premises .causalAssessment
                .causalRoleAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.repeatedExperimentCommutativity, .conditionalHerbertProposal,
        .linearityReplicationObstruction, .actualMultiplierStatistics,
        .causalInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact repeatedCertificate
    · exact proposalCertificate
    · exact linearityCertificate
    · exact statisticsCertificate
    · exact causalCertificate
  exact
    certifyRoute context .completePaper completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (repeatedSetup : context.framework.RepeatedExperimentSetup)
    (commutativityCalculation :
      context.framework.SpacelikeCommutativityCalculation)
    (repeatedNoReadout :
      context.framework.ExpectationIndependencePrecludesRepeatedReadout)
    (repeatedSignalReadout :
      context.framework.RepeatedSignallingRequiresReadout)
    (multiplierLocalSetup : context.framework.HerbertMultiplierLocalSetup)
    (naiveXPrediction : context.framework.NaiveXChoicePrediction)
    (naiveZPrediction : context.framework.NaiveZChoicePrediction)
    (patternDistinguishability :
      context.framework.NaivePatternsWouldBeDistinguishable)
    (conditionalSignal :
      context.framework.ConditionalHerbertSignallingPrediction)
    (xBasisSetup : context.framework.XBasisMultiplierSetup)
    (outputUniqueness : context.framework.UnitaryOutputUniqueness)
    (zLinearityCalculation : context.framework.ZStateLinearityCalculation)
    (requiredZCalculation : context.framework.RequiredZCloneCalculation)
    (burstMismatch :
      context.framework.LinearAndRequiredBurstMismatchCalculation)
    (statistics : context.framework.LinearBurstStatisticsCalculation)
    (sameDistributionCalculation :
      context.framework.LinearStatisticsGiveSameChoiceDistribution)
    (singleRunNoReadout :
      context.framework.SameDistributionPrecludesSingleRunReadout)
    (singleRunSignalReadout :
      context.framework.SingleRunSignallingRequiresReadout)
    (causalAssessmentCalculation : context.framework.CausalRoleAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have repeated :=
    repeated_experiment_route_is_semantically_realized
      context repeatedSetup commutativityCalculation repeatedNoReadout
        repeatedSignalReadout
  have proposal :=
    conditional_herbert_proposal_route_is_semantically_realized
      context repeated multiplierLocalSetup naiveXPrediction
        naiveZPrediction patternDistinguishability conditionalSignal
  have linearity :=
    linearity_replication_obstruction_route_is_semantically_realized
      context xBasisSetup outputUniqueness zLinearityCalculation
        requiredZCalculation burstMismatch
  have statisticsRouteCertificate :=
    actual_multiplier_statistics_route_is_semantically_realized
      context repeated proposal linearity statistics
        sameDistributionCalculation singleRunNoReadout singleRunSignalReadout
  have causal :=
    causal_interpretation_route_is_semantically_realized
      context repeated proposal linearity statisticsRouteCertificate
        causalAssessmentCalculation
  have complete :=
    complete_paper_route_is_semantically_realized
      context repeated proposal linearity statisticsRouteCertificate causal
  intro routeId
  cases routeId with
  | repeatedExperimentCommutativity => exact repeated
  | conditionalHerbertProposal => exact proposal
  | linearityReplicationObstruction => exact linearity
  | actualMultiplierStatistics => exact statisticsRouteCertificate
  | causalInterpretation => exact causal
  | completePaper => exact complete

end SemanticContext

end PhysicsLogic.Papers.Dieks1982
