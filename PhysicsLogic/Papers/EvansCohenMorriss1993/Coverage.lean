import PhysicsLogic.Papers.EvansCohenMorriss1993
import PhysicsLogic.Papers.EvansCohenMorriss1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Evans, Cohen, and Morriss 1993

Every source-map atom is interpreted by a paper-local proposition and every
declared route is certified by a substantive theorem in the primary module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansCohenMorriss1993

open PhysicsLogic.Logic

structure SemanticContext (T : EvansCohenMorrissTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : EvansCohenMorrissTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .segmentMeasureSetup => context.framework.SegmentMeasureSetup
  | .segmentMeasureProposal => context.framework.SegmentMeasureProposal
  | .establishedSegmentMeasure =>
      context.framework.EstablishedSegmentMeasureProposal
  | .reversalPairSetup => context.framework.FixedShearPairLocalSetup
  | .reversalPairCalculation =>
      context.framework.FixedShearPairCalculation
  | .establishedReversalPair =>
      context.framework.EstablishedFixedShearPair
  | .probabilityRatioSetup => context.framework.ProbabilityRatioLocalSetup
  | .probabilityRatioCalculation =>
      context.framework.ProbabilityRatioCalculation
  | .establishedProbabilityRatio =>
      context.framework.EstablishedProbabilityRatio
  | .simulationSetup => context.framework.SimulationAssessmentLocalSetup
  | .simulationCalculation => context.framework.SimulationSlopeCalculation
  | .indirectSupportBridge => context.framework.IndirectSupportBridge
  | .establishedNumericalAssessment =>
      context.framework.EstablishedNumericalAssessment
  | .secondLawSetup => context.framework.SecondLawAssessmentLocalSetup
  | .entropyInterpretation =>
      context.framework.EntropyProductionInterpretation
  | .secondLawBridge => context.framework.SecondLawBridge
  | .establishedSecondLawAssessment =>
      context.framework.EstablishedSecondLawAssessment ∧
        context.framework.EstablishedEnsemblePathwiseSecondLawSeparation
  | .scopeSetup => context.framework.ScopeAssessmentSetup
  | .scopeCalculation => context.framework.ScopeAssessmentCalculation
  | .establishedScopeAssessment =>
      context.framework.EstablishedScopeAssessment
  | .completeResult => context.framework.CompleteResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The established measure atom retains equation (1)'s normalized finite-family
stability weight beside the conjectural many-particle applicability status.
-/
theorem measure_result_atom_retains_equation_one_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedSegmentMeasure) :
    context.framework.EquationOneFiniteSegmentMeasureFormulaAt := by
  change context.framework.EstablishedSegmentMeasureProposal at result
  exact
    context.framework
      |>.established_segment_measure_retains_equation_one_formula result

/--
The established ratio atom retains equation (8)'s exact starred conditional
average beside the abstract calculated-ratio relation.
-/
theorem ratio_result_atom_retains_equation_eight_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedProbabilityRatio) :
    context.framework.EquationEightStressWindowRatioFormulaAt := by
  change context.framework.EstablishedProbabilityRatio at result
  exact
    context.framework
      |>.established_probability_ratio_retains_equation_eight_formula result

theorem ratio_result_atom_retains_actual_weighted_aggregation
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedProbabilityRatio) :
    context.framework.stressWindowWeights.model.NonvacuousWeightedAggregationAt
      context.framework.stressWindowWeights.selectedEvent :=
  context.framework.established_probability_ratio_retains_actual_weighted_aggregation result

theorem ratio_result_atom_retains_the_actual_logarithmic_error_bound
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedProbabilityRatio) :
    context.framework.stressWindowWeights.model.NonvacuousLogarithmicEstimateAt
      context.framework.stressWindowWeights.selectedEvent context.framework.stressWindowWeights.printedMeanExponent
      context.framework.stressWindowWeights.contractionExponentSpread :=
  context.framework.established_probability_ratio_retains_the_actual_contraction_spread_estimate result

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

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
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

theorem segment_measure_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SegmentMeasureSetup)
    (proposal : context.framework.SegmentMeasureProposal) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .segmentMeasure := by
  have setupClaim := atomClaim context .measureSetup .segmentMeasureSetup
    (by rfl) setup
  have proposalClaim := atomClaim context .measureProposal
    .segmentMeasureProposal (by rfl) proposal
  have stepsSound :
      argument.StepsSound context.interpretAtom measureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasureSetup, .proposeSegmentMeasure, .establishSegmentMeasure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeasureSetup
        .measureSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .proposeSegmentMeasure
        .measureProposal (by decide) proposalClaim
    · apply certifyPremiseAwareStep context .establishSegmentMeasure
        [.measureSetup, .measureProposal] .measureResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .measureSetup
          .segmentMeasureSetup (by simp) (by rfl)
      have selectedProposal :=
        atomOfPremise context premises .measureProposal
          .segmentMeasureProposal (by simp) (by rfl)
      exact atomClaim context .measureResult .establishedSegmentMeasure
        (by rfl)
          (context.framework
            |>.proposed_stability_weight_defines_conjectural_segment_measure
              selectedSetup selectedProposal)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds measureRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .segmentMeasure measureRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reversal_pair_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reversalRoute))
    (localSetup : context.framework.FixedShearPairLocalSetup)
    (calculation : context.framework.FixedShearPairCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversalPair := by
  have setupClaim := atomClaim context .reversalSetup .reversalPairSetup
    (by rfl) localSetup
  have calculationClaim := atomClaim context .reversalCalculation
    .reversalPairCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom reversalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReversalSetup, .calculateReversalPair, .establishReversalPair]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReversalSetup
        .reversalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateReversalPair
        .reversalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishReversalPair
        [.measureResult, .reversalSetup, .reversalCalculation]
          .reversalResult (by decide)
      intro premises
      have selectedMeasure :=
        atomOfPremise context premises .measureResult
          .establishedSegmentMeasure (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .reversalSetup
          .reversalPairSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .reversalCalculation
          .reversalPairCalculation (by simp) (by rfl)
      have selectedSetup :=
        context.framework.fixed_shear_pair_setup_of_measure_and_local
          selectedMeasure selectedLocalSetup
      exact atomClaim context .reversalResult .establishedReversalPair
        (by rfl)
          (context.framework
            |>.fixed_shear_combined_symmetry_pairs_opposite_stress_segments
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .reversalPair reversalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem probability_ratio_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ratioRoute))
    (localSetup : context.framework.ProbabilityRatioLocalSetup)
    (calculation : context.framework.ProbabilityRatioCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityRatio := by
  have setupClaim := atomClaim context .ratioSetup .probabilityRatioSetup
    (by rfl) localSetup
  have calculationClaim := atomClaim context .ratioCalculation
    .probabilityRatioCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom ratioRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRatioSetup, .calculateProbabilityRatio,
        .establishProbabilityRatio]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRatioSetup
        .ratioSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateProbabilityRatio
        .ratioCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishProbabilityRatio
        [.reversalResult, .ratioSetup, .ratioCalculation]
          .ratioResult (by decide)
      intro premises
      have selectedPairing :=
        atomOfPremise context premises .reversalResult
          .establishedReversalPair (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .ratioSetup
          .probabilityRatioSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .ratioCalculation
          .probabilityRatioCalculation (by simp) (by rfl)
      have selectedSetup :=
        context.framework.probability_ratio_setup_of_pair_and_local
          selectedPairing selectedLocalSetup
      exact atomClaim context .ratioResult .establishedProbabilityRatio
        (by rfl)
          (context.framework
            |>.proposed_measure_and_reversal_pair_yield_probability_ratio
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .probabilityRatio ratioRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem numerical_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numericalRoute))
    (localSetup : context.framework.SimulationAssessmentLocalSetup)
    (calculation : context.framework.SimulationSlopeCalculation)
    (bridge : context.framework.IndirectSupportBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalAssessment := by
  have setupClaim := atomClaim context .simulationSetup .simulationSetup
    (by rfl) localSetup
  have calculationClaim := atomClaim context .simulationCalculation
    .simulationCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .simulationBridge
    .indirectSupportBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom numericalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimulationSetup, .calculateSimulationSlope,
        .stateIndirectSupportBridge, .establishNumericalAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimulationSetup
        .simulationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateSimulationSlope
        .simulationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateIndirectSupportBridge
        .simulationBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .establishNumericalAssessment
        [.ratioResult, .simulationSetup, .simulationCalculation,
          .simulationBridge]
          .simulationResult (by decide)
      intro premises
      have selectedRatio :=
        atomOfPremise context premises .ratioResult
          .establishedProbabilityRatio (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .simulationSetup
          .simulationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .simulationCalculation
          .simulationCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .simulationBridge
          .indirectSupportBridge (by simp) (by rfl)
      have selectedSetup :=
        context.framework.simulation_assessment_setup_of_ratio_and_local
          selectedRatio selectedLocalSetup
      exact atomClaim context .simulationResult
        .establishedNumericalAssessment (by rfl)
          (context.framework
            |>.molecular_dynamics_supports_ratio_only_indirectly
              selectedSetup selectedCalculation selectedBridge)
  exact
    certifyRoute context .numericalAssessment numericalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem second_law_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds secondLawRoute))
    (localSetup : context.framework.SecondLawAssessmentLocalSetup)
    (interpretation : context.framework.EntropyProductionInterpretation)
    (bridge : context.framework.SecondLawBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .secondLawAssessment := by
  have setupClaim := atomClaim context .secondLawSetup .secondLawSetup
    (by rfl) localSetup
  have interpretationClaim := atomClaim context .entropyInterpretation
    .entropyInterpretation (by rfl) interpretation
  have bridgeClaim := atomClaim context .secondLawBridge
    .secondLawBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom secondLawRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSecondLawSetup, .interpretEntropyProduction,
        .stateSecondLawBridge, .establishSecondLawAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSecondLawSetup
        .secondLawSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .interpretEntropyProduction
        .entropyInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context .stateSecondLawBridge
        .secondLawBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .establishSecondLawAssessment
        [.ratioResult, .simulationResult, .secondLawSetup,
          .entropyInterpretation, .secondLawBridge]
          .secondLawResult (by decide)
      intro premises
      have selectedRatio :=
        atomOfPremise context premises .ratioResult
          .establishedProbabilityRatio (by simp) (by rfl)
      have selectedNumerical :=
        atomOfPremise context premises .simulationResult
          .establishedNumericalAssessment (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .secondLawSetup
          .secondLawSetup (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context premises .entropyInterpretation
          .entropyInterpretation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .secondLawBridge
          .secondLawBridge (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.second_law_assessment_setup_of_results_and_local
            selectedRatio selectedNumerical selectedLocalSetup
      have assessment :=
        context.framework
          |>.finite_violations_and_ratio_preserve_asymptotic_second_law
            selectedSetup selectedInterpretation selectedBridge
      have separation :=
        context.framework
          |>.finite_sampled_violation_separates_ensemble_from_pathwise_second_law
            assessment
      exact atomClaim context .secondLawResult
        .establishedSecondLawAssessment (by rfl)
          ⟨assessment, separation⟩
  exact
    certifyRoute context .secondLawAssessment secondLawRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (calculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have calculationClaim := atomClaim context .scopeCalculation
    .scopeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .calculateScope, .establishScopeAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateScopeSetup
        [.measureResult, .simulationResult, .secondLawResult]
          .scopeSetup (by decide)
      intro premises
      have selectedMeasure :=
        atomOfPremise context premises .measureResult
          .establishedSegmentMeasure (by simp) (by rfl)
      have selectedNumerical :=
        atomOfPremise context premises .simulationResult
          .establishedNumericalAssessment (by simp) (by rfl)
      have selectedSecondLaw :=
        atomOfPremise context premises .secondLawResult
          .establishedSecondLawAssessment (by simp) (by rfl)
      exact atomClaim context .scopeSetup .scopeSetup (by rfl)
        (context.framework.scope_assessment_setup_of_results
          selectedMeasure selectedNumerical selectedSecondLaw.1)
    · exact certifyPremiseFreeStep context .calculateScope
        .scopeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishScopeAssessment
        [.scopeSetup, .scopeCalculation] .scopeResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .scopeSetup .scopeSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .scopeCalculation
          .scopeCalculation (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedScopeAssessment
        (by rfl)
          (context.framework
            |>.indirect_test_and_sampling_limits_bound_the_claim
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .scopeAssessment scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.measureResult, .reversalResult, .ratioResult, .simulationResult,
        .secondLawResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have selectedMeasure :=
      atomOfPremise context premises .measureResult
        .establishedSegmentMeasure (by simp) (by rfl)
    have selectedPairing :=
      atomOfPremise context premises .reversalResult
        .establishedReversalPair (by simp) (by rfl)
    have selectedRatio :=
      atomOfPremise context premises .ratioResult
        .establishedProbabilityRatio (by simp) (by rfl)
    have selectedNumerical :=
      atomOfPremise context premises .simulationResult
        .establishedNumericalAssessment (by simp) (by rfl)
    have selectedSecondLaw :=
      atomOfPremise context premises .secondLawResult
        .establishedSecondLawAssessment (by simp) (by rfl)
    have selectedScope :=
      atomOfPremise context premises .scopeResult
        .establishedScopeAssessment (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_logic_from_selected_route_results
        selectedMeasure selectedPairing selectedRatio selectedNumerical
          selectedSecondLaw selectedScope)
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (measureSetup : context.framework.SegmentMeasureSetup)
    (measureProposal : context.framework.SegmentMeasureProposal)
    (reversalLocalSetup : context.framework.FixedShearPairLocalSetup)
    (reversalCalculation : context.framework.FixedShearPairCalculation)
    (ratioLocalSetup : context.framework.ProbabilityRatioLocalSetup)
    (ratioCalculation : context.framework.ProbabilityRatioCalculation)
    (simulationLocalSetup :
      context.framework.SimulationAssessmentLocalSetup)
    (simulationCalculation : context.framework.SimulationSlopeCalculation)
    (indirectSupportBridge : context.framework.IndirectSupportBridge)
    (secondLawLocalSetup :
      context.framework.SecondLawAssessmentLocalSetup)
    (entropyInterpretation :
      context.framework.EntropyProductionInterpretation)
    (secondLawBridge : context.framework.SecondLawBridge)
    (scopeCalculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have measure :=
    context.segment_measure_route_is_semantically_realized
      measureSetup measureProposal
  have reversalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reversalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.segmentMeasure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact measure
  have reversal :=
    context.reversal_pair_route_is_semantically_realized
      reversalDependencies reversalLocalSetup reversalCalculation
  have ratioDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ratioRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.reversalPair, .segmentMeasure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact reversal
    · exact measure
  have ratio :=
    context.probability_ratio_route_is_semantically_realized
      ratioDependencies ratioLocalSetup ratioCalculation
  have numericalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numericalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.probabilityRatio, .reversalPair, .segmentMeasure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact ratio
    · exact reversal
    · exact measure
  have numerical :=
    context.numerical_assessment_route_is_semantically_realized
      numericalDependencies simulationLocalSetup simulationCalculation
        indirectSupportBridge
  have secondLawDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds secondLawRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.probabilityRatio, .numericalAssessment, .reversalPair,
        .segmentMeasure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact ratio
    · exact numerical
    · exact reversal
    · exact measure
  have secondLaw :=
    context.second_law_assessment_route_is_semantically_realized
      secondLawDependencies secondLawLocalSetup entropyInterpretation
        secondLawBridge
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.segmentMeasure, .numericalAssessment, .secondLawAssessment,
        .probabilityRatio, .reversalPair]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact measure
    · exact numerical
    · exact secondLaw
    · exact ratio
    · exact reversal
  have scope :=
    context.scope_assessment_route_is_semantically_realized
      scopeDependencies scopeCalculation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.segmentMeasure, .reversalPair, .probabilityRatio,
        .numericalAssessment, .secondLawAssessment, .scopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact measure
    · exact reversal
    · exact ratio
    · exact numerical
    · exact secondLaw
    · exact scope
  have complete :=
    context.complete_assessment_route_is_semantically_realized
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.segmentMeasure, .reversalPair, .probabilityRatio,
      .numericalAssessment, .secondLawAssessment, .scopeAssessment,
      .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact measure
  · exact reversal
  · exact ratio
  · exact numerical
  · exact secondLaw
  · exact scope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.EvansCohenMorriss1993
