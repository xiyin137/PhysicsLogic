import PhysicsLogic.Papers.GallavottiCohen1995
import PhysicsLogic.Papers.GallavottiCohen1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Gallavotti and Cohen 1995

Every source atom has a paper-local semantic interpretation and every route
is certified through the substantive theorem that realizes its declared
output.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GallavottiCohen1995

open PhysicsLogic.Logic

structure SemanticContext (T : GallavottiCohenTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : GallavottiCohenTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .dynamicalSetup => context.framework.DynamicalSetup
  | .meanPositivityStatus =>
      context.framework.MeanContractionPositivityStatus
  | .attractorCalculation => context.framework.AttractorCalculation
  | .establishedDynamics =>
      context.framework.EstablishedDissipativeReversibleSetup
  | .chaoticSetup => context.framework.ChaoticHypothesisSetup
  | .chaoticAssessment => context.framework.ChaoticHypothesisAssessment
  | .establishedChaoticHypothesis =>
      context.framework.EstablishedChaoticHypothesis
  | .srbSetup => context.framework.SRBConstructionSetup
  | .markovCalculation => context.framework.MarkovPartitionCalculation
  | .establishedSrbConstruction =>
      context.framework.EstablishedSRBConstruction
  | .fluctuationSetup => context.framework.FluctuationSymmetrySetup
  | .reversalRatioCalculation =>
      context.framework.TimeReversalRatioCalculation
  | .printedLeadingProbabilityRatioFormula =>
      context.framework.PrintedLeadingProbabilityRatioFormulaAt
  | .finiteAndLongTimeBridge =>
      context.framework.FiniteAndLongTimeBridge
  | .establishedFluctuationSymmetry =>
      context.framework.EstablishedFluctuationSymmetry
  | .comparisonSetup => context.framework.NumericalComparisonSetup
  | .comparisonCalculation =>
      context.framework.NumericalComparisonCalculation
  | .establishedNumericalComparison =>
      context.framework.EstablishedNumericalComparison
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
The SRB-result atom retains the selected journal p. 2695 equations (2)-(3)
readout beside the imported Markov-partition construction.
-/
theorem srb_result_atom_retains_printed_equations_two_and_three
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedSrbConstruction) :
    context.framework.SelectedSRBFinitePartitionFormulaAt := by
  change context.framework.EstablishedSRBConstruction at result
  exact
    context.framework
      |>.srb_construction_retains_printed_equations_two_and_three result

theorem fluctuation_result_atom_retains_actual_weighted_aggregation
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedFluctuationSymmetry) :
    context.framework.fluctuationWeights.srbModel.NonvacuousWeightedAggregationAt
      context.framework.fluctuationWeights.selectedEvent :=
  context.framework.established_fluctuation_symmetry_retains_actual_weighted_aggregation result

theorem fluctuation_result_atom_retains_the_logarithmic_error_bound
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedFluctuationSymmetry) :
    context.framework.fluctuationWeights.srbModel.NonvacuousLogarithmicEstimateAt
      context.framework.fluctuationWeights.selectedEvent
      (context.framework.normalizedFluctuationValueAt context.framework.positiveProduction *
        context.framework.selectedFluctuationScale)
      context.framework.fluctuationWeights.logCorrectionBound :=
  context.framework.established_fluctuation_symmetry_retains_the_logarithmic_error_bound result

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
    (premiseIds : List ClaimId)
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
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

private theorem certifyDependentRoute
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

theorem dissipative_reversible_dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DynamicalSetup)
    (positivityStatus : context.framework.MeanContractionPositivityStatus)
    (calculation : context.framework.AttractorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dissipativeReversibleDynamics := by
  have setupClaim := atomClaim context .dynamicsSetup .dynamicalSetup
    (by rfl) setup
  have positivityStatusClaim := atomClaim context .meanPositivityStatus
    .meanPositivityStatus (by rfl) positivityStatus
  have calculationClaim := atomClaim context .attractorCalculation
    .attractorCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor,
        .establishDynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDynamicsSetup .dynamicsSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateMeanPositivityStatus
        .meanPositivityStatus (by decide) positivityStatusClaim
    · exact certifyPremiseFreeStep context .calculateAttractor
        .attractorCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishDynamics
        [.dynamicsSetup, .meanPositivityStatus, .attractorCalculation]
        .dynamicsResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.dynamicsSetup, .meanPositivityStatus, .attractorCalculation]
          premises .dynamicsSetup .dynamicalSetup (by simp) (by rfl)
      have positivityStatusFromPremises :=
        atomOfPremise context
          [.dynamicsSetup, .meanPositivityStatus, .attractorCalculation]
          premises .meanPositivityStatus .meanPositivityStatus
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsSetup, .meanPositivityStatus, .attractorCalculation]
          premises .attractorCalculation .attractorCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .dynamicsResult .establishedDynamics
          (by rfl)
          (context.framework
            |>.contraction_and_reversal_establish_selected_steady_state
              setupFromPremises positivityStatusFromPremises
                calculationFromPremises)
  exact certifyIndependentRoute context .dissipativeReversibleDynamics
    dynamicsRoute (by rfl) (by rfl) stepsSound
      (by rfl) (by rfl) (by rfl)

theorem chaotic_hypothesis_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (setup : context.framework.ChaoticHypothesisSetup)
    (assessment : context.framework.ChaoticHypothesisAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chaoticHypothesis := by
  have setupClaim := atomClaim context .chaoticSetup .chaoticSetup
    (by rfl) setup
  have assessmentClaim := atomClaim context .chaoticAssessment
    .chaoticAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom chaoticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChaoticSetup, .assessChaoticHypothesis,
        .establishChaoticHypothesis]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChaoticSetup
        .chaoticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessChaoticHypothesis
        .chaoticAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .establishChaoticHypothesis
        [.dynamicsResult, .chaoticSetup, .chaoticAssessment] .chaoticResult
          (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .chaoticSetup, .chaoticAssessment]
          premises .dynamicsResult .establishedDynamics
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .chaoticSetup, .chaoticAssessment]
          premises .chaoticSetup .chaoticSetup (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .chaoticSetup, .chaoticAssessment]
          premises .chaoticAssessment .chaoticAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .chaoticResult .establishedChaoticHypothesis
          (by rfl)
          (context.framework
            |>.ruelle_principle_is_applied_through_explicit_chaotic_hypothesis
              dynamicsFromPremises setupFromPremises
                assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chaoticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.dissipativeReversibleDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dynamicsCertificate
  exact certifyDependentRoute context .chaoticHypothesis chaoticRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem srb_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (setup : context.framework.SRBConstructionSetup)
    (calculation : context.framework.MarkovPartitionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .srbConstruction := by
  have setupClaim := atomClaim context .srbSetup .srbSetup (by rfl) setup
  have calculationClaim := atomClaim context .markovCalculation
    .markovCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom srbRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSrbSetup, .calculateMarkovEnsemble, .establishSrbConstruction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSrbSetup
        .srbSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateMarkovEnsemble
        .markovCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishSrbConstruction
        [.chaoticResult, .srbSetup, .markovCalculation] .srbResult
          (by decide)
      intro premises
      have chaoticFromPremises :=
        atomOfPremise context
          [.chaoticResult, .srbSetup, .markovCalculation]
          premises .chaoticResult .establishedChaoticHypothesis
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.chaoticResult, .srbSetup, .markovCalculation]
          premises .srbSetup .srbSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.chaoticResult, .srbSetup, .markovCalculation]
          premises .markovCalculation .markovCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .srbResult .establishedSrbConstruction
          (by rfl)
          (context.framework
            |>.imported_srb_theorem_and_partition_calculation_define_ensemble
              chaoticFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds srbRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.chaoticHypothesis, .dissipativeReversibleDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact chaoticCertificate
    · exact dynamicsCertificate
  exact certifyDependentRoute context .srbConstruction srbRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem fluctuation_symmetry_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (srbCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .srbConstruction)
    (setup : context.framework.FluctuationSymmetrySetup)
    (calculation : context.framework.TimeReversalRatioCalculation)
    (bridge : context.framework.FiniteAndLongTimeBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationSymmetry := by
  have setupClaim := atomClaim context .fluctuationSetup .fluctuationSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .ratioCalculation
    .reversalRatioCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .finiteLongTimeBridge
    .finiteAndLongTimeBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom fluctuationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluctuationSetup, .calculateReversalRatio,
        .retainPrintedLeadingRatioFormula,
        .stateFiniteAndLongTimeBridge,
        .establishFluctuationSymmetry]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFluctuationSetup
        .fluctuationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateReversalRatio
        .ratioCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedLeadingRatioFormula
          [.srbResult, .fluctuationSetup, .ratioCalculation]
            .leadingRatioFormula (by decide)
      intro premises
      have srbFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation] premises
          .srbResult .establishedSrbConstruction (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation] premises
          .fluctuationSetup .fluctuationSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation] premises
          .ratioCalculation .reversalRatioCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .leadingRatioFormula
          .printedLeadingProbabilityRatioFormula (by rfl)
          (context.framework
            |>.time_reversal_ratio_calculation_retains_printed_leading_formula
              srbFromPremises setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .stateFiniteAndLongTimeBridge .finiteLongTimeBridge
          (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .establishFluctuationSymmetry
          [.srbResult, .fluctuationSetup, .ratioCalculation,
            .finiteLongTimeBridge] .fluctuationResult
              (by decide)
      intro premises
      have srbFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation,
            .finiteLongTimeBridge] premises
          .srbResult .establishedSrbConstruction (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation,
            .finiteLongTimeBridge] premises
          .fluctuationSetup .fluctuationSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation,
            .finiteLongTimeBridge] premises
          .ratioCalculation .reversalRatioCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.srbResult, .fluctuationSetup, .ratioCalculation,
            .finiteLongTimeBridge] premises
          .finiteLongTimeBridge .finiteAndLongTimeBridge
            (by simp) (by rfl)
      exact
        atomClaim context .fluctuationResult
          .establishedFluctuationSymmetry (by rfl)
          (context.framework
            |>.time_reversal_and_srb_weights_yield_long_time_symmetry
              srbFromPremises setupFromPremises
                calculationFromPremises bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fluctuationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.srbConstruction, .chaoticHypothesis,
        .dissipativeReversibleDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact srbCertificate
    · exact chaoticCertificate
    · exact dynamicsCertificate
  exact certifyDependentRoute context .fluctuationSymmetry fluctuationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem numerical_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (srbCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .srbConstruction)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSymmetry)
    (setup : context.framework.NumericalComparisonSetup)
    (calculation : context.framework.NumericalComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalComparison := by
  have setupClaim := atomClaim context .comparisonSetup .comparisonSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .comparisonCalculation
    .comparisonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom comparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComparisonSetup, .calculateComparison,
        .establishNumericalComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateComparisonSetup
        .comparisonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateComparison
        .comparisonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .establishNumericalComparison
        [.fluctuationResult, .comparisonSetup, .comparisonCalculation]
          .comparisonResult (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context
          [.fluctuationResult, .comparisonSetup, .comparisonCalculation]
          premises .fluctuationResult .establishedFluctuationSymmetry
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.fluctuationResult, .comparisonSetup, .comparisonCalculation]
          premises .comparisonSetup .comparisonSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fluctuationResult, .comparisonSetup, .comparisonCalculation]
          premises .comparisonCalculation .comparisonCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .comparisonResult
          .establishedNumericalComparison (by rfl)
          (context.framework
            |>.predicted_linear_odd_ratio_matches_selected_experiment
              fluctuationFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds comparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fluctuationSymmetry, .srbConstruction, .chaoticHypothesis,
        .dissipativeReversibleDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact fluctuationCertificate
    · exact srbCertificate
    · exact chaoticCertificate
    · exact dynamicsCertificate
  exact certifyDependentRoute context .numericalComparison comparisonRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (srbCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .srbConstruction)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSymmetry)
    (comparisonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalComparison)
    (calculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have calculationClaim := atomClaim context .scopeCalculation
    .scopeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateScope, .establishScopeAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateScope
        .scopeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishScopeAssessment
        [.chaoticResult, .fluctuationResult, .comparisonResult,
          .scopeCalculation] .scopeResult (by decide)
      intro premises
      have chaoticFromPremises :=
        atomOfPremise context
          [.chaoticResult, .fluctuationResult, .comparisonResult,
            .scopeCalculation] premises
          .chaoticResult .establishedChaoticHypothesis
            (by simp) (by rfl)
      have fluctuationFromPremises :=
        atomOfPremise context
          [.chaoticResult, .fluctuationResult, .comparisonResult,
            .scopeCalculation] premises
          .fluctuationResult .establishedFluctuationSymmetry
            (by simp) (by rfl)
      have comparisonFromPremises :=
        atomOfPremise context
          [.chaoticResult, .fluctuationResult, .comparisonResult,
            .scopeCalculation] premises
          .comparisonResult .establishedNumericalComparison
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.chaoticResult, .fluctuationResult, .comparisonResult,
            .scopeCalculation] premises
          .scopeCalculation .scopeCalculation (by simp) (by rfl)
      exact
        atomClaim context .scopeResult .establishedScopeAssessment
          (by rfl)
          (context.framework
            |>.unproved_hyperbolicity_and_bounded_corrections_limit_scope
              chaoticFromPremises fluctuationFromPremises
                comparisonFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.chaoticHypothesis, .fluctuationSymmetry, .numericalComparison,
        .dissipativeReversibleDynamics, .srbConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact chaoticCertificate
    · exact fluctuationCertificate
    · exact comparisonCertificate
    · exact dynamicsCertificate
    · exact srbCertificate
  exact certifyDependentRoute context .scopeAssessment scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (srbCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .srbConstruction)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSymmetry)
    (comparisonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalComparison)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment)
    : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.dynamicsResult, .chaoticResult, .srbResult, .fluctuationResult,
        .comparisonResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have dynamicsFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .dynamicsResult .establishedDynamics
          (by simp) (by rfl)
    have chaoticFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .chaoticResult .establishedChaoticHypothesis
          (by simp) (by rfl)
    have srbFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .srbResult .establishedSrbConstruction
          (by simp) (by rfl)
    have fluctuationFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .fluctuationResult .establishedFluctuationSymmetry
          (by simp) (by rfl)
    have comparisonFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .comparisonResult .establishedNumericalComparison
          (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult]
        premises .scopeResult .establishedScopeAssessment
          (by simp) (by rfl)
    exact
      atomClaim context .completeResult .completeResult (by rfl)
        (context.framework.complete_gallavotti_cohen_1995_logic
          dynamicsFromPremises chaoticFromPremises srbFromPremises
            fluctuationFromPremises comparisonFromPremises
              scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.dissipativeReversibleDynamics, .chaoticHypothesis, .srbConstruction,
        .fluctuationSymmetry, .numericalComparison, .scopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact chaoticCertificate
    · exact srbCertificate
    · exact fluctuationCertificate
    · exact comparisonCertificate
    · exact scopeCertificate
  exact certifyDependentRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (dynamics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipativeReversibleDynamics)
    (chaotic :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chaoticHypothesis)
    (srb :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .srbConstruction)
    (fluctuation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSymmetry)
    (comparison :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalComparison)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.GallavottiCohen1995
