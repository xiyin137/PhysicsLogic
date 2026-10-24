import PhysicsLogic.Papers.GurneyCondon1928
import PhysicsLogic.Papers.GurneyCondon1928.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Gurney-Condon 1928

Every source-map atom is interpreted through paper-local overlapping-wave,
rate-comparison, scattering-consistency, and interpretive-scope semantics.
Source-facing contracts are premise-free claims; every premise-bearing step
reconstructs its conclusion from the exact checked premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GurneyCondon1928

open PhysicsLogic.Logic

structure SemanticContext (T : GurneyCondonTypes) where
  framework : RadioactiveDisintegrationFramework T

namespace SemanticContext

variable {T : GurneyCondonTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .lowerRadioactivitySetup =>
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.lowerSelection context.framework.lowerPotential
  | .lowerWaveOverlapCalculation =>
      context.framework.WaveOverlapCalculationAt
        context.framework.lowerSelection context.framework.lowerPotential
  | .lowerWaveOverlapDecay =>
      context.framework.EstablishedWaveOverlapDecayAt
        context.framework.lowerSelection context.framework.lowerPotential
  | .higherRadioactivitySetup =>
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.higherSelection context.framework.higherPotential
  | .higherWaveOverlapCalculation =>
      context.framework.WaveOverlapCalculationAt
        context.framework.higherSelection context.framework.higherPotential
  | .higherWaveOverlapDecay =>
      context.framework.EstablishedWaveOverlapDecayAt
        context.framework.higherSelection context.framework.higherPotential
  | .overlapRateComparisonCalculation =>
      context.framework.OverlapRateComparisonCalculation
  | .establishedOverlapRateComparison =>
      context.framework.EstablishedOverlapRateComparison
  | .scatteringConsistencyCalculation =>
      context.framework.ScatteringConsistencyCalculation
  | .establishedScatteringConsistency =>
      context.framework.EstablishedScatteringConsistency
  | .interpretiveScope => context.framework.InterpretiveScope
  | .completeScopedResult => context.framework.CompleteScopedResult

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
      argument.ClaimsHold context.interpretAtom premises →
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

theorem lower_wave_overlap_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.lowerSelection context.framework.lowerPotential)
    (calculation :
      context.framework.WaveOverlapCalculationAt
        context.framework.lowerSelection context.framework.lowerPotential) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerWaveOverlapDecay := by
  have stepsSound :
      argument.StepsSound context.interpretAtom lowerDecayRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowerRadioactivitySetup, .supplyLowerWaveOverlapCalculation,
        .deriveLowerDecay]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLowerRadioactivitySetup
        .lowerSetup (by decide)
        (atomClaim context .lowerSetup .lowerRadioactivitySetup
          (by rfl) setup)
    · exact certifyPremiseFreeStep context
        .supplyLowerWaveOverlapCalculation .lowerWaveCalculation
          (by decide)
        (atomClaim context .lowerWaveCalculation
          .lowerWaveOverlapCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveLowerDecay
        [.lowerSetup, .lowerWaveCalculation] .lowerDecayResult
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.lowerSetup, .lowerWaveCalculation] premises .lowerSetup
          .lowerRadioactivitySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.lowerSetup, .lowerWaveCalculation] premises
          .lowerWaveCalculation .lowerWaveOverlapCalculation
            (by simp) (by rfl)
      exact atomClaim context .lowerDecayResult .lowerWaveOverlapDecay
        (by rfl)
        (context.framework
          |>.overlapping_interior_and_exterior_waves_establish_spontaneous_decay
            context.framework.lowerSelection context.framework.lowerPotential
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lowerDecayRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .lowerWaveOverlapDecay lowerDecayRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem higher_wave_overlap_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.higherSelection context.framework.higherPotential)
    (calculation :
      context.framework.WaveOverlapCalculationAt
        context.framework.higherSelection context.framework.higherPotential) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherWaveOverlapDecay := by
  have stepsSound :
      argument.StepsSound context.interpretAtom higherDecayRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHigherRadioactivitySetup, .supplyHigherWaveOverlapCalculation,
        .deriveHigherDecay]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHigherRadioactivitySetup
        .higherSetup (by decide)
        (atomClaim context .higherSetup .higherRadioactivitySetup
          (by rfl) setup)
    · exact certifyPremiseFreeStep context
        .supplyHigherWaveOverlapCalculation .higherWaveCalculation
          (by decide)
        (atomClaim context .higherWaveCalculation
          .higherWaveOverlapCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveHigherDecay
        [.higherSetup, .higherWaveCalculation] .higherDecayResult
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.higherSetup, .higherWaveCalculation] premises .higherSetup
          .higherRadioactivitySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.higherSetup, .higherWaveCalculation] premises
          .higherWaveCalculation .higherWaveOverlapCalculation
            (by simp) (by rfl)
      exact atomClaim context .higherDecayResult .higherWaveOverlapDecay
        (by rfl)
        (context.framework
          |>.overlapping_interior_and_exterior_waves_establish_spontaneous_decay
            context.framework.higherSelection
              context.framework.higherPotential selectedSetup
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherDecayRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .higherWaveOverlapDecay higherDecayRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem overlap_rate_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerWaveOverlapDecay)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherWaveOverlapDecay)
    (calculation : context.framework.OverlapRateComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .overlapRateComparison := by
  have stepsSound :
      argument.StepsSound context.interpretAtom comparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyOverlapRateComparisonCalculation, .deriveEnergyRateTrend]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyOverlapRateComparisonCalculation .comparisonCalculation
          (by decide)
        (atomClaim context .comparisonCalculation
          .overlapRateComparisonCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveEnergyRateTrend
        [.lowerDecayResult, .higherDecayResult, .comparisonCalculation]
          .comparisonResult (by decide)
      intro premises
      have lower := atomOfPremise context
        [.lowerDecayResult, .higherDecayResult, .comparisonCalculation]
        premises .lowerDecayResult .lowerWaveOverlapDecay
          (by simp) (by rfl)
      have higher := atomOfPremise context
        [.lowerDecayResult, .higherDecayResult, .comparisonCalculation]
        premises .higherDecayResult .higherWaveOverlapDecay
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.lowerDecayResult, .higherDecayResult, .comparisonCalculation]
        premises .comparisonCalculation .overlapRateComparisonCalculation
          (by simp) (by rfl)
      exact atomClaim context .comparisonResult
        .establishedOverlapRateComparison (by rfl)
        (context.framework
          |>.overlap_sensitivity_establishes_the_conditional_energy_rate_trend
            lower higher selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds comparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowerWaveOverlapDecay, .higherWaveOverlapDecay]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact lowerCertificate
    · exact higherCertificate
  exact certifyRoute context .overlapRateComparison comparisonRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem lower_decay_result_retains_selected_source_value_package
    (context : SemanticContext T)
    (result :
      context.framework.EstablishedWaveOverlapDecayAt
        context.framework.lowerSelection context.framework.lowerPotential) :
    context.framework.SelectedWaveOverlapChanceFormulaPackageAt
      context.framework.lowerSelection :=
  context.framework
    |>.established_overlap_decay_retains_selected_source_value_package
      context.framework.lowerSelection context.framework.lowerPotential result

theorem higher_decay_result_retains_selected_source_value_package
    (context : SemanticContext T)
    (result :
      context.framework.EstablishedWaveOverlapDecayAt
        context.framework.higherSelection context.framework.higherPotential) :
    context.framework.SelectedWaveOverlapChanceFormulaPackageAt
      context.framework.higherSelection :=
  context.framework
    |>.established_overlap_decay_retains_selected_source_value_package
      context.framework.higherSelection context.framework.higherPotential
        result

theorem comparison_result_retains_conditional_value_ordering_package
    (context : SemanticContext T)
    (result : context.framework.EstablishedOverlapRateComparison) :
    context.framework.ConditionalEnergyRateOrderingFormulaPackageAt :=
  context.framework
    |>.established_overlap_comparison_retains_conditional_value_ordering
      result

theorem scattering_consistency_route_is_semantically_realized
    (context : SemanticContext T)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerWaveOverlapDecay)
    (calculation : context.framework.ScatteringConsistencyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scatteringConsistency := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scatteringRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyScatteringConsistencyCalculation, .deriveScatteringConsistency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyScatteringConsistencyCalculation .scatteringCalculation
          (by decide)
        (atomClaim context .scatteringCalculation
          .scatteringConsistencyCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveScatteringConsistency
        [.lowerDecayResult, .scatteringCalculation] .scatteringResult
          (by decide)
      intro premises
      have lower := atomOfPremise context
        [.lowerDecayResult, .scatteringCalculation] premises
          .lowerDecayResult .lowerWaveOverlapDecay (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.lowerDecayResult, .scatteringCalculation] premises
          .scatteringCalculation .scatteringConsistencyCalculation
            (by simp) (by rfl)
      exact atomClaim context .scatteringResult
        .establishedScatteringConsistency (by rfl)
        (context.framework
          |>.exterior_turning_point_establishes_scattering_consistency
            lower selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scatteringRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowerWaveOverlapDecay]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact lowerCertificate
  exact certifyRoute context .scatteringConsistency scatteringRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem interpretive_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.InterpretiveScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretiveScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainInterpretiveScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .retainInterpretiveScope
      .interpretiveScope (by decide)
      (atomClaim context .interpretiveScope .interpretiveScope
        (by rfl) scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .interpretiveScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerWaveOverlapDecay)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherWaveOverlapDecay)
    (comparisonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .overlapRateComparison)
    (scatteringCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scatteringConsistency)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interpretiveScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.comparisonResult, .scatteringResult, .interpretiveScope]
      .completeResult (by decide)
    intro premises
    have comparison := atomOfPremise context
      [.comparisonResult, .scatteringResult, .interpretiveScope]
      premises .comparisonResult .establishedOverlapRateComparison
        (by simp) (by rfl)
    have scattering := atomOfPremise context
      [.comparisonResult, .scatteringResult, .interpretiveScope]
      premises .scatteringResult .establishedScatteringConsistency
        (by simp) (by rfl)
    have scope := atomOfPremise context
      [.comparisonResult, .scatteringResult, .interpretiveScope]
      premises .interpretiveScope .interpretiveScope
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.decay_comparison_scattering_and_scope_establish_complete_result
          comparison scattering scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.overlapRateComparison, .scatteringConsistency,
        .interpretiveScope, .lowerWaveOverlapDecay,
        .higherWaveOverlapDecay]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact comparisonCertificate
    · exact scatteringCertificate
    · exact scopeCertificate
    · exact lowerCertificate
    · exact higherCertificate
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (lowerSetup :
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.lowerSelection context.framework.lowerPotential)
    (lowerCalculation :
      context.framework.WaveOverlapCalculationAt
        context.framework.lowerSelection context.framework.lowerPotential)
    (higherSetup :
      context.framework.PotentialAndRadioactivitySetupAt
        context.framework.higherSelection context.framework.higherPotential)
    (higherCalculation :
      context.framework.WaveOverlapCalculationAt
        context.framework.higherSelection context.framework.higherPotential)
    (comparisonCalculation :
      context.framework.OverlapRateComparisonCalculation)
    (scatteringCalculation :
      context.framework.ScatteringConsistencyCalculation)
    (scope : context.framework.InterpretiveScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have lowerCertificate :=
    lower_wave_overlap_decay_route_is_semantically_realized
      context lowerSetup lowerCalculation
  have higherCertificate :=
    higher_wave_overlap_decay_route_is_semantically_realized
      context higherSetup higherCalculation
  have comparisonCertificate :=
    overlap_rate_comparison_route_is_semantically_realized
      context lowerCertificate higherCertificate comparisonCalculation
  have scatteringCertificate :=
    scattering_consistency_route_is_semantically_realized
      context lowerCertificate scatteringCalculation
  have scopeCertificate :=
    interpretive_scope_route_is_semantically_realized context scope
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context lowerCertificate higherCertificate comparisonCertificate
        scatteringCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.lowerWaveOverlapDecay, .higherWaveOverlapDecay,
      .overlapRateComparison, .scatteringConsistency,
      .interpretiveScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowerCertificate
  · exact higherCertificate
  · exact comparisonCertificate
  · exact scatteringCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.GurneyCondon1928
