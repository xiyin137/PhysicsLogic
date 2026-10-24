import PhysicsLogic.Papers.Kibble1976
import PhysicsLogic.Papers.Kibble1976.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kibble 1976

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kibble1976

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : Kibble1976Types) where
  framework : CosmicDomainFramework T

namespace SemanticContext

variable {T : Kibble1976Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .symmetryBreakingSetup =>
      context.framework.SymmetryBreakingSetup
  | .finiteTemperaturePhaseSourceFormula =>
      context.framework.FiniteTemperaturePhaseSourceFormulaAt
  | .protodomainFormationCalculation =>
      context.framework.ProtodomainFormationCalculation
  | .establishedProtodomainFormation =>
      context.framework.EstablishedProtodomainFormation
  | .wallObstructionSetup =>
      context.framework.WallObstructionSetup
  | .wallTopologyCalculation =>
      context.framework.WallTopologyCalculation
  | .establishedWallFormation =>
      context.framework.EstablishedWallFormation
  | .stringObstructionSetup =>
      context.framework.StringObstructionSetup
  | .stringTopologyCalculation =>
      context.framework.StringTopologyCalculation
  | .establishedStringFormation =>
      context.framework.EstablishedStringFormation
  | .monopoleObstructionSetup =>
      context.framework.MonopoleObstructionSetup
  | .monopoleTopologyCalculation =>
      context.framework.MonopoleTopologyCalculation
  | .establishedMonopoleFormation =>
      context.framework.EstablishedMonopoleFormation
  | .productionEstimateAssumptions =>
      context.framework.ProductionEstimateAssumptions
  | .productionEstimateCalculation =>
      context.framework.ProductionEstimateCalculation
  | .establishedProductionEstimates =>
      context.framework.EstablishedProductionEstimates
  | .evolutionAssessmentCalculation =>
      context.framework.EvolutionAssessmentCalculation
  | .establishedEvolutionAssessment =>
      context.framework.EstablishedEvolutionAssessment
  | .scopeAssessmentCalculation =>
      context.framework.ScopeAssessmentCalculation
  | .establishedScopeAssessment =>
      context.framework.EstablishedScopeAssessment
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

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

theorem symmetry_breaking_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SymmetryBreakingSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .symmetryBreaking := by
  have setupClaim :=
    atomClaim context .symmetrySetup .symmetryBreakingSetup
      (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom symmetryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSymmetrySetup, .retainThermalPhaseFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateSymmetrySetup
        .symmetrySetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .retainThermalPhaseFormula
        [.symmetrySetup] .thermalPhaseFormula (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.symmetrySetup] premises
          .symmetrySetup .symmetryBreakingSetup (by simp) (by rfl)
      exact atomClaim context .thermalPhaseFormula
        .finiteTemperaturePhaseSourceFormula (by rfl)
          (context.framework
            |>.symmetry_setup_retains_printed_thermal_potential_formulas
              selectedSetup)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds symmetryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .symmetryBreaking symmetryRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem protodomain_formation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds protodomainRoute))
    (calculation : context.framework.ProtodomainFormationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protodomainFormation := by
  have calculationClaim :=
    atomClaim context .protodomainCalculation
      .protodomainFormationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom protodomainRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateProtodomains, .deriveProtodomains]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateProtodomains
        .protodomainCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveProtodomains
        [.symmetrySetup, .thermalPhaseFormula, .protodomainCalculation]
        .protodomainResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.symmetrySetup, .thermalPhaseFormula, .protodomainCalculation] premises
          .symmetrySetup .symmetryBreakingSetup (by simp) (by rfl)
      have thermalFromPremises := atomOfPremise context
        [.symmetrySetup, .thermalPhaseFormula, .protodomainCalculation] premises
          .thermalPhaseFormula .finiteTemperaturePhaseSourceFormula
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.symmetrySetup, .thermalPhaseFormula, .protodomainCalculation] premises
          .protodomainCalculation .protodomainFormationCalculation
            (by simp) (by rfl)
      exact atomClaim context .protodomainResult
        .establishedProtodomainFormation (by rfl)
        (context.framework
          |>.independent_random_vacuum_choices_form_nonequilibrium_protodomains
            setupFromPremises thermalFromPremises calculationFromPremises)
  exact
    certifyRoute context .protodomainFormation protodomainRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem wall_formation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds wallRoute))
    (setup : context.framework.WallObstructionSetup)
    (calculation : context.framework.WallTopologyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wallFormation := by
  have setupClaim :=
    atomClaim context .wallSetup .wallObstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .wallCalculation .wallTopologyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom wallRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWallSetup, .calculateWallTopology, .deriveWall]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWallSetup
        .wallSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateWallTopology
        .wallCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWall
        [.protodomainResult, .wallSetup, .wallCalculation]
        .wallResult (by decide)
      intro premises
      have protodomainsFromPremises := atomOfPremise context
        [.protodomainResult, .wallSetup, .wallCalculation] premises
          .protodomainResult .establishedProtodomainFormation
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.protodomainResult, .wallSetup, .wallCalculation] premises
          .wallSetup .wallObstructionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.protodomainResult, .wallSetup, .wallCalculation] premises
          .wallCalculation .wallTopologyCalculation (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨meeting, piZero, distinctComponents⟩
      exact atomClaim context .wallResult .establishedWallFormation
        (by rfl)
        (context.framework
          |>.disconnected_vacuum_components_trap_domain_wall
            protodomainsFromPremises meeting piZero distinctComponents
              calculationFromPremises)
  exact
    certifyRoute context .wallFormation wallRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem string_formation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stringRoute))
    (setup : context.framework.StringObstructionSetup)
    (calculation : context.framework.StringTopologyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stringFormation := by
  have setupClaim :=
    atomClaim context .stringSetup .stringObstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .stringCalculation .stringTopologyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stringRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStringSetup, .calculateStringTopology, .deriveString]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStringSetup
        .stringSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateStringTopology
        .stringCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveString
        [.protodomainResult, .stringSetup, .stringCalculation]
        .stringResult (by decide)
      intro premises
      have protodomainsFromPremises := atomOfPremise context
        [.protodomainResult, .stringSetup, .stringCalculation] premises
          .protodomainResult .establishedProtodomainFormation
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.protodomainResult, .stringSetup, .stringCalculation] premises
          .stringSetup .stringObstructionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.protodomainResult, .stringSetup, .stringCalculation] premises
          .stringCalculation .stringTopologyCalculation (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨meeting, loop, piOne, noncontractible⟩
      exact atomClaim context .stringResult .establishedStringFormation
        (by rfl)
        (context.framework
          |>.noncontractible_loop_traps_cosmic_string
            protodomainsFromPremises meeting loop piOne noncontractible
              calculationFromPremises)
  exact
    certifyRoute context .stringFormation stringRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem monopole_formation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds monopoleRoute))
    (setup : context.framework.MonopoleObstructionSetup)
    (calculation : context.framework.MonopoleTopologyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleFormation := by
  have setupClaim :=
    atomClaim context .monopoleSetup .monopoleObstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .monopoleCalculation .monopoleTopologyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom monopoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMonopoleSetup, .calculateMonopoleTopology, .deriveMonopole]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMonopoleSetup
        .monopoleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateMonopoleTopology
        .monopoleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMonopole
        [.protodomainResult, .monopoleSetup, .monopoleCalculation]
        .monopoleResult (by decide)
      intro premises
      have protodomainsFromPremises := atomOfPremise context
        [.protodomainResult, .monopoleSetup, .monopoleCalculation]
          premises .protodomainResult .establishedProtodomainFormation
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.protodomainResult, .monopoleSetup, .monopoleCalculation]
          premises .monopoleSetup .monopoleObstructionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.protodomainResult, .monopoleSetup, .monopoleCalculation]
          premises .monopoleCalculation .monopoleTopologyCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨meeting, surface, piTwo, noncontractible⟩
      exact atomClaim context .monopoleResult
        .establishedMonopoleFormation (by rfl)
        (context.framework
          |>.noncontractible_surface_traps_monopole
            protodomainsFromPremises meeting surface piTwo noncontractible
              calculationFromPremises)
  exact
    certifyRoute context .monopoleFormation monopoleRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem production_estimates_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds productionRoute))
    (assumptions : context.framework.ProductionEstimateAssumptions)
    (calculation : context.framework.ProductionEstimateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .productionEstimates := by
  have assumptionsClaim :=
    atomClaim context .productionAssumptions
      .productionEstimateAssumptions (by rfl) assumptions
  have calculationClaim :=
    atomClaim context .productionCalculation
      .productionEstimateCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom productionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProductionAssumptions, .calculateProductionEstimates,
        .deriveProductionEstimates]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProductionAssumptions
        .productionAssumptions
          (by decide) assumptionsClaim
    · exact certifyPremiseFreeStep context .calculateProductionEstimates
        .productionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveProductionEstimates
        [.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation]
        .productionResult (by decide)
      intro premises
      have stringsFromPremises := atomOfPremise context
        [.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation] premises
          .stringResult .establishedStringFormation (by simp) (by rfl)
      have monopolesFromPremises := atomOfPremise context
        [.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation] premises
          .monopoleResult .establishedMonopoleFormation
            (by simp) (by rfl)
      have assumptionsFromPremises := atomOfPremise context
        [.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation] premises
          .productionAssumptions .productionEstimateAssumptions
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation] premises
          .productionCalculation .productionEstimateCalculation
            (by simp) (by rfl)
      exact atomClaim context .productionResult
        .establishedProductionEstimates (by rfl)
        (context.framework
          |>.shortest_path_rule_yields_qualified_initial_defect_estimates
            stringsFromPremises monopolesFromPremises
              assumptionsFromPremises calculationFromPremises)
  exact
    certifyRoute context .productionEstimates productionRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem evolution_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evolutionRoute))
    (calculation : context.framework.EvolutionAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evolutionAssessment := by
  have calculationClaim :=
    atomClaim context .evolutionCalculation
      .evolutionAssessmentCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom evolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateEvolution, .deriveEvolution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateEvolution
        .evolutionCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEvolution
        [.wallResult, .stringResult, .evolutionCalculation]
        .evolutionResult (by decide)
      intro premises
      have wallsFromPremises := atomOfPremise context
        [.wallResult, .stringResult, .evolutionCalculation] premises
          .wallResult .establishedWallFormation (by simp) (by rfl)
      have stringsFromPremises := atomOfPremise context
        [.wallResult, .stringResult, .evolutionCalculation] premises
          .stringResult .establishedStringFormation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.wallResult, .stringResult, .evolutionCalculation] premises
          .evolutionCalculation .evolutionAssessmentCalculation
            (by simp) (by rfl)
      exact atomClaim context .evolutionResult
        .establishedEvolutionAssessment (by rfl)
        (context.framework
          |>.tension_matter_and_gravity_yield_qualified_wall_string_assessment
            wallsFromPremises stringsFromPremises calculationFromPremises)
  exact
    certifyRoute context .evolutionAssessment evolutionRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (calculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have calculationClaim :=
    atomClaim context .scopeCalculation .scopeAssessmentCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateScope, .deriveScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateScope
        .scopeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveScope
        [.productionResult, .evolutionResult, .scopeCalculation]
        .scopeResult (by decide)
      intro premises
      have productionFromPremises := atomOfPremise context
        [.productionResult, .evolutionResult, .scopeCalculation]
          premises .productionResult .establishedProductionEstimates
            (by simp) (by rfl)
      have evolutionFromPremises := atomOfPremise context
        [.productionResult, .evolutionResult, .scopeCalculation]
          premises .evolutionResult .establishedEvolutionAssessment
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.productionResult, .evolutionResult, .scopeCalculation]
          premises .scopeCalculation .scopeAssessmentCalculation
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedScopeAssessment
        (by rfl)
        (context.framework
          |>.final_scope_retains_annihilation_string_and_pi_three_obligations
            productionFromPremises evolutionFromPremises
              calculationFromPremises)
  exact
    certifyRoute context .scopeAssessment scopeRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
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
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have setupFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .symmetrySetup .symmetryBreakingSetup
          (by simp) (by rfl)
    have protodomainsFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .protodomainResult .establishedProtodomainFormation
          (by simp) (by rfl)
    have wallsFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .wallResult .establishedWallFormation
          (by simp) (by rfl)
    have stringsFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .stringResult .establishedStringFormation
          (by simp) (by rfl)
    have monopolesFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .monopoleResult .establishedMonopoleFormation
          (by simp) (by rfl)
    have productionFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .productionResult .establishedProductionEstimates
          (by simp) (by rfl)
    have evolutionFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .evolutionResult .establishedEvolutionAssessment
          (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult]
        premises .scopeResult .establishedScopeAssessment
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_kibble_1976_result
          setupFromPremises protodomainsFromPremises wallsFromPremises
            stringsFromPremises monopolesFromPremises
              productionFromPremises evolutionFromPremises
                scopeFromPremises)
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.SymmetryBreakingSetup)
    (protodomainCalculation :
      context.framework.ProtodomainFormationCalculation)
    (wallSetup : context.framework.WallObstructionSetup)
    (wallCalculation : context.framework.WallTopologyCalculation)
    (stringSetup : context.framework.StringObstructionSetup)
    (stringCalculation : context.framework.StringTopologyCalculation)
    (monopoleSetup : context.framework.MonopoleObstructionSetup)
    (monopoleCalculation : context.framework.MonopoleTopologyCalculation)
    (productionAssumptions :
      context.framework.ProductionEstimateAssumptions)
    (productionCalculation :
      context.framework.ProductionEstimateCalculation)
    (evolutionCalculation :
      context.framework.EvolutionAssessmentCalculation)
    (scopeCalculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have symmetryCertificate :=
    symmetry_breaking_route_is_semantically_realized context setup
  have protodomainDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds protodomainRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact symmetryCertificate
  have protodomainCertificate :=
    protodomain_formation_route_is_semantically_realized
      context protodomainDependencies protodomainCalculation
  have wallDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds wallRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.protodomainFormation, .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact protodomainCertificate
    · exact symmetryCertificate
  have wallCertificate :=
    wall_formation_route_is_semantically_realized
      context wallDependencies wallSetup wallCalculation
  have stringDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stringRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.protodomainFormation, .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact protodomainCertificate
    · exact symmetryCertificate
  have stringCertificate :=
    string_formation_route_is_semantically_realized
      context stringDependencies stringSetup stringCalculation
  have monopoleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds monopoleRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.protodomainFormation, .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact protodomainCertificate
    · exact symmetryCertificate
  have monopoleCertificate :=
    monopole_formation_route_is_semantically_realized
      context monopoleDependencies monopoleSetup monopoleCalculation
  have productionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds productionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.stringFormation, .monopoleFormation, .protodomainFormation,
          .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact stringCertificate
    · exact monopoleCertificate
    · exact protodomainCertificate
    · exact symmetryCertificate
  have productionCertificate :=
    production_estimates_route_is_semantically_realized
      context productionDependencies productionAssumptions
        productionCalculation
  have evolutionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evolutionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.wallFormation, .stringFormation, .protodomainFormation,
          .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact wallCertificate
    · exact stringCertificate
    · exact protodomainCertificate
    · exact symmetryCertificate
  have evolutionCertificate :=
    evolution_assessment_route_is_semantically_realized
      context evolutionDependencies evolutionCalculation
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.productionEstimates, .evolutionAssessment, .stringFormation,
          .monopoleFormation, .wallFormation, .protodomainFormation,
          .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact productionCertificate
    · exact evolutionCertificate
    · exact stringCertificate
    · exact monopoleCertificate
    · exact wallCertificate
    · exact protodomainCertificate
    · exact symmetryCertificate
  have scopeCertificate :=
    scope_assessment_route_is_semantically_realized
      context scopeDependencies scopeCalculation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.scopeAssessment, .productionEstimates, .evolutionAssessment,
          .stringFormation, .monopoleFormation, .wallFormation,
          .protodomainFormation, .symmetryBreaking]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact scopeCertificate
    · exact productionCertificate
    · exact evolutionCertificate
    · exact stringCertificate
    · exact monopoleCertificate
    · exact wallCertificate
    · exact protodomainCertificate
    · exact symmetryCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.symmetryBreaking, .protodomainFormation, .wallFormation,
      .stringFormation, .monopoleFormation, .productionEstimates,
      .evolutionAssessment, .scopeAssessment, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact symmetryCertificate
  · exact protodomainCertificate
  · exact wallCertificate
  · exact stringCertificate
  · exact monopoleCertificate
  · exact productionCertificate
  · exact evolutionCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Kibble1976
