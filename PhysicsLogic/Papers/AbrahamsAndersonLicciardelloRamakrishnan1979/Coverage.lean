import PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979
import PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for One-Parameter Localization Scaling (1979)

Every source-map atom is interpreted by paper-local proposition-valued
semantics. Source-facing setup, hypothesis, calculation, and scope contracts
are premise-free claims; every premise-bearing step reconstructs its
conclusion from the exact checked premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979

open PhysicsLogic.Logic

structure SemanticContext (T : ScalingTheoryTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : ScalingTheoryTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .finiteHypercubeSetup => context.framework.FiniteHypercubeSetup
  | .boundarySensitivityCalculation =>
      context.framework.BoundarySensitivityCalculation
  | .equationThreeThoulessNumberFormula =>
      context.framework.EquationThreeThoulessNumberFormulaAt
  | .establishedFiniteScaleConductanceIdentification =>
      context.framework.EstablishedFiniteScaleConductanceIdentification
  | .oneParameterScalingLocalSetup =>
      context.framework.OneParameterScalingLocalSetup
  | .oneParameterScalingSetup =>
      context.framework.OneParameterScalingSetup
  | .oneParameterCompositionHypothesis =>
      context.framework.OneParameterCompositionHypothesis
  | .equationsFourAndFiveScalingFlowFormula =>
      context.framework.EquationsFourAndFiveScalingFlowFormulaAt
  | .establishedOneParameterFlow =>
      context.framework.EstablishedOneParameterFlow
  | .asymptoticCalculation => context.framework.AsymptoticCalculation
  | .equationsSixThroughNineAsymptoticFormula =>
      context.framework.EquationsSixThroughNineAsymptoticFormulaAt
  | .establishedLocalizedAndDiffusiveAsymptotics =>
      context.framework.EstablishedLocalizedAndDiffusiveAsymptotics
  | .flowRegularityLocalAssumptions =>
      context.framework.FlowRegularityLocalAssumptions
  | .flowRegularityAssumptions =>
      context.framework.FlowRegularityAssumptions
  | .flowTopologyCalculation =>
      context.framework.FlowTopologyCalculation
  | .establishedRegularFlowTopology =>
      context.framework.EstablishedRegularFlowTopology
  | .threeDimensionalCriticalCalculation =>
      context.framework.ThreeDimensionalCriticalCalculation
  | .establishedThreeDimensionalCriticality =>
      context.framework.EstablishedThreeDimensionalCriticality
  | .twoDimensionalFlowCalculation =>
      context.framework.TwoDimensionalFlowCalculation
  | .twoDimensionalContinuumInputs => context.framework.TwoDimensionalContinuumInputsAt
  | .establishedTwoDimensionalNoTrueMetal =>
      context.framework.EstablishedTwoDimensionalNoTrueMetal
  | .crossoverCalculation => context.framework.CrossoverCalculation
  | .equationsFifteenAndSixteenCrossoverFormula =>
      context.framework.EquationsFifteenAndSixteenCrossoverFormulaAt
  | .establishedLogarithmicToExponentialCrossover =>
      context.framework.EstablishedLogarithmicToExponentialCrossover
  | .scopeAssessmentSetup => context.framework.ScopeAssessmentSetup
  | .scopeAssessment => context.framework.ScopeAssessment
  | .establishedQualifiedScope =>
      context.framework.EstablishedQualifiedScope
  | .distinctDimensionalSectors =>
      context.framework.DistinctDimensionalSectors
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

theorem identification_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FiniteHypercubeSetup)
    (calculation : context.framework.BoundarySensitivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteScaleConductanceIdentification := by
  have stepsSound :
      argument.StepsSound context.interpretAtom identificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectFiniteHypercube, .calculateBoundarySensitivity,
        .retainEquationThreeFormula, .deriveConductanceIdentification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .selectFiniteHypercube
        .finiteSetup (by decide)
        (atomClaim context .finiteSetup .finiteHypercubeSetup
          (by rfl) setup)
    · exact certifyPremiseFreeStep context .calculateBoundarySensitivity
        .boundaryCalculation (by decide)
        (atomClaim context .boundaryCalculation
          .boundarySensitivityCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .retainEquationThreeFormula
        [.finiteSetup, .boundaryCalculation] .thoulessNumberFormula
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.finiteSetup, .boundaryCalculation] premises .finiteSetup
          .finiteHypercubeSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.finiteSetup, .boundaryCalculation] premises .boundaryCalculation
          .boundarySensitivityCalculation (by simp) (by rfl)
      exact atomClaim context .thoulessNumberFormula
        .equationThreeThoulessNumberFormula (by rfl)
        (context.framework
          |>.boundary_sensitivity_retains_equation_three_formula
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .deriveConductanceIdentification
        [.finiteSetup, .boundaryCalculation] .conductanceIdentification
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.finiteSetup, .boundaryCalculation] premises .finiteSetup
          .finiteHypercubeSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.finiteSetup, .boundaryCalculation] premises .boundaryCalculation
          .boundarySensitivityCalculation (by simp) (by rfl)
      exact atomClaim context .conductanceIdentification
        .establishedFiniteScaleConductanceIdentification (by rfl)
        (context.framework
          |>.boundary_sensitivity_establishes_qualified_conductance_identification
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds identificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .finiteScaleConductanceIdentification
    identificationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem flow_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (localSetup : context.framework.OneParameterScalingLocalSetup)
    (hypothesis : context.framework.OneParameterCompositionHypothesis) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParameterFlow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom flowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScalingLocalSetup, .assembleScalingSetup,
        .stateOneParameterComposition, .retainEquationsFourAndFiveFormula,
        .deriveOneParameterFlow]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScalingLocalSetup
        .scalingLocalSetup (by decide)
        (atomClaim context .scalingLocalSetup
          .oneParameterScalingLocalSetup (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleScalingSetup
        [.conductanceIdentification, .scalingLocalSetup] .scalingSetup
          (by decide)
      intro premises
      have identification := atomOfPremise context
        [.conductanceIdentification, .scalingLocalSetup] premises
          .conductanceIdentification
            .establishedFiniteScaleConductanceIdentification
              (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.conductanceIdentification, .scalingLocalSetup] premises
          .scalingLocalSetup .oneParameterScalingLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .scalingSetup .oneParameterScalingSetup
        (by rfl)
        (context.framework
          |>.finite_scale_identification_and_local_scaling_regime_establish_setup
            identification selectedLocalSetup)
    · exact certifyPremiseFreeStep context .stateOneParameterComposition
        .compositionHypothesis (by decide)
        (atomClaim context .compositionHypothesis
          .oneParameterCompositionHypothesis (by rfl) hypothesis)
    · apply certifyPremiseAwareStep context
        .retainEquationsFourAndFiveFormula
        [.scalingSetup, .compositionHypothesis] .scalingFlowFormula
          (by decide)
      intro premises
      have setup := atomOfPremise context
        [.scalingSetup, .compositionHypothesis] premises .scalingSetup
          .oneParameterScalingSetup (by simp) (by rfl)
      have selectedHypothesis := atomOfPremise context
        [.scalingSetup, .compositionHypothesis] premises
          .compositionHypothesis .oneParameterCompositionHypothesis
            (by simp) (by rfl)
      exact atomClaim context .scalingFlowFormula
        .equationsFourAndFiveScalingFlowFormula (by rfl)
        (context.framework
          |>.one_parameter_composition_retains_equations_four_and_five_formula
            setup selectedHypothesis)
    · apply certifyPremiseAwareStep context .deriveOneParameterFlow
        [.scalingSetup, .compositionHypothesis] .oneParameterFlow
          (by decide)
      intro premises
      have setup := atomOfPremise context
        [.scalingSetup, .compositionHypothesis] premises .scalingSetup
          .oneParameterScalingSetup (by simp) (by rfl)
      have selectedHypothesis := atomOfPremise context
        [.scalingSetup, .compositionHypothesis] premises
          .compositionHypothesis .oneParameterCompositionHypothesis
            (by simp) (by rfl)
      exact atomClaim context .oneParameterFlow
        .establishedOneParameterFlow (by rfl)
        (context.framework
          |>.block_composition_establishes_one_parameter_flow
            setup selectedHypothesis)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flowRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact identificationCertificate
  exact certifyRoute context .oneParameterFlow flowRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem asymptotic_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (calculation : context.framework.AsymptoticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localizedAndDiffusiveAsymptotics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom asymptoticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateAsymptotics, .retainEquationsSixThroughNineFormula,
        .deriveAsymptoticLimits]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateAsymptotics
        .asymptoticCalculation (by decide)
        (atomClaim context .asymptoticCalculation .asymptoticCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .retainEquationsSixThroughNineFormula
        [.oneParameterFlow, .asymptoticCalculation] .asymptoticFormula
          (by decide)
      intro premises
      have flow := atomOfPremise context
        [.oneParameterFlow, .asymptoticCalculation] premises
          .oneParameterFlow .establishedOneParameterFlow
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.oneParameterFlow, .asymptoticCalculation] premises
          .asymptoticCalculation .asymptoticCalculation
            (by simp) (by rfl)
      exact atomClaim context .asymptoticFormula
        .equationsSixThroughNineAsymptoticFormula (by rfl)
        (context.framework
          |>.physical_asymptotics_retain_equations_six_through_nine_formula
            flow selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveAsymptoticLimits
        [.oneParameterFlow, .asymptoticCalculation] .asymptoticResult
          (by decide)
      intro premises
      have flow := atomOfPremise context
        [.oneParameterFlow, .asymptoticCalculation] premises
          .oneParameterFlow .establishedOneParameterFlow
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.oneParameterFlow, .asymptoticCalculation] premises
          .asymptoticCalculation .asymptoticCalculation
            (by simp) (by rfl)
      exact atomClaim context .asymptoticResult
        .establishedLocalizedAndDiffusiveAsymptotics (by rfl)
        (context.framework
          |>.physical_asymptotics_establish_localized_and_diffusive_limits
            flow selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds asymptoticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.oneParameterFlow, .finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact flowCertificate
    · exact identificationCertificate
  exact certifyRoute context .localizedAndDiffusiveAsymptotics
    asymptoticRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem topology_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (localAssumptions : context.framework.FlowRegularityLocalAssumptions)
    (calculation : context.framework.FlowTopologyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularFlowTopology := by
  have stepsSound :
      argument.StepsSound context.interpretAtom topologyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRegularityLocalAssumptions, .assembleRegularityAssumptions,
        .calculateFlowTopology, .deriveRegularFlowTopology]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateRegularityLocalAssumptions .regularityLocalAssumptions
          (by decide)
        (atomClaim context .regularityLocalAssumptions
          .flowRegularityLocalAssumptions (by rfl) localAssumptions)
    · apply certifyPremiseAwareStep context
        .assembleRegularityAssumptions
        [.asymptoticResult, .regularityLocalAssumptions]
          .regularityAssumptions (by decide)
      intro premises
      have asymptotics := atomOfPremise context
        [.asymptoticResult, .regularityLocalAssumptions] premises
          .asymptoticResult
            .establishedLocalizedAndDiffusiveAsymptotics
              (by simp) (by rfl)
      have selectedLocalAssumptions := atomOfPremise context
        [.asymptoticResult, .regularityLocalAssumptions] premises
          .regularityLocalAssumptions .flowRegularityLocalAssumptions
            (by simp) (by rfl)
      exact atomClaim context .regularityAssumptions
        .flowRegularityAssumptions (by rfl)
        (context.framework
          |>.asymptotic_limits_and_local_regularity_establish_flow_regularity
            asymptotics selectedLocalAssumptions)
    · exact certifyPremiseFreeStep context .calculateFlowTopology
        .topologyCalculation (by decide)
        (atomClaim context .topologyCalculation .flowTopologyCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveRegularFlowTopology
        [.regularityAssumptions, .topologyCalculation] .topologyResult
          (by decide)
      intro premises
      have assumptions := atomOfPremise context
        [.regularityAssumptions, .topologyCalculation] premises
          .regularityAssumptions .flowRegularityAssumptions
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.regularityAssumptions, .topologyCalculation] premises
          .topologyCalculation .flowTopologyCalculation
            (by simp) (by rfl)
      exact atomClaim context .topologyResult
        .establishedRegularFlowTopology (by rfl)
        (context.framework
          |>.continuity_and_monotonicity_establish_regular_flow_topology
            assumptions selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds topologyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.localizedAndDiffusiveAsymptotics, .oneParameterFlow,
        .finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact asymptoticCertificate
    · exact flowCertificate
    · exact identificationCertificate
  exact certifyRoute context .regularFlowTopology topologyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem three_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularFlowTopology)
    (calculation : context.framework.ThreeDimensionalCriticalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalCriticality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        threeDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateThreeDimensionalCriticality,
        .deriveThreeDimensionalCriticality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateThreeDimensionalCriticality
          .threeDimensionalCalculation (by decide)
        (atomClaim context .threeDimensionalCalculation
          .threeDimensionalCriticalCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .deriveThreeDimensionalCriticality
        [.topologyResult, .threeDimensionalCalculation]
          .threeDimensionalResult (by decide)
      intro premises
      have topology := atomOfPremise context
        [.topologyResult, .threeDimensionalCalculation] premises
          .topologyResult .establishedRegularFlowTopology
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.topologyResult, .threeDimensionalCalculation] premises
          .threeDimensionalCalculation
            .threeDimensionalCriticalCalculation (by simp) (by rfl)
      exact atomClaim context .threeDimensionalResult
        .establishedThreeDimensionalCriticality (by rfl)
        (context.framework
          |>.regular_flow_establishes_three_dimensional_unstable_fixed_point
            topology selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds threeDimensionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.regularFlowTopology, .localizedAndDiffusiveAsymptotics,
        .oneParameterFlow, .finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact topologyCertificate
    · exact asymptoticCertificate
    · exact flowCertificate
    · exact identificationCertificate
  exact certifyRoute context .threeDimensionalCriticality
    threeDimensionalRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem two_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularFlowTopology)
    (calculation : context.framework.TwoDimensionalFlowCalculation)
    (continuum : context.framework.TwoDimensionalContinuumInputsAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoDimensionalNoTrueMetal := by
  have stepsSound :
      argument.StepsSound context.interpretAtom twoDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .deriveTwoDimensionalNoMetal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateTwoDimensionalFlow
        .twoDimensionalCalculation (by decide)
        (atomClaim context .twoDimensionalCalculation
          .twoDimensionalFlowCalculation (by rfl) calculation)
    · exact certifyPremiseFreeStep context .stateTwoDimensionalContinuation
        .twoDimensionalContinuation (by decide)
        (atomClaim context .twoDimensionalContinuation .twoDimensionalContinuumInputs (by rfl) continuum)
    · apply certifyPremiseAwareStep context .deriveTwoDimensionalNoMetal
        [.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation]
          .twoDimensionalResult (by decide)
      intro premises
      have topology := atomOfPremise context
        [.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation] premises
          .topologyResult .establishedRegularFlowTopology
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation] premises
          .twoDimensionalCalculation .twoDimensionalFlowCalculation
            (by simp) (by rfl)
      have selectedContinuation := atomOfPremise context
        [.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation] premises
          .twoDimensionalContinuation .twoDimensionalContinuumInputs (by simp) (by rfl)
      exact atomClaim context .twoDimensionalResult
        .establishedTwoDimensionalNoTrueMetal (by rfl)
        (context.framework
          |>.negative_two_dimensional_flow_establishes_no_true_metal
            topology selectedCalculation selectedContinuation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoDimensionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.regularFlowTopology, .localizedAndDiffusiveAsymptotics,
        .oneParameterFlow, .finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact topologyCertificate
    · exact asymptoticCertificate
    · exact flowCertificate
    · exact identificationCertificate
  exact certifyRoute context .twoDimensionalNoTrueMetal
    twoDimensionalRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem crossover_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularFlowTopology)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoDimensionalNoTrueMetal)
    (calculation : context.framework.CrossoverCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .logarithmicToExponentialCrossover := by
  have stepsSound :
      argument.StepsSound context.interpretAtom crossoverRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateCrossover, .retainEquationsFifteenAndSixteenFormula,
        .deriveCrossover]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateCrossover
        .crossoverCalculation (by decide)
        (atomClaim context .crossoverCalculation .crossoverCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .retainEquationsFifteenAndSixteenFormula
        [.twoDimensionalResult, .crossoverCalculation] .crossoverFormula
          (by decide)
      intro premises
      have noMetal := atomOfPremise context
        [.twoDimensionalResult, .crossoverCalculation] premises
          .twoDimensionalResult .establishedTwoDimensionalNoTrueMetal
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.twoDimensionalResult, .crossoverCalculation] premises
          .crossoverCalculation .crossoverCalculation
            (by simp) (by rfl)
      exact atomClaim context .crossoverFormula
        .equationsFifteenAndSixteenCrossoverFormula (by rfl)
        (context.framework
          |>.crossover_calculation_retains_equations_fifteen_and_sixteen_formula
            noMetal selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveCrossover
        [.twoDimensionalResult, .crossoverCalculation] .crossoverResult
          (by decide)
      intro premises
      have noMetal := atomOfPremise context
        [.twoDimensionalResult, .crossoverCalculation] premises
          .twoDimensionalResult .establishedTwoDimensionalNoTrueMetal
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.twoDimensionalResult, .crossoverCalculation] premises
          .crossoverCalculation .crossoverCalculation
            (by simp) (by rfl)
      exact atomClaim context .crossoverResult
        .establishedLogarithmicToExponentialCrossover (by rfl)
        (context.framework
          |>.flow_integration_establishes_logarithmic_to_exponential_crossover
            noMetal selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds crossoverRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.twoDimensionalNoTrueMetal, .regularFlowTopology,
        .localizedAndDiffusiveAsymptotics, .oneParameterFlow,
        .finiteScaleConductanceIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact twoDimensionalCertificate
    · exact topologyCertificate
    · exact asymptoticCertificate
    · exact flowCertificate
    · exact identificationCertificate
  exact certifyRoute context .logarithmicToExponentialCrossover
    crossoverRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularFlowTopology)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoDimensionalNoTrueMetal)
    (crossoverCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .logarithmicToExponentialCrossover)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleScopeSetup, .supplyScopeAssessment, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .assembleScopeSetup
        [.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult] .scopeSetup
          (by decide)
      intro premises
      have identification := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult] premises
          .conductanceIdentification
            .establishedFiniteScaleConductanceIdentification
              (by simp) (by rfl)
      have flow := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult] premises
          .oneParameterFlow .establishedOneParameterFlow
            (by simp) (by rfl)
      have twoDimensional := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult] premises
          .twoDimensionalResult .establishedTwoDimensionalNoTrueMetal
            (by simp) (by rfl)
      have crossover := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult] premises
          .crossoverResult
            .establishedLogarithmicToExponentialCrossover
              (by simp) (by rfl)
      exact atomClaim context .scopeSetup .scopeAssessmentSetup
        (by rfl)
        (context.framework
          |>.predecessor_results_establish_scope_assessment_setup
            identification flow twoDimensional crossover)
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeCalculation (by decide)
        (atomClaim context .scopeCalculation .scopeAssessment
          (by rfl) assessment)
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.scopeSetup, .scopeCalculation] .scopeResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.scopeSetup, .scopeCalculation] premises .scopeSetup
          .scopeAssessmentSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.scopeSetup, .scopeCalculation] premises .scopeCalculation
          .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedQualifiedScope
        (by rfl)
        (context.framework
          |>.unresolved_equivalence_and_mean_free_path_limit_the_conclusion
            setup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteScaleConductanceIdentification, .oneParameterFlow,
        .twoDimensionalNoTrueMetal,
        .logarithmicToExponentialCrossover, .regularFlowTopology,
        .localizedAndDiffusiveAsymptotics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact identificationCertificate
    · exact flowCertificate
    · exact twoDimensionalCertificate
    · exact crossoverCertificate
    · exact topologyCertificate
    · exact asymptoticCertificate
  exact certifyRoute context .qualifiedScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_route_is_semantically_realized
    (context : SemanticContext T)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteScaleConductanceIdentification)
    (flowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFlow)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularFlowTopology)
    (threeDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .threeDimensionalCriticality)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoDimensionalNoTrueMetal)
    (crossoverCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .logarithmicToExponentialCrossover)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope)
    (distinct : context.framework.DistinctDimensionalSectors) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectDistinctDimensionalSectors, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .selectDistinctDimensionalSectors .distinctSectors (by decide)
        (atomClaim context .distinctSectors .distinctDimensionalSectors
          (by rfl) distinct)
    · apply certifyPremiseAwareStep context .assembleCompleteResult
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
          .completeResult (by decide)
      intro premises
      have identification := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .conductanceIdentification
          .establishedFiniteScaleConductanceIdentification
            (by simp) (by rfl)
      have flow := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .oneParameterFlow .establishedOneParameterFlow
          (by simp) (by rfl)
      have asymptotics := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .asymptoticResult
          .establishedLocalizedAndDiffusiveAsymptotics
            (by simp) (by rfl)
      have topology := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .topologyResult .establishedRegularFlowTopology
          (by simp) (by rfl)
      have threeDimensional := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .threeDimensionalResult
          .establishedThreeDimensionalCriticality
            (by simp) (by rfl)
      have twoDimensional := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .twoDimensionalResult
          .establishedTwoDimensionalNoTrueMetal
            (by simp) (by rfl)
      have crossover := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .crossoverResult
          .establishedLogarithmicToExponentialCrossover
            (by simp) (by rfl)
      have scope := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .scopeResult .establishedQualifiedScope
          (by simp) (by rfl)
      have selectedDistinct := atomOfPremise context
        [.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors]
        premises .distinctSectors .distinctDimensionalSectors
          (by simp) (by rfl)
      exact atomClaim context .completeResult .completeScopedResult
        (by rfl)
        (context.framework
          |>.all_routes_establish_complete_scoped_result
            identification flow asymptotics topology threeDimensional
              twoDimensional crossover scope selectedDistinct)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteScaleConductanceIdentification, .oneParameterFlow,
        .localizedAndDiffusiveAsymptotics, .regularFlowTopology,
        .threeDimensionalCriticality, .twoDimensionalNoTrueMetal,
        .logarithmicToExponentialCrossover, .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact identificationCertificate
    · exact flowCertificate
    · exact asymptoticCertificate
    · exact topologyCertificate
    · exact threeDimensionalCertificate
    · exact twoDimensionalCertificate
    · exact crossoverCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/--
The source-facing inputs expose the literal equation-(3)-(5) formula bundle;
the route does not collapse those equations into a named scaling-flow output.
-/
theorem source_inputs_expose_equations_three_through_five
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteHypercubeSetup)
    (boundaryCalculation : context.framework.BoundarySensitivityCalculation)
    (scalingLocalSetup : context.framework.OneParameterScalingLocalSetup)
    (compositionHypothesis :
      context.framework.OneParameterCompositionHypothesis) :
    context.interpretAtom .equationThreeThoulessNumberFormula ∧
      context.interpretAtom .equationsFourAndFiveScalingFlowFormula := by
  have identification :=
    context.framework
      |>.boundary_sensitivity_establishes_qualified_conductance_identification
        finiteSetup boundaryCalculation
  have scalingSetup :=
    context.framework
      |>.finite_scale_identification_and_local_scaling_regime_establish_setup
        identification scalingLocalSetup
  exact
    ⟨context.framework
        |>.boundary_sensitivity_retains_equation_three_formula
          finiteSetup boundaryCalculation,
      context.framework
        |>.one_parameter_composition_retains_equations_four_and_five_formula
          scalingSetup compositionHypothesis⟩

/--
The source-facing asymptotic calculation exposes equations (6)-(9) as literal
limit and remainder formulas rather than only returning a named beta limit.
-/
theorem asymptotic_source_inputs_expose_equations_six_through_nine
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteHypercubeSetup)
    (boundaryCalculation : context.framework.BoundarySensitivityCalculation)
    (scalingLocalSetup : context.framework.OneParameterScalingLocalSetup)
    (compositionHypothesis :
      context.framework.OneParameterCompositionHypothesis)
    (asymptoticCalculation : context.framework.AsymptoticCalculation) :
    context.interpretAtom .equationsSixThroughNineAsymptoticFormula := by
  have identification :=
    context.framework
      |>.boundary_sensitivity_establishes_qualified_conductance_identification
        finiteSetup boundaryCalculation
  have scalingSetup :=
    context.framework
      |>.finite_scale_identification_and_local_scaling_regime_establish_setup
        identification scalingLocalSetup
  have flow :=
    context.framework
      |>.block_composition_establishes_one_parameter_flow
        scalingSetup compositionHypothesis
  exact
    context.framework
      |>.physical_asymptotics_retain_equations_six_through_nine_formula
        flow asymptoticCalculation

/--
The two-dimensional source inputs expose equations (15)-(16) as a controlled
crossover formula rather than only returning a named crossover result.
-/
theorem crossover_source_inputs_expose_equations_fifteen_and_sixteen
    (context : SemanticContext T)
    (topology : context.framework.EstablishedRegularFlowTopology)
    (twoDimensionalCalculation :
      context.framework.TwoDimensionalFlowCalculation)
    (continuum : context.framework.TwoDimensionalContinuumInputsAt)
    (crossoverCalculation : context.framework.CrossoverCalculation) :
    context.interpretAtom .equationsFifteenAndSixteenCrossoverFormula := by
  have noMetal :=
    context.framework
      |>.negative_two_dimensional_flow_establishes_no_true_metal
        topology twoDimensionalCalculation continuum
  exact
    context.framework
      |>.crossover_calculation_retains_equations_fifteen_and_sixteen_formula
        noMetal crossoverCalculation

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteHypercubeSetup)
    (boundaryCalculation : context.framework.BoundarySensitivityCalculation)
    (scalingLocalSetup : context.framework.OneParameterScalingLocalSetup)
    (compositionHypothesis :
      context.framework.OneParameterCompositionHypothesis)
    (asymptoticCalculation : context.framework.AsymptoticCalculation)
    (regularityLocalAssumptions :
      context.framework.FlowRegularityLocalAssumptions)
    (topologyCalculation : context.framework.FlowTopologyCalculation)
    (threeDimensionalCalculation :
      context.framework.ThreeDimensionalCriticalCalculation)
    (twoDimensionalCalculation :
      context.framework.TwoDimensionalFlowCalculation)
    (continuum : context.framework.TwoDimensionalContinuumInputsAt)
    (crossoverCalculation : context.framework.CrossoverCalculation)
    (scopeAssessment : context.framework.ScopeAssessment)
    (distinct : context.framework.DistinctDimensionalSectors) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have identificationCertificate :=
    identification_route_is_semantically_realized
      context finiteSetup boundaryCalculation
  have flowCertificate :=
    flow_route_is_semantically_realized
      context identificationCertificate scalingLocalSetup
        compositionHypothesis
  have asymptoticCertificate :=
    asymptotic_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCalculation
  have topologyCertificate :=
    topology_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate regularityLocalAssumptions
          topologyCalculation
  have threeDimensionalCertificate :=
    three_dimensional_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate topologyCertificate
          threeDimensionalCalculation
  have twoDimensionalCertificate :=
    two_dimensional_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate topologyCertificate
          twoDimensionalCalculation continuum
  have crossoverCertificate :=
    crossover_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate topologyCertificate
          twoDimensionalCertificate crossoverCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate topologyCertificate
          twoDimensionalCertificate crossoverCertificate scopeAssessment
  have completeCertificate :=
    complete_route_is_semantically_realized
      context identificationCertificate flowCertificate
        asymptoticCertificate topologyCertificate
          threeDimensionalCertificate twoDimensionalCertificate
            crossoverCertificate scopeCertificate distinct
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.finiteScaleConductanceIdentification, .oneParameterFlow,
      .localizedAndDiffusiveAsymptotics, .regularFlowTopology,
      .threeDimensionalCriticality, .twoDimensionalNoTrueMetal,
      .logarithmicToExponentialCrossover, .qualifiedScope,
      .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact identificationCertificate
  · exact flowCertificate
  · exact asymptoticCertificate
  · exact topologyCertificate
  · exact threeDimensionalCertificate
  · exact twoDimensionalCertificate
  · exact crossoverCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979
