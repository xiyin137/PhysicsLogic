import PhysicsLogic.Papers.Nakano1956
import PhysicsLogic.Papers.Nakano1956.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Nakano 1956

Every source-map atom receives proposition-valued paper-local semantics, and
every declared route has a checked semantic realization from explicit
physical and calculation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nakano1956

open PhysicsLogic.Logic

structure SemanticContext (T : NakanoTypes) where
  framework : ConductivityFramework T

namespace SemanticContext

variable {T : NakanoTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .arbitraryFieldResponseSetup =>
      context.framework.ArbitraryFieldResponseSetup
  | .responseKernelCalculation =>
      context.framework.ResponseKernelCalculation
  | .equationsOneThroughFourFormula =>
      context.framework.EquationsOneThroughFourFormulaAt
  | .establishedCurrentResponse =>
      context.framework.EstablishedCurrentResponse
  | .staticConductivityCalculation =>
      context.framework.StaticConductivityCalculation
  | .equationFiveFormula =>
      context.framework.EquationFiveStaticConductivityFormulaAt
  | .establishedStaticConductivity =>
      context.framework.EstablishedStaticConductivity
  | .sharedLinearResponseTransport =>
      context.framework.toLinearResponseTransportContext
        |>.EstablishedLinearResponseTransportAt
          context.framework.linearResponseTransportModel
  | .relaxationApproximationSetup =>
      context.framework.RelaxationApproximationSetup
  | .relaxationApproximationCalculation =>
      context.framework.RelaxationApproximationCalculation
  | .establishedRelaxationApproximation =>
      context.framework.EstablishedRelaxationApproximation
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopedConductivityConclusion =>
      context.framework.ScopedConductivityConclusion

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

theorem arbitrary_time_response_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ArbitraryFieldResponseSetup)
    (calculation : context.framework.ResponseKernelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryTimeResponse := by
  have setupClaim := atomClaim context .responseSetup
    .arbitraryFieldResponseSetup (by rfl) setup
  have calculationClaim := atomClaim context .responseCalculation
    .responseKernelCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom responseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResponseSetup, .supplyResponseCalculation,
        .retainResponseFormula, .deriveResponseResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResponseSetup
        .responseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyResponseCalculation
        .responseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainResponseFormula
        [.responseSetup, .responseCalculation] .responseFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises .responseSetup
          .arbitraryFieldResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation]
          premises .responseCalculation .responseKernelCalculation
            (by simp) (by rfl)
      exact atomClaim context .responseFormula
        .equationsOneThroughFourFormula (by rfl)
        (context.framework
          |>.response_kernel_calculation_retains_equations_one_through_four
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveResponseResult
        [.responseSetup, .responseCalculation] .responseResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises .responseSetup
          .arbitraryFieldResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation]
          premises .responseCalculation .responseKernelCalculation
            (by simp) (by rfl)
      exact atomClaim context .responseResult .establishedCurrentResponse
        (by rfl)
        (context.framework
          |>.pulse_response_and_thermal_trace_establish_current_kernel
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds responseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .arbitraryTimeResponse responseRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem static_conductivity_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds staticRoute))
    (calculation : context.framework.StaticConductivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticConductivity := by
  have calculationClaim := atomClaim context .staticCalculation
    .staticConductivityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom staticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStaticCalculation, .retainStaticFormula,
        .deriveStaticResult, .realizeSharedTransport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStaticCalculation
        .staticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainStaticFormula
        [.responseResult, .staticCalculation] .staticFormula
          (by decide)
      intro premises
      have responseFromPremises := atomOfPremise context
        [.responseResult, .staticCalculation] premises .responseResult
          .establishedCurrentResponse (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseResult, .staticCalculation] premises .staticCalculation
          .staticConductivityCalculation (by simp) (by rfl)
      exact atomClaim context .staticFormula .equationFiveFormula
        (by rfl)
        (context.framework
          |>.static_conductivity_calculation_retains_equation_five
            responseFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveStaticResult
        [.responseResult, .staticCalculation] .staticResult
          (by decide)
      intro premises
      have responseFromPremises := atomOfPremise context
        [.responseResult, .staticCalculation] premises .responseResult
          .establishedCurrentResponse (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseResult, .staticCalculation] premises .staticCalculation
          .staticConductivityCalculation (by simp) (by rfl)
      exact atomClaim context .staticResult .establishedStaticConductivity
        (by rfl)
        (context.framework
          |>.kernel_integral_and_spectral_sum_establish_static_conductivity
            responseFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .realizeSharedTransport
        [.responseResult, .staticResult] .sharedTransport
          (by decide)
      intro premises
      have responseFromPremises := atomOfPremise context
        [.responseResult, .staticResult] premises .responseResult
          .establishedCurrentResponse (by simp) (by rfl)
      have staticFromPremises := atomOfPremise context
        [.responseResult, .staticResult] premises .staticResult
          .establishedStaticConductivity (by simp) (by rfl)
      exact atomClaim context .sharedTransport .sharedLinearResponseTransport
        (by rfl)
        (context.framework
          |>.established_response_and_conductivity_realize_shared_transport
            responseFromPremises staticFromPremises)
  exact certifyRoute context .staticConductivity staticRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem relaxation_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds approximationRoute))
    (decomposition :
      context.framework
        |>.HamiltonianDecomposesIntoIndependentPartAndInteractionAt
          context.framework.unperturbedHamiltonian
            context.framework.pairInteraction context.framework.selectedSystem)
    (independent :
      context.framework.subsystemMovesIndependentlyInUnperturbedPartAt
        context.framework.selectedSubsystem
          context.framework.unperturbedHamiltonian
            context.framework.selectedSystem)
    (pairwise :
      context.framework.interactionActsPairwiseBetweenSubsystemsAt
        context.framework.pairInteraction context.framework.selectedSystem)
    (calculation :
      context.framework.RelaxationApproximationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relaxationApproximation := by
  have setup : context.framework.RelaxationApproximationSetup :=
    ⟨decomposition, independent, pairwise⟩
  have setupClaim := atomClaim context .approximationSetup
    .relaxationApproximationSetup (by rfl) setup
  have calculationClaim := atomClaim context .approximationCalculation
    .relaxationApproximationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        approximationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApproximationSetup, .supplyApproximationCalculation,
        .deriveApproximationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApproximationSetup
        .approximationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyApproximationCalculation
        .approximationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveApproximationResult
        [.staticResult, .approximationSetup, .approximationCalculation]
          .approximationResult (by decide)
      intro premises
      have staticFromPremises := atomOfPremise context
        [.staticResult, .approximationSetup, .approximationCalculation]
          premises .staticResult .establishedStaticConductivity
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.staticResult, .approximationSetup, .approximationCalculation]
          premises .approximationSetup .relaxationApproximationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.staticResult, .approximationSetup, .approximationCalculation]
          premises .approximationCalculation
            .relaxationApproximationCalculation (by simp) (by rfl)
      exact atomClaim context .approximationResult
        .establishedRelaxationApproximation (by rfl)
        (context.framework
          |>.subsystem_decomposition_and_relaxation_ansatz_yield_approximation
            staticFromPremises setupFromPremises calculationFromPremises)
  exact certifyRoute context .relaxationApproximation approximationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim := atomClaim context .scopeAssessment .scopeAssessment
    (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveScopedConclusion
        [.staticResult, .approximationResult, .scopeAssessment]
          .scopedConclusion (by decide)
      intro premises
      have staticFromPremises := atomOfPremise context
        [.staticResult, .approximationResult, .scopeAssessment]
          premises .staticResult .establishedStaticConductivity
            (by simp) (by rfl)
      have approximationFromPremises := atomOfPremise context
        [.staticResult, .approximationResult, .scopeAssessment]
          premises .approximationResult .establishedRelaxationApproximation
            (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.staticResult, .approximationResult, .scopeAssessment]
          premises .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopedConclusion .scopedConductivityConclusion
        (by rfl)
        (context.framework
          |>.exact_formula_and_typical_case_approximation_retain_distinct_scope
            staticFromPremises approximationFromPremises scopeFromPremises)
  exact certifyRoute context .scope scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (responseSetup : context.framework.ArbitraryFieldResponseSetup)
    (responseCalculation : context.framework.ResponseKernelCalculation)
    (staticCalculation : context.framework.StaticConductivityCalculation)
    (decomposition :
      context.framework
        |>.HamiltonianDecomposesIntoIndependentPartAndInteractionAt
          context.framework.unperturbedHamiltonian
            context.framework.pairInteraction context.framework.selectedSystem)
    (independent :
      context.framework.subsystemMovesIndependentlyInUnperturbedPartAt
        context.framework.selectedSubsystem
          context.framework.unperturbedHamiltonian
            context.framework.selectedSystem)
    (pairwise :
      context.framework.interactionActsPairwiseBetweenSubsystemsAt
        context.framework.pairInteraction context.framework.selectedSystem)
    (approximationCalculation :
      context.framework.RelaxationApproximationCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have responseCertificate :=
    arbitrary_time_response_route_is_semantically_realized context
      responseSetup responseCalculation
  have staticDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds staticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.arbitraryTimeResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact responseCertificate
  have staticCertificate :=
    static_conductivity_route_is_semantically_realized context
      staticDependencies staticCalculation
  have approximationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds approximationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.staticConductivity, .arbitraryTimeResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact staticCertificate
    · exact responseCertificate
  have approximationCertificate :=
    relaxation_approximation_route_is_semantically_realized context
      approximationDependencies decomposition independent pairwise
        approximationCalculation
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.staticConductivity, .relaxationApproximation,
        .arbitraryTimeResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact staticCertificate
    · exact approximationCertificate
    · exact responseCertificate
  have scopeCertificate :=
    scope_route_is_semantically_realized context scopeDependencies
      scopeAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.arbitraryTimeResponse, .staticConductivity,
      .relaxationApproximation, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl
  · exact responseCertificate
  · exact staticCertificate
  · exact approximationCertificate
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (responseSetup : context.framework.ArbitraryFieldResponseSetup)
    (responseCalculation : context.framework.ResponseKernelCalculation)
    (staticCalculation : context.framework.StaticConductivityCalculation)
    (decomposition :
      context.framework
        |>.HamiltonianDecomposesIntoIndependentPartAndInteractionAt
          context.framework.unperturbedHamiltonian
            context.framework.pairInteraction context.framework.selectedSystem)
    (independent :
      context.framework.subsystemMovesIndependentlyInUnperturbedPartAt
        context.framework.selectedSubsystem
          context.framework.unperturbedHamiltonian
            context.framework.selectedSystem)
    (pairwise :
      context.framework.interactionActsPairwiseBetweenSubsystemsAt
        context.framework.pairInteraction context.framework.selectedSystem)
    (approximationCalculation :
      context.framework.RelaxationApproximationCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context responseSetup
    responseCalculation staticCalculation decomposition independent pairwise
      approximationCalculation scopeAssessment

end SemanticContext

end PhysicsLogic.Papers.Nakano1956
