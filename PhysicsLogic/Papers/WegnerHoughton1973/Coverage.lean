import PhysicsLogic.Papers.WegnerHoughton1973
import PhysicsLogic.Papers.WegnerHoughton1973.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Wegner-Houghton 1973

Every source-map atom is interpreted by the paper-local renormalization-group
semantics.  The route certificates keep the exact infinitesimal generator,
fixed-point interpretation, invariant projection, two independent checks, and
the qualified finite-step expectation logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WegnerHoughton1973

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : WegnerHoughtonTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : WegnerHoughtonTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .infinitesimalRenormalizationSetup =>
      context.framework.InfinitesimalRenormalizationSetup
  | .infinitesimalShellCalculation =>
      context.framework.InfinitesimalShellCalculation
  | .exactGeneratorFormula =>
      context.framework.EquationTwentyFormulaAt
  | .exactRenormalizationGenerator =>
      context.framework.EstablishedExactRenormalizationGenerator
  | .fixedPointSetup =>
      context.framework.stationaryUnderFlowAt
        context.framework.interactingFixedPoint
          context.framework.exactGeneratorEquation
            context.framework.baseRegime
  | .magneticScalingCalculation =>
      context.framework.magneticFieldScalingCalculatedAt
          context.framework.interactingFixedPoint
            context.framework.anomalousExponent
              context.framework.baseRegime ∧
        (context.framework.stationaryUnderFlowAt
            context.framework.interactingFixedPoint
              context.framework.exactGeneratorEquation
                context.framework.baseRegime →
          context.framework.nonlinearFixedPointEquationHoldsAt
            context.framework.interactingFixedPoint
              context.framework.exactGeneratorEquation
                context.framework.baseRegime) ∧
        (context.framework.magneticFieldScalingCalculatedAt
            context.framework.interactingFixedPoint
              context.framework.anomalousExponent
                context.framework.baseRegime →
          context.framework.fieldRescalingCoefficientIdentifiedWithAt
            context.framework.anomalousExponent
              context.framework.baseRegime)
  | .fixedPointAndAnomalousExponent =>
      context.framework.EstablishedFixedPointAndAnomalousExponent
  | .nVectorProjectionSetup =>
      context.framework.NVectorProjectionSetup
  | .nVectorProjectionCalculation =>
      context.framework.NVectorProjectionCalculation
  | .exactNVectorProjection =>
      context.framework.EstablishedExactNVectorProjection
  | .epsilonExpansionSetup =>
      context.framework.EpsilonExpansionSetup
  | .epsilonExpansionCalculation =>
      context.framework.EpsilonExpansionCalculation
  | .epsilonExpansionResults =>
      context.framework.EstablishedEpsilonExpansionResults
  | .epsilonCoefficientFormulaPackage =>
      context.framework.EpsilonExpansionFormulaAt
  | .largeNSetup =>
      context.framework.LargeNSetup
  | .largeNFixedPointCalculation =>
      context.framework.LargeNFixedPointCalculation
  | .largeNResults =>
      context.framework.EstablishedLargeNResults
  | .finiteIntegrationExpectation =>
      context.framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        context.framework.exactGeneratorEquation context.framework.baseRegime
  | .finiteRecursionNotDerived =>
      ¬context.framework.finiteCutoffRecursionsDerivedInPaperAt
        context.framework.exactGeneratorEquation context.framework.baseRegime
  | .finiteStepScope =>
      context.framework.FiniteStepScope
  | .completeScopedResult =>
      context.framework.CompletePaperResult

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

theorem exact_generator_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.InfinitesimalRenormalizationSetup)
    (calculation : context.framework.InfinitesimalShellCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactGenerator := by
  have setupClaim :=
    atomClaim context .exactSetup .infinitesimalRenormalizationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .exactCalculation .infinitesimalShellCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom exactRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExactSetup, .supplyExactCalculation,
        .retainEquationTwentyFormula, .deriveExactGenerator]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExactSetup
        .exactSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyExactCalculation
        .exactCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainEquationTwentyFormula
        [.exactSetup, .exactCalculation] .exactFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.exactSetup, .exactCalculation]
          premises .exactSetup .infinitesimalRenormalizationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.exactSetup, .exactCalculation]
          premises .exactCalculation .infinitesimalShellCalculation
            (by simp) (by rfl)
      exact atomClaim context .exactFormula .exactGeneratorFormula (by rfl)
        (context.framework
          |>.infinitesimal_shell_calculation_retains_equation_twenty_formula
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveExactGenerator
        [.exactSetup, .exactCalculation] .exactGenerator
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.exactSetup, .exactCalculation]
          premises .exactSetup .infinitesimalRenormalizationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.exactSetup, .exactCalculation]
          premises .exactCalculation .infinitesimalShellCalculation
            (by simp) (by rfl)
      exact atomClaim context .exactGenerator
        .exactRenormalizationGenerator (by rfl)
          (context.framework
            |>.shell_elimination_and_rescaling_establish_exact_rg_generator
              ⟨setupFromPremises, calculationFromPremises⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .exactGenerator exactRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/--
The exact-route premises expose the source-mapped equation-(2.20) claim as a
separate semantic endpoint. This is stronger than merely certifying a named
exact-generator token.
-/
theorem exact_generator_route_exposes_equation_twenty_formula
    (context : SemanticContext T)
    (setup : context.framework.InfinitesimalRenormalizationSetup)
    (calculation : context.framework.InfinitesimalShellCalculation) :
    context.interpretAtom .exactGeneratorFormula :=
  context.framework
    |>.infinitesimal_shell_calculation_retains_equation_twenty_formula
      setup calculation

theorem fixed_point_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (setup : context.interpretAtom .fixedPointSetup)
    (calculation : context.interpretAtom .magneticScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fixedPointInterpretation := by
  have setupClaim :=
    atomClaim context .fixedSetup .fixedPointSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .fixedCalculation .magneticScalingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fixedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFixedSetup, .supplyFixedCalculation, .deriveFixedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFixedSetup
        .fixedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFixedCalculation
        .fixedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFixedResult
        [.exactGenerator, .fixedSetup, .fixedCalculation]
        .fixedResult (by decide)
      intro premises
      have exactFromPremises :=
        atomOfPremise context
          [.exactGenerator, .fixedSetup, .fixedCalculation]
          premises .exactGenerator .exactRenormalizationGenerator
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.exactGenerator, .fixedSetup, .fixedCalculation]
          premises .fixedSetup .fixedPointSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.exactGenerator, .fixedSetup, .fixedCalculation]
          premises .fixedCalculation .magneticScalingCalculation
            (by simp) (by rfl)
      exact atomClaim context .fixedResult
        .fixedPointAndAnomalousExponent (by rfl)
          (context.framework
            |>.stationarity_and_magnetic_scaling_establish_fixed_point_interpretation
              ⟨exactFromPremises, setupFromPremises,
                calculationFromPremises.2.1, calculationFromPremises.1,
                calculationFromPremises.2.2⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fixedRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  exact
    certifyRoute context .fixedPointInterpretation fixedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem exact_n_vector_projection_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (setup : context.framework.NVectorProjectionSetup)
    (calculation : context.framework.NVectorProjectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactNVectorProjection := by
  have setupClaim :=
    atomClaim context .projectionSetup .nVectorProjectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .projectionCalculation .nVectorProjectionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom projectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProjectionSetup, .supplyProjectionCalculation,
        .deriveProjectionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProjectionSetup
        .projectionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyProjectionCalculation
        .projectionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveProjectionResult
        [.exactGenerator, .projectionSetup, .projectionCalculation]
        .projectionResult (by decide)
      intro premises
      have exactFromPremises :=
        atomOfPremise context
          [.exactGenerator, .projectionSetup, .projectionCalculation]
          premises .exactGenerator .exactRenormalizationGenerator
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.exactGenerator, .projectionSetup, .projectionCalculation]
          premises .projectionSetup .nVectorProjectionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.exactGenerator, .projectionSetup, .projectionCalculation]
          premises .projectionCalculation .nVectorProjectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .projectionResult .exactNVectorProjection
        (by rfl)
          (context.framework
            |>.invariant_n_vector_reduction_establishes_exact_projected_flow
              ⟨exactFromPremises, setupFromPremises,
                calculationFromPremises⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds projectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  exact
    certifyRoute context .exactNVectorProjection projectionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem epsilon_result_retains_printed_coefficient_formula_package
    (context : SemanticContext T)
    (epsilon : context.framework.EstablishedEpsilonExpansionResults) :
    context.framework.EpsilonExpansionFormulaAt :=
  epsilon.2.2.2.2.2.2

theorem epsilon_expansion_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (projectionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactNVectorProjection)
    (setup : context.framework.EpsilonExpansionSetup)
    (calculation : context.framework.EpsilonExpansionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .epsilonExpansion := by
  have setupClaim :=
    atomClaim context .epsilonSetup .epsilonExpansionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .epsilonCalculation .epsilonExpansionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom epsilonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEpsilonSetup, .supplyEpsilonCalculation, .deriveEpsilonResult,
        .retainEpsilonCoefficientFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEpsilonSetup
        .epsilonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEpsilonCalculation
        .epsilonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEpsilonResult
        [.projectionResult, .epsilonSetup, .epsilonCalculation]
        .epsilonResult (by decide)
      intro premises
      have projectionFromPremises :=
        atomOfPremise context
          [.projectionResult, .epsilonSetup, .epsilonCalculation]
          premises .projectionResult .exactNVectorProjection
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.projectionResult, .epsilonSetup, .epsilonCalculation]
          premises .epsilonSetup .epsilonExpansionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.projectionResult, .epsilonSetup, .epsilonCalculation]
          premises .epsilonCalculation .epsilonExpansionCalculation
            (by simp) (by rfl)
      exact atomClaim context .epsilonResult .epsilonExpansionResults
        (by rfl)
          (context.framework
            |>.n_vector_vertex_calculation_establishes_epsilon_expansion_results
              ⟨projectionFromPremises, setupFromPremises,
                calculationFromPremises⟩)
    · apply certifyPremiseAwareStep context
        .retainEpsilonCoefficientFormulaPackage
        [.epsilonResult] .epsilonFormula (by decide)
      intro premises
      have epsilonFromPremises :=
        atomOfPremise context [.epsilonResult] premises
          .epsilonResult .epsilonExpansionResults (by simp) (by rfl)
      exact atomClaim context .epsilonFormula
        .epsilonCoefficientFormulaPackage (by rfl)
          (epsilon_result_retains_printed_coefficient_formula_package
            context epsilonFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds epsilonRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactNVectorProjection, .exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact projectionCertificate
    · exact exactCertificate
  exact
    certifyRoute context .epsilonExpansion epsilonRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem large_n_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (setup : context.framework.LargeNSetup)
    (calculation : context.framework.LargeNFixedPointCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeNLimit := by
  have setupClaim :=
    atomClaim context .largeNSetup .largeNSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .largeNCalculation .largeNFixedPointCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom largeNRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLargeNSetup, .supplyLargeNCalculation, .deriveLargeNResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLargeNSetup
        .largeNSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLargeNCalculation
        .largeNCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLargeNResult
        [.exactGenerator, .largeNSetup, .largeNCalculation]
        .largeNResult (by decide)
      intro premises
      have exactFromPremises :=
        atomOfPremise context
          [.exactGenerator, .largeNSetup, .largeNCalculation]
          premises .exactGenerator .exactRenormalizationGenerator
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.exactGenerator, .largeNSetup, .largeNCalculation]
          premises .largeNSetup .largeNSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.exactGenerator, .largeNSetup, .largeNCalculation]
          premises .largeNCalculation .largeNFixedPointCalculation
            (by simp) (by rfl)
      exact atomClaim context .largeNResult .largeNResults
        (by rfl)
          (context.framework
            |>.closed_large_n_equation_establishes_spherical_model_results
              ⟨exactFromPremises, setupFromPremises,
                calculationFromPremises⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds largeNRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  exact
    certifyRoute context .largeNLimit largeNRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_step_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (expectation :
      context.framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        context.framework.exactGeneratorEquation context.framework.baseRegime)
    (openScope :
      ¬context.framework.finiteCutoffRecursionsDerivedInPaperAt
        context.framework.exactGeneratorEquation context.framework.baseRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteStepScope := by
  have expectationClaim :=
    atomClaim context .finiteExpectation .finiteIntegrationExpectation
      (by rfl) expectation
  have openClaim :=
    atomClaim context .finiteOpen .finiteRecursionNotDerived
      (by rfl) openScope
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainFiniteExpectation, .retainFiniteOpenScope, .deriveFiniteScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .retainFiniteExpectation
        .finiteExpectation (by decide) expectationClaim
    · exact certifyPremiseFreeStep context .retainFiniteOpenScope
        .finiteOpen (by decide) openClaim
    · apply certifyPremiseAwareStep context .deriveFiniteScope
        [.finiteExpectation, .finiteOpen] .finiteResult (by decide)
      intro premises
      have expectationFromPremises :=
        atomOfPremise context [.finiteExpectation, .finiteOpen]
          premises .finiteExpectation .finiteIntegrationExpectation
            (by simp) (by rfl)
      have openFromPremises :=
        atomOfPremise context [.finiteExpectation, .finiteOpen]
          premises .finiteOpen .finiteRecursionNotDerived
            (by simp) (by rfl)
      exact atomClaim context .finiteResult .finiteStepScope
        (by rfl) ⟨expectationFromPremises, openFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  exact
    certifyRoute context .finiteStepScope finiteRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactGenerator)
    (fixedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fixedPointInterpretation)
    (projectionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactNVectorProjection)
    (epsilonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .epsilonExpansion)
    (largeNCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeNLimit)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteStepScope) :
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
      [.exactGenerator, .fixedResult, .projectionResult,
        .epsilonResult, .largeNResult, .finiteResult]
      .completeResult (by decide)
    intro premises
    have exactFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .exactGenerator .exactRenormalizationGenerator
          (by simp) (by rfl)
    have fixedFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .fixedResult .fixedPointAndAnomalousExponent
          (by simp) (by rfl)
    have projectionFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .projectionResult .exactNVectorProjection
          (by simp) (by rfl)
    have epsilonFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .epsilonResult .epsilonExpansionResults
          (by simp) (by rfl)
    have largeNFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .largeNResult .largeNResults
          (by simp) (by rfl)
    have finiteFromPremises :=
      atomOfPremise context
        [.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult]
        premises .finiteResult .finiteStepScope
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
        (context.framework.independent_routes_establish_complete_scoped_result
          exactFromPremises fixedFromPremises projectionFromPremises
            epsilonFromPremises largeNFromPremises finiteFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.fixedPointInterpretation, .exactNVectorProjection,
          .epsilonExpansion, .largeNLimit, .finiteStepScope,
          .exactGenerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fixedCertificate
    · exact projectionCertificate
    · exact epsilonCertificate
    · exact largeNCertificate
    · exact finiteCertificate
    · exact exactCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (exactSetup : context.framework.InfinitesimalRenormalizationSetup)
    (exactCalculation : context.framework.InfinitesimalShellCalculation)
    (fixedSetup : context.interpretAtom .fixedPointSetup)
    (fixedCalculation : context.interpretAtom .magneticScalingCalculation)
    (projectionSetup : context.framework.NVectorProjectionSetup)
    (projectionCalculation : context.framework.NVectorProjectionCalculation)
    (epsilonSetup : context.framework.EpsilonExpansionSetup)
    (epsilonCalculation : context.framework.EpsilonExpansionCalculation)
    (largeNSetup : context.framework.LargeNSetup)
    (largeNCalculation : context.framework.LargeNFixedPointCalculation)
    (finiteExpectation :
      context.framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        context.framework.exactGeneratorEquation context.framework.baseRegime)
    (finiteOpen :
      ¬context.framework.finiteCutoffRecursionsDerivedInPaperAt
        context.framework.exactGeneratorEquation context.framework.baseRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have exactCertificate :=
    exact_generator_route_is_semantically_realized
      context exactSetup exactCalculation
  have fixedCertificate :=
    fixed_point_interpretation_route_is_semantically_realized
      context exactCertificate fixedSetup fixedCalculation
  have projectionCertificate :=
    exact_n_vector_projection_route_is_semantically_realized
      context exactCertificate projectionSetup projectionCalculation
  have epsilonCertificate :=
    epsilon_expansion_route_is_semantically_realized
      context exactCertificate projectionCertificate
        epsilonSetup epsilonCalculation
  have largeNCertificate :=
    large_n_limit_route_is_semantically_realized
      context exactCertificate largeNSetup largeNCalculation
  have finiteCertificate :=
    finite_step_scope_route_is_semantically_realized
      context exactCertificate finiteExpectation finiteOpen
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context exactCertificate fixedCertificate projectionCertificate
        epsilonCertificate largeNCertificate finiteCertificate
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.exactGenerator, .fixedPointInterpretation,
        .exactNVectorProjection, .epsilonExpansion, .largeNLimit,
        .finiteStepScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactCertificate
  · exact fixedCertificate
  · exact projectionCertificate
  · exact epsilonCertificate
  · exact largeNCertificate
  · exact finiteCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.WegnerHoughton1973
