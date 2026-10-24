import PhysicsLogic.Papers.Mori1965
import PhysicsLogic.Papers.Mori1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-! # Semantic Coverage for Mori 1965 -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PhysicsLogic.Papers.Mori1965

open PhysicsLogic.Logic

structure SemanticContext (T : MoriTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : MoriTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .projectionSetup => context.framework.ProjectionSetup
  | .projectionGeometryCalculation =>
      context.framework.ProjectionGeometryCalculation
  | .projectionGeometryResult => context.framework.ProjectionGeometryResult
  | .orthogonalDynamicsCalculation =>
      context.framework.OrthogonalDynamicsCalculation
  | .orthogonalDynamicsResult => context.framework.OrthogonalDynamicsResult
  | .exactEquationCalculation =>
      context.framework.ExactProjectedEquationCalculation
  | .projectionResult => context.framework.EstablishedProjectionReduction
  | .correlationSetup => context.framework.CorrelationSetup
  | .correlationCalculation => context.framework.CorrelationCalculation
  | .correlationResult => context.framework.EstablishedForceCorrelation
  | .exactMemoryFormulaPackage =>
      context.framework.EquationsThreeThreeEightTenThroughTwelveFormulaAt
  | .plateauSetup => context.framework.PlateauResolutionSetup
  | .ordinaryCorrelationCalculation =>
      context.framework.OrdinaryForceCorrelationCalculation
  | .ordinaryCorrelationResult =>
      context.framework.OrdinaryForceCorrelationResult
  | .projectedPlateauCalculation =>
      context.framework.ProjectedPlateauCalculation
  | .plateauResult => context.framework.EstablishedPlateauResolution
  | .localSetup => context.framework.LocalApproximationSetup
  | .localCalculation => context.framework.LocalApproximationCalculation
  | .localResult => context.framework.EstablishedLocalApproximation
  | .scalarProductSetup => context.framework.ScalarProductSetup
  | .scalarProductCalculation => context.framework.ScalarProductCalculation
  | .scalarProductResult => context.framework.ScalarProductCalculationResult
  | .pathInterpretation => context.framework.MostProbablePathInterpretation
  | .canonicalScalarProductResult =>
      context.framework.EstablishedCanonicalScalarProduct
  | .timeReversalSetup => context.framework.TimeReversalSetup
  | .timeReversalCalculation => context.framework.TimeReversalCalculation
  | .timeReversalResult =>
      context.framework.EstablishedTimeReversalConsequences
  | .goodVariableSetup => context.framework.GoodCollectiveVariableSetup
  | .goodVariableCalculation =>
      context.framework.GoodCollectiveVariableCalculation
  | .goodVariableResult =>
      context.framework.EstablishedGoodCollectiveVariables
  | .hydrodynamicSetup => context.framework.HydrodynamicModeSetup
  | .hydrodynamicReduction =>
      context.framework.EstablishedHydrodynamicReduction
  | .examplesSetup => context.framework.CollectiveExamplesSetup
  | .examplesCalculation => context.framework.CollectiveExamplesCalculation
  | .examplesResult => context.framework.EstablishedCollectiveExamples
  | .thermalSetup => context.framework.ThermalResponseSetup
  | .densityHistoryCalculation => context.framework.DensityHistoryCalculation
  | .densityHistoryResult => context.framework.DensityHistoryResult
  | .conjugateFluxCalculation => context.framework.ConjugateFluxCalculation
  | .conjugateFluxResult => context.framework.ConjugateFluxResult
  | .afterEffectCalculation => context.framework.ThermalAfterEffectCalculation
  | .afterEffectResult => context.framework.ThermalAfterEffectResult
  | .causalityCalculation =>
      context.framework.ThermalResponseCausalityCalculation
  | .thermalResult => context.framework.EstablishedThermalAfterEffect
  | .agedSetup => context.framework.AgedFluctuationSetup
  | .agedCalculation => context.framework.AgedFluctuationCalculation
  | .agedResult => context.framework.EstablishedAgedFluctuationLaw
  | .regressionSetup => context.framework.RegressionTransportSetup
  | .regressionCalculation => context.framework.RegressionTransportCalculation
  | .regressionResult => context.framework.EstablishedRegressionTransportLaw
  | .nonequilibriumSetup => context.framework.NonequilibriumTransportSetup
  | .nonequilibriumCalculation =>
      context.framework.NonequilibriumTransportCalculation
  | .nonequilibriumResult =>
      context.framework.EstablishedNonequilibriumTransportLaw
  | .responseComparisonSetup =>
      context.framework.MechanicalResponseComparisonSetup
  | .responseDifferenceCalculation =>
      context.framework.ResponseDifferenceCalculation
  | .responseDifferenceResult => context.framework.ResponseDifferenceResult
  | .normalLimitSetup => context.framework.NormalSystemLimitLocalSetup
  | .normalLimitCalculation => context.framework.NormalSystemLimitCalculation
  | .responseComparisonResult =>
      context.framework.EstablishedMechanicalResponseComparison
  | .transportSetup => context.framework.TransportCoefficientSetup
  | .fluxExpressionCalculation =>
      context.framework.ProjectedFluxExpressionCalculation
  | .fluxExpressionResult => context.framework.ProjectedFluxExpressionResult
  | .coefficientLimitCalculation =>
      context.framework.TransportCoefficientLimitCalculation
  | .coefficientLimitResult =>
      context.framework.TransportCoefficientLimitResult
  | .transportIdentificationCalculation =>
      context.framework.TransportIdentificationCalculation
  | .transportIdentificationResult =>
      context.framework.TransportIdentificationResult
  | .diluteGasCalculation => context.framework.DiluteGasReductionCalculation
  | .transportResult => context.framework.EstablishedTransportCoefficientChain
  | .scopeSetup => context.framework.ScopeSetup
  | .scopeAssessment => context.framework.ScopeAssessment
  | .scopeResult => context.framework.EstablishedScope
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

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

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

theorem projection_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ProjectionSetup)
    (geometryCalculation : context.framework.ProjectionGeometryCalculation)
    (dynamicsCalculation : context.framework.OrthogonalDynamicsCalculation)
    (equationCalculation :
      context.framework.ExactProjectedEquationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .projectionReduction := by
  have setupClaim := atomClaim context .projectionSetup .projectionSetup
    (by rfl) setup
  have geometryCalculationClaim := atomClaim context
    .projectionGeometryCalculation .projectionGeometryCalculation
      (by rfl) geometryCalculation
  have dynamicsCalculationClaim := atomClaim context
    .orthogonalDynamicsCalculation .orthogonalDynamicsCalculation
      (by rfl) dynamicsCalculation
  have equationCalculationClaim := atomClaim context
    .exactEquationCalculation .exactEquationCalculation
      (by rfl) equationCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom projectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProjectionSetup, .supplyProjectionGeometryCalculation,
        .deriveProjectionGeometryResult, .supplyOrthogonalDynamicsCalculation,
        .deriveOrthogonalDynamicsResult, .supplyExactEquationCalculation,
        .deriveProjectionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProjectionSetup
        .projectionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyProjectionGeometryCalculation
          .projectionGeometryCalculation (by decide)
            geometryCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveProjectionGeometryResult
          [.projectionSetup, .projectionGeometryCalculation]
          .projectionGeometryResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .projectionSetup
          .projectionSetup (by simp) (by rfl)
      have selectedGeometryCalculation :=
        atomOfPremiseIn context premises .projectionGeometryCalculation
          .projectionGeometryCalculation (by simp) (by rfl)
      exact atomClaim context .projectionGeometryResult
        .projectionGeometryResult (by rfl)
          (selectedGeometryCalculation selectedSetup)
    · exact certifyPremiseFreeStep context
        .supplyOrthogonalDynamicsCalculation
          .orthogonalDynamicsCalculation (by decide) dynamicsCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOrthogonalDynamicsResult
          [.projectionSetup, .projectionGeometryResult,
            .orthogonalDynamicsCalculation]
          .orthogonalDynamicsResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .projectionSetup
          .projectionSetup (by simp) (by rfl)
      have selectedGeometry :=
        atomOfPremiseIn context premises .projectionGeometryResult
          .projectionGeometryResult (by simp) (by rfl)
      have selectedDynamicsCalculation :=
        atomOfPremiseIn context premises .orthogonalDynamicsCalculation
          .orthogonalDynamicsCalculation (by simp) (by rfl)
      exact atomClaim context .orthogonalDynamicsResult
        .orthogonalDynamicsResult (by rfl)
          (selectedDynamicsCalculation selectedSetup selectedGeometry)
    · exact certifyPremiseFreeStep context .supplyExactEquationCalculation
        .exactEquationCalculation (by decide) equationCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveProjectionResult
          [.projectionSetup, .projectionGeometryResult,
            .orthogonalDynamicsResult, .exactEquationCalculation]
          .projectionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .projectionSetup
          .projectionSetup (by simp) (by rfl)
      have selectedGeometry :=
        atomOfPremiseIn context premises .projectionGeometryResult
          .projectionGeometryResult (by simp) (by rfl)
      have selectedDynamics :=
        atomOfPremiseIn context premises .orthogonalDynamicsResult
          .orthogonalDynamicsResult (by simp) (by rfl)
      have selectedEquationCalculation :=
        atomOfPremiseIn context premises .exactEquationCalculation
          .exactEquationCalculation (by simp) (by rfl)
      exact atomClaim context .projectionResult .projectionResult
        (by rfl)
          (context.framework
            |>.projection_intermediate_results_establish_reduction
              selectedSetup selectedGeometry selectedDynamics
                selectedEquationCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds projectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .projectionReduction projectionRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem force_correlation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correlationRoute))
    (localSetup : context.framework.CorrelationLocalSetup)
    (calculation : context.framework.CorrelationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forceCorrelation := by
  have calculationClaim := atomClaim context .correlationCalculation
    .correlationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom correlationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCorrelationSetup, .supplyCorrelationCalculation,
        .deriveCorrelationResult, .retainExactMemoryFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateCorrelationSetup
          [.projectionResult] .correlationSetup (by decide) (by decide)
      intro premises
      have selectedProjection :=
        atomOfPremiseIn context premises .projectionResult
          .projectionResult (by simp) (by rfl)
      exact atomClaim context .correlationSetup .correlationSetup
        (by rfl) ⟨selectedProjection, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyCorrelationCalculation
        .correlationCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCorrelationResult
          [.correlationSetup, .correlationCalculation]
          .correlationResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .correlationSetup
          .correlationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .correlationCalculation
          .correlationCalculation (by simp) (by rfl)
      exact atomClaim context .correlationResult .correlationResult
        (by rfl)
          (context.framework
            |>.random_force_correlation_establishes_memory_kernel_relation
              selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainExactMemoryFormulaPackage
          [.correlationResult] .exactMemoryFormula
          (by decide) (by decide)
      intro premises
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      exact atomClaim context .exactMemoryFormula
        .exactMemoryFormulaPackage (by rfl)
          (context.framework
            |>.established_force_correlation_retains_core_exact_memory_formulas
              selectedCorrelation)
  exact certifyRoute context .forceCorrelation correlationRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem plateau_resolution_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds plateauRoute))
    (localSetup : context.framework.PlateauResolutionLocalSetup)
    (ordinaryCalculation :
      context.framework.OrdinaryForceCorrelationCalculation)
    (projectedCalculation : context.framework.ProjectedPlateauCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plateauResolution := by
  have ordinaryCalculationClaim := atomClaim context
    .ordinaryCorrelationCalculation .ordinaryCorrelationCalculation
      (by rfl) ordinaryCalculation
  have projectedCalculationClaim := atomClaim context
    .projectedPlateauCalculation .projectedPlateauCalculation
      (by rfl) projectedCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom plateauRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePlateauSetup, .supplyOrdinaryCorrelationCalculation,
        .deriveOrdinaryCorrelationResult, .supplyProjectedPlateauCalculation,
        .derivePlateauResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .statePlateauSetup
          [.correlationResult] .plateauSetup (by decide) (by decide)
      intro premises
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      exact atomClaim context .plateauSetup .plateauSetup
        (by rfl) ⟨selectedCorrelation, localSetup⟩
    · exact certifyPremiseFreeStep context
        .supplyOrdinaryCorrelationCalculation
          .ordinaryCorrelationCalculation (by decide)
            ordinaryCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOrdinaryCorrelationResult
          [.plateauSetup, .ordinaryCorrelationCalculation]
          .ordinaryCorrelationResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .plateauSetup
          .plateauSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .ordinaryCorrelationCalculation
          .ordinaryCorrelationCalculation (by simp) (by rfl)
      exact atomClaim context .ordinaryCorrelationResult
        .ordinaryCorrelationResult (by rfl)
          (selectedCalculation selectedSetup)
    · exact certifyPremiseFreeStep context
        .supplyProjectedPlateauCalculation
          .projectedPlateauCalculation (by decide) projectedCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePlateauResult
          [.plateauSetup, .ordinaryCorrelationResult,
            .projectedPlateauCalculation]
          .plateauResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .plateauSetup
          .plateauSetup (by simp) (by rfl)
      have selectedOrdinary :=
        atomOfPremiseIn context premises .ordinaryCorrelationResult
          .ordinaryCorrelationResult (by simp) (by rfl)
      have selectedProjectedCalculation :=
        atomOfPremiseIn context premises .projectedPlateauCalculation
          .projectedPlateauCalculation (by simp) (by rfl)
      exact atomClaim context .plateauResult .plateauResult
        (by rfl)
          (context.framework
            |>.plateau_intermediate_results_establish_resolution
              selectedSetup selectedOrdinary selectedProjectedCalculation)
  exact certifyRoute context .plateauResolution plateauRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem short_memory_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds localRoute))
    (localSetup : context.framework.LocalApproximationLocalSetup)
    (calculation : context.framework.LocalApproximationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortMemoryApproximation := by
  have calculationClaim := atomClaim context .localCalculation
    .localCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom localRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLocalSetup, .supplyLocalCalculation, .deriveLocalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateLocalSetup
          [.correlationResult] .localSetup (by decide) (by decide)
      intro premises
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      exact atomClaim context .localSetup .localSetup
        (by rfl) ⟨selectedCorrelation, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyLocalCalculation
        .localCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalResult
          [.localSetup, .localCalculation] .localResult
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .localSetup
          .localSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .localCalculation
          .localCalculation (by simp) (by rfl)
      exact atomClaim context .localResult .localResult
        (by rfl)
          (context.framework
            |>.separated_time_scales_yield_qualified_local_langevin_approximation
              selectedSetup selectedCalculation)
  exact certifyRoute context .shortMemoryApproximation localRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem canonical_scalar_product_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scalarProductRoute))
    (localSetup : context.framework.ScalarProductLocalSetup)
    (calculation : context.framework.ScalarProductCalculation)
    (interpretation : context.framework.MostProbablePathInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalScalarProduct := by
  have calculationClaim := atomClaim context .scalarProductCalculation
    .scalarProductCalculation (by rfl) calculation
  have interpretationClaim := atomClaim context .pathInterpretation
    .pathInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom scalarProductRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScalarProductSetup, .supplyScalarProductCalculation,
        .deriveScalarProductResult, .supplyPathInterpretation,
        .deriveCanonicalScalarProductResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateScalarProductSetup
          [.projectionResult] .scalarProductSetup (by decide) (by decide)
      intro premises
      have selectedProjection :=
        atomOfPremiseIn context premises .projectionResult
          .projectionResult (by simp) (by rfl)
      exact atomClaim context .scalarProductSetup .scalarProductSetup
        (by rfl) ⟨selectedProjection, localSetup⟩
    · exact certifyPremiseFreeStep context
        .supplyScalarProductCalculation
          .scalarProductCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveScalarProductResult
          [.scalarProductSetup, .scalarProductCalculation]
          .scalarProductResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .scalarProductSetup
          .scalarProductSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .scalarProductCalculation
          .scalarProductCalculation (by simp) (by rfl)
      exact atomClaim context .scalarProductResult .scalarProductResult
        (by rfl) (selectedCalculation selectedSetup)
    · exact certifyPremiseFreeStep context .supplyPathInterpretation
        .pathInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCanonicalScalarProductResult
          [.scalarProductSetup, .scalarProductResult, .pathInterpretation]
          .canonicalScalarProductResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .scalarProductSetup
          .scalarProductSetup (by simp) (by rfl)
      have selectedCalculated :=
        atomOfPremiseIn context premises .scalarProductResult
          .scalarProductResult (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .pathInterpretation
          .pathInterpretation (by simp) (by rfl)
      exact atomClaim context .canonicalScalarProductResult
        .canonicalScalarProductResult (by rfl)
          (context.framework
            |>.scalar_product_result_and_path_interpretation_establish_canonical_result
              selectedSetup selectedCalculated selectedInterpretation)
  exact certifyRoute context .canonicalScalarProduct
    scalarProductRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem time_reversal_consequences_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds timeReversalRoute))
    (localSetup : context.framework.TimeReversalLocalSetup)
    (calculation : context.framework.TimeReversalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .timeReversalConsequences := by
  have calculationClaim := atomClaim context .timeReversalCalculation
    .timeReversalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom timeReversalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTimeReversalSetup, .supplyTimeReversalCalculation,
        .deriveTimeReversalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateTimeReversalSetup
          [.canonicalScalarProductResult, .correlationResult]
          .timeReversalSetup (by decide) (by decide)
      intro premises
      have selectedScalar :=
        atomOfPremiseIn context premises .canonicalScalarProductResult
          .canonicalScalarProductResult (by simp) (by rfl)
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      exact atomClaim context .timeReversalSetup .timeReversalSetup
        (by rfl) ⟨selectedScalar, selectedCorrelation, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyTimeReversalCalculation
        .timeReversalCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTimeReversalResult
          [.timeReversalSetup, .timeReversalCalculation]
          .timeReversalResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .timeReversalSetup
          .timeReversalSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .timeReversalCalculation
          .timeReversalCalculation (by simp) (by rfl)
      exact atomClaim context .timeReversalResult .timeReversalResult
        (by rfl)
          (context.framework
            |>.canonical_projection_and_reversal_symmetry_establish_reciprocity
              selectedSetup selectedCalculation)
  exact certifyRoute context .timeReversalConsequences
    timeReversalRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem good_collective_variables_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds goodVariableRoute))
    (localSetup : context.framework.GoodCollectiveVariableLocalSetup)
    (calculation : context.framework.GoodCollectiveVariableCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .goodCollectiveVariables := by
  have calculationClaim := atomClaim context .goodVariableCalculation
    .goodVariableCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom goodVariableRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGoodVariableSetup, .supplyGoodVariableCalculation,
        .deriveGoodVariableResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateGoodVariableSetup
          [.localResult] .goodVariableSetup (by decide) (by decide)
      intro premises
      have selectedLocal :=
        atomOfPremiseIn context premises .localResult
          .localResult (by simp) (by rfl)
      exact atomClaim context .goodVariableSetup .goodVariableSetup
        (by rfl) ⟨selectedLocal, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyGoodVariableCalculation
        .goodVariableCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGoodVariableResult
          [.goodVariableSetup, .goodVariableCalculation]
          .goodVariableResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .goodVariableSetup
          .goodVariableSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .goodVariableCalculation
          .goodVariableCalculation (by simp) (by rfl)
      exact atomClaim context .goodVariableResult .goodVariableResult
        (by rfl)
          (context.framework
            |>.separated_relaxation_selects_good_collective_variables
              selectedSetup selectedCalculation)
  exact certifyRoute context .goodCollectiveVariables
    goodVariableRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem hydrodynamic_slow_mode_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hydrodynamicRoute))
    (localSetup : context.framework.HydrodynamicModeLocalSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicSlowModes := by
  have stepsSound :
      argument.StepsSound context.interpretAtom hydrodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHydrodynamicSetup, .deriveHydrodynamicReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateHydrodynamicSetup
          [.goodVariableResult] .hydrodynamicSetup (by decide) (by decide)
      intro premises
      have selectedGood :=
        atomOfPremiseIn context premises .goodVariableResult
          .goodVariableResult (by simp) (by rfl)
      exact atomClaim context .hydrodynamicSetup .hydrodynamicSetup
        (by rfl) ⟨selectedGood, localSetup⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveHydrodynamicReduction
          [.hydrodynamicSetup] .hydrodynamicReduction
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .hydrodynamicSetup
          .hydrodynamicSetup (by simp) (by rfl)
      exact atomClaim context .hydrodynamicReduction
        .hydrodynamicReduction (by rfl)
          (context.framework
            |>.hydrodynamic_setup_establishes_scoped_slow_mode_reduction
              selectedSetup)
  exact certifyRoute context .hydrodynamicSlowModes
    hydrodynamicRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem collective_examples_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds examplesRoute))
    (localSetup : context.framework.CollectiveExamplesLocalSetup)
    (calculation : context.framework.CollectiveExamplesCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveExamples := by
  have calculationClaim := atomClaim context .examplesCalculation
    .examplesCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom examplesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExamplesSetup, .supplyExamplesCalculation, .deriveExamplesResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateExamplesSetup
          [.goodVariableResult, .timeReversalResult]
          .examplesSetup (by decide) (by decide)
      intro premises
      have selectedGood :=
        atomOfPremiseIn context premises .goodVariableResult
          .goodVariableResult (by simp) (by rfl)
      have selectedTime :=
        atomOfPremiseIn context premises .timeReversalResult
          .timeReversalResult (by simp) (by rfl)
      exact atomClaim context .examplesSetup .examplesSetup
        (by rfl) ⟨selectedGood, selectedTime, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyExamplesCalculation
        .examplesCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExamplesResult
          [.examplesSetup, .examplesCalculation]
          .examplesResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .examplesSetup
          .examplesSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .examplesCalculation
          .examplesCalculation (by simp) (by rfl)
      exact atomClaim context .examplesResult .examplesResult
        (by rfl)
          (context.framework
            |>.spin_oscillator_and_fluid_examples_test_collective_variable_selection
              selectedSetup selectedCalculation)
  exact certifyRoute context .collectiveExamples examplesRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem thermal_after_effect_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermalRoute))
    (localSetup : context.framework.ThermalResponseLocalSetup)
    (densityCalculation : context.framework.DensityHistoryCalculation)
    (fluxCalculation : context.framework.ConjugateFluxCalculation)
    (afterEffectCalculation :
      context.framework.ThermalAfterEffectCalculation)
    (causalityCalculation :
      context.framework.ThermalResponseCausalityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalAfterEffect := by
  have densityCalculationClaim := atomClaim context
    .densityHistoryCalculation .densityHistoryCalculation
      (by rfl) densityCalculation
  have fluxCalculationClaim := atomClaim context .conjugateFluxCalculation
    .conjugateFluxCalculation (by rfl) fluxCalculation
  have afterEffectCalculationClaim := atomClaim context
    .afterEffectCalculation .afterEffectCalculation
      (by rfl) afterEffectCalculation
  have causalityClaim := atomClaim context .causalityCalculation
    .causalityCalculation (by rfl) causalityCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom thermalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalSetup, .supplyDensityHistoryCalculation,
        .deriveDensityHistoryResult, .supplyConjugateFluxCalculation,
        .deriveConjugateFluxResult, .supplyAfterEffectCalculation,
        .deriveAfterEffectResult, .supplyCausalityCalculation,
        .deriveThermalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateThermalSetup
          [.canonicalScalarProductResult, .correlationResult]
          .thermalSetup (by decide) (by decide)
      intro premises
      have selectedScalar :=
        atomOfPremiseIn context premises .canonicalScalarProductResult
          .canonicalScalarProductResult (by simp) (by rfl)
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      exact atomClaim context .thermalSetup .thermalSetup
        (by rfl) ⟨selectedScalar, selectedCorrelation, localSetup⟩
    · exact certifyPremiseFreeStep context
        .supplyDensityHistoryCalculation
          .densityHistoryCalculation (by decide) densityCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDensityHistoryResult
          [.thermalSetup, .densityHistoryCalculation]
          .densityHistoryResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .thermalSetup
          .thermalSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .densityHistoryCalculation
          .densityHistoryCalculation (by simp) (by rfl)
      exact atomClaim context .densityHistoryResult .densityHistoryResult
        (by rfl) (selectedCalculation selectedSetup)
    · exact certifyPremiseFreeStep context
        .supplyConjugateFluxCalculation
          .conjugateFluxCalculation (by decide) fluxCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConjugateFluxResult
          [.thermalSetup, .densityHistoryResult, .conjugateFluxCalculation]
          .conjugateFluxResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .thermalSetup
          .thermalSetup (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremiseIn context premises .densityHistoryResult
          .densityHistoryResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .conjugateFluxCalculation
          .conjugateFluxCalculation (by simp) (by rfl)
      exact atomClaim context .conjugateFluxResult .conjugateFluxResult
        (by rfl) (selectedCalculation selectedSetup selectedDensity)
    · exact certifyPremiseFreeStep context
        .supplyAfterEffectCalculation
          .afterEffectCalculation (by decide) afterEffectCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAfterEffectResult
          [.thermalSetup, .densityHistoryResult, .conjugateFluxResult,
            .afterEffectCalculation]
          .afterEffectResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .thermalSetup
          .thermalSetup (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremiseIn context premises .densityHistoryResult
          .densityHistoryResult (by simp) (by rfl)
      have selectedFlux :=
        atomOfPremiseIn context premises .conjugateFluxResult
          .conjugateFluxResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .afterEffectCalculation
          .afterEffectCalculation (by simp) (by rfl)
      exact atomClaim context .afterEffectResult .afterEffectResult
        (by rfl)
          (selectedCalculation selectedSetup selectedDensity selectedFlux)
    · exact certifyPremiseFreeStep context .supplyCausalityCalculation
        .causalityCalculation (by decide) causalityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveThermalResult
          [.thermalSetup, .densityHistoryResult, .conjugateFluxResult,
            .afterEffectResult, .causalityCalculation]
          .thermalResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .thermalSetup
          .thermalSetup (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremiseIn context premises .densityHistoryResult
          .densityHistoryResult (by simp) (by rfl)
      have selectedFlux :=
        atomOfPremiseIn context premises .conjugateFluxResult
          .conjugateFluxResult (by simp) (by rfl)
      have selectedAfterEffect :=
        atomOfPremiseIn context premises .afterEffectResult
          .afterEffectResult (by simp) (by rfl)
      have selectedCausality :=
        atomOfPremiseIn context premises .causalityCalculation
          .causalityCalculation (by simp) (by rfl)
      exact atomClaim context .thermalResult .thermalResult
        (by rfl)
          (context.framework
            |>.thermal_intermediate_results_and_causality_establish_after_effect
              selectedSetup selectedDensity selectedFlux selectedAfterEffect
                selectedCausality)
  exact certifyRoute context .thermalAfterEffect thermalRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem aged_fluctuation_law_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds agedRoute))
    (localSetup : context.framework.AgedFluctuationLocalSetup)
    (calculation : context.framework.AgedFluctuationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .agedFluctuationLaw := by
  have calculationClaim := atomClaim context .agedCalculation .agedCalculation
    (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom agedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAgedSetup, .supplyAgedCalculation, .deriveAgedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateAgedSetup
          [.thermalResult] .agedSetup (by decide) (by decide)
      intro premises
      have selectedThermal :=
        atomOfPremiseIn context premises .thermalResult
          .thermalResult (by simp) (by rfl)
      exact atomClaim context .agedSetup .agedSetup
        (by rfl) ⟨selectedThermal, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyAgedCalculation
        .agedCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAgedResult
          [.agedSetup, .agedCalculation] .agedResult
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .agedSetup
          .agedSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .agedCalculation
          .agedCalculation (by simp) (by rfl)
      exact atomClaim context .agedResult .agedResult
        (by rfl)
          (context.framework
            |>.finite_kernel_memory_yields_exact_aged_fluctuation_law
              selectedSetup selectedCalculation)
  exact certifyRoute context .agedFluctuationLaw agedRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem regression_transport_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regressionRoute))
    (localSetup : context.framework.RegressionTransportLocalSetup)
    (calculation : context.framework.RegressionTransportCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionTransport := by
  have calculationClaim := atomClaim context .regressionCalculation
    .regressionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom regressionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRegressionSetup, .supplyRegressionCalculation,
        .deriveRegressionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateRegressionSetup
          [.agedResult] .regressionSetup (by decide) (by decide)
      intro premises
      have selectedAged :=
        atomOfPremiseIn context premises .agedResult
          .agedResult (by simp) (by rfl)
      exact atomClaim context .regressionSetup .regressionSetup
        (by rfl) ⟨selectedAged, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyRegressionCalculation
        .regressionCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRegressionResult
          [.regressionSetup, .regressionCalculation]
          .regressionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .regressionSetup
          .regressionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .regressionCalculation
          .regressionCalculation (by simp) (by rfl)
      exact atomClaim context .regressionResult .regressionResult
        (by rfl)
          (context.framework
            |>.onsager_regression_and_low_frequency_steps_yield_transport_law
              selectedSetup selectedCalculation)
  exact certifyRoute context .regressionTransport regressionRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem nonequilibrium_transport_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonequilibriumRoute))
    (localSetup : context.framework.NonequilibriumTransportLocalSetup)
    (calculation : context.framework.NonequilibriumTransportCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonequilibriumTransport := by
  have calculationClaim := atomClaim context .nonequilibriumCalculation
    .nonequilibriumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom nonequilibriumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonequilibriumSetup, .supplyNonequilibriumCalculation,
        .deriveNonequilibriumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateNonequilibriumSetup
          [.thermalResult, .goodVariableResult]
          .nonequilibriumSetup (by decide) (by decide)
      intro premises
      have selectedThermal :=
        atomOfPremiseIn context premises .thermalResult
          .thermalResult (by simp) (by rfl)
      have selectedGood :=
        atomOfPremiseIn context premises .goodVariableResult
          .goodVariableResult (by simp) (by rfl)
      exact atomClaim context .nonequilibriumSetup
        .nonequilibriumSetup (by rfl)
          ⟨selectedThermal, selectedGood, localSetup⟩
    · exact certifyPremiseFreeStep context
        .supplyNonequilibriumCalculation
          .nonequilibriumCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonequilibriumResult
          [.nonequilibriumSetup, .nonequilibriumCalculation]
          .nonequilibriumResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .nonequilibriumSetup
          .nonequilibriumSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .nonequilibriumCalculation
          .nonequilibriumCalculation (by simp) (by rfl)
      exact atomClaim context .nonequilibriumResult
        .nonequilibriumResult (by rfl)
          (context.framework
            |>.local_equilibrium_contraction_yields_average_final_stage_transport
              selectedSetup selectedCalculation)
  exact certifyRoute context .nonequilibriumTransport
    nonequilibriumRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem mechanical_response_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds responseComparisonRoute))
    (localSetup : context.framework.MechanicalResponseComparisonLocalSetup)
    (differenceCalculation : context.framework.ResponseDifferenceCalculation)
    (limitSetup : context.framework.NormalSystemLimitLocalSetup)
    (limitCalculation : context.framework.NormalSystemLimitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mechanicalResponseComparison := by
  have differenceCalculationClaim := atomClaim context
    .responseDifferenceCalculation .responseDifferenceCalculation
      (by rfl) differenceCalculation
  have limitSetupClaim := atomClaim context .normalLimitSetup
    .normalLimitSetup (by rfl) limitSetup
  have limitCalculationClaim := atomClaim context .normalLimitCalculation
    .normalLimitCalculation (by rfl) limitCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        responseComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResponseComparisonSetup, .supplyResponseDifferenceCalculation,
        .deriveResponseDifferenceResult, .stateNormalLimitSetup,
        .supplyNormalLimitCalculation,
        .deriveResponseComparisonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateResponseComparisonSetup
          [.thermalResult] .responseComparisonSetup
          (by decide) (by decide)
      intro premises
      have selectedThermal :=
        atomOfPremiseIn context premises .thermalResult
          .thermalResult (by simp) (by rfl)
      exact atomClaim context .responseComparisonSetup
        .responseComparisonSetup (by rfl) ⟨selectedThermal, localSetup⟩
    · exact certifyPremiseFreeStep context
        .supplyResponseDifferenceCalculation
          .responseDifferenceCalculation (by decide)
            differenceCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveResponseDifferenceResult
          [.responseComparisonSetup, .responseDifferenceCalculation]
          .responseDifferenceResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .responseComparisonSetup
          .responseComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .responseDifferenceCalculation
          .responseDifferenceCalculation (by simp) (by rfl)
      exact atomClaim context .responseDifferenceResult
        .responseDifferenceResult (by rfl)
          (selectedCalculation selectedSetup)
    · exact certifyPremiseFreeStep context .stateNormalLimitSetup
        .normalLimitSetup (by decide) limitSetupClaim
    · exact certifyPremiseFreeStep context .supplyNormalLimitCalculation
        .normalLimitCalculation (by decide) limitCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveResponseComparisonResult
          [.responseComparisonSetup, .responseDifferenceResult,
            .normalLimitSetup, .normalLimitCalculation]
          .responseComparisonResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .responseComparisonSetup
          .responseComparisonSetup (by simp) (by rfl)
      have selectedDifference :=
        atomOfPremiseIn context premises .responseDifferenceResult
          .responseDifferenceResult (by simp) (by rfl)
      have selectedLimitSetup :=
        atomOfPremiseIn context premises .normalLimitSetup
          .normalLimitSetup (by simp) (by rfl)
      have selectedLimitCalculation :=
        atomOfPremiseIn context premises .normalLimitCalculation
          .normalLimitCalculation (by simp) (by rfl)
      exact atomClaim context .responseComparisonResult
        .responseComparisonResult (by rfl)
          (context.framework
            |>.response_difference_and_normal_limit_establish_comparison
              selectedSetup selectedDifference selectedLimitSetup
                selectedLimitCalculation)
  exact certifyRoute context .mechanicalResponseComparison
    responseComparisonRoute (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem transport_coefficient_chain_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transportRoute))
    (localSetup : context.framework.TransportCoefficientLocalSetup)
    (fluxCalculation : context.framework.ProjectedFluxExpressionCalculation)
    (limitCalculation :
      context.framework.TransportCoefficientLimitCalculation)
    (identificationCalculation :
      context.framework.TransportIdentificationCalculation)
    (gasCalculation : context.framework.DiluteGasReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transportCoefficientChain := by
  have fluxCalculationClaim := atomClaim context .fluxExpressionCalculation
    .fluxExpressionCalculation (by rfl) fluxCalculation
  have limitCalculationClaim := atomClaim context .coefficientLimitCalculation
    .coefficientLimitCalculation (by rfl) limitCalculation
  have identificationCalculationClaim := atomClaim context
    .transportIdentificationCalculation .transportIdentificationCalculation
      (by rfl) identificationCalculation
  have gasCalculationClaim := atomClaim context .diluteGasCalculation
    .diluteGasCalculation (by rfl) gasCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom transportRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransportSetup, .supplyFluxExpressionCalculation,
        .deriveFluxExpressionResult, .supplyCoefficientLimitCalculation,
        .deriveCoefficientLimitResult,
        .supplyTransportIdentificationCalculation,
        .deriveTransportIdentificationResult, .supplyDiluteGasCalculation,
        .deriveTransportResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateTransportSetup
          [.thermalResult, .goodVariableResult]
          .transportSetup (by decide) (by decide)
      intro premises
      have selectedThermal :=
        atomOfPremiseIn context premises .thermalResult
          .thermalResult (by simp) (by rfl)
      have selectedGood :=
        atomOfPremiseIn context premises .goodVariableResult
          .goodVariableResult (by simp) (by rfl)
      exact atomClaim context .transportSetup .transportSetup
        (by rfl) ⟨selectedThermal, selectedGood, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyFluxExpressionCalculation
        .fluxExpressionCalculation (by decide) fluxCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFluxExpressionResult
          [.transportSetup, .fluxExpressionCalculation]
          .fluxExpressionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .transportSetup
          .transportSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .fluxExpressionCalculation
          .fluxExpressionCalculation (by simp) (by rfl)
      exact atomClaim context .fluxExpressionResult .fluxExpressionResult
        (by rfl) (selectedCalculation selectedSetup)
    · exact certifyPremiseFreeStep context
        .supplyCoefficientLimitCalculation
          .coefficientLimitCalculation (by decide) limitCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCoefficientLimitResult
          [.transportSetup, .fluxExpressionResult,
            .coefficientLimitCalculation]
          .coefficientLimitResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .transportSetup
          .transportSetup (by simp) (by rfl)
      have selectedFlux :=
        atomOfPremiseIn context premises .fluxExpressionResult
          .fluxExpressionResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .coefficientLimitCalculation
          .coefficientLimitCalculation (by simp) (by rfl)
      exact atomClaim context .coefficientLimitResult
        .coefficientLimitResult (by rfl)
          (selectedCalculation selectedSetup selectedFlux)
    · exact certifyPremiseFreeStep context
        .supplyTransportIdentificationCalculation
          .transportIdentificationCalculation (by decide)
            identificationCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTransportIdentificationResult
          [.coefficientLimitResult, .transportIdentificationCalculation]
          .transportIdentificationResult (by decide) (by decide)
      intro premises
      have selectedLimit :=
        atomOfPremiseIn context premises .coefficientLimitResult
          .coefficientLimitResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .transportIdentificationCalculation
          .transportIdentificationCalculation (by simp) (by rfl)
      exact atomClaim context .transportIdentificationResult
        .transportIdentificationResult (by rfl)
          (selectedCalculation selectedLimit)
    · exact certifyPremiseFreeStep context .supplyDiluteGasCalculation
        .diluteGasCalculation (by decide) gasCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTransportResult
          [.transportSetup, .fluxExpressionResult,
            .coefficientLimitResult, .transportIdentificationResult,
            .diluteGasCalculation]
          .transportResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .transportSetup
          .transportSetup (by simp) (by rfl)
      have selectedFlux :=
        atomOfPremiseIn context premises .fluxExpressionResult
          .fluxExpressionResult (by simp) (by rfl)
      have selectedLimit :=
        atomOfPremiseIn context premises .coefficientLimitResult
          .coefficientLimitResult (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremiseIn context premises .transportIdentificationResult
          .transportIdentificationResult (by simp) (by rfl)
      have selectedGasCalculation :=
        atomOfPremiseIn context premises .diluteGasCalculation
          .diluteGasCalculation (by simp) (by rfl)
      exact atomClaim context .transportResult .transportResult
        (by rfl)
          (context.framework
            |>.transport_intermediate_results_and_dilute_gas_establish_chain
              selectedSetup selectedFlux selectedLimit
                selectedIdentification selectedGasCalculation)
  exact certifyRoute context .transportCoefficientChain
    transportRoute (by rfl) dependencies stepsSound (by native_decide)
      (by native_decide) (by native_decide)

theorem scope_qualification_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (localSetup : context.framework.ScopeLocalSetup)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualification := by
  have assessmentClaim := atomClaim context .scopeAssessment .scopeAssessment
    (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateScopeSetup
          [.projectionResult, .canonicalScalarProductResult,
            .correlationResult, .plateauResult, .localResult,
            .timeReversalResult, .goodVariableResult,
            .hydrodynamicReduction, .examplesResult, .thermalResult,
            .agedResult, .regressionResult, .nonequilibriumResult,
            .responseComparisonResult, .transportResult]
          .scopeSetup (by decide) (by decide)
      intro premises
      have selectedProjection :=
        atomOfPremiseIn context premises .projectionResult
          .projectionResult (by simp) (by rfl)
      have selectedScalar :=
        atomOfPremiseIn context premises .canonicalScalarProductResult
          .canonicalScalarProductResult (by simp) (by rfl)
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationResult
          .correlationResult (by simp) (by rfl)
      have selectedPlateau :=
        atomOfPremiseIn context premises .plateauResult
          .plateauResult (by simp) (by rfl)
      have selectedLocal :=
        atomOfPremiseIn context premises .localResult
          .localResult (by simp) (by rfl)
      have selectedTime :=
        atomOfPremiseIn context premises .timeReversalResult
          .timeReversalResult (by simp) (by rfl)
      have selectedGood :=
        atomOfPremiseIn context premises .goodVariableResult
          .goodVariableResult (by simp) (by rfl)
      have selectedHydro :=
        atomOfPremiseIn context premises .hydrodynamicReduction
          .hydrodynamicReduction (by simp) (by rfl)
      have selectedExamples :=
        atomOfPremiseIn context premises .examplesResult
          .examplesResult (by simp) (by rfl)
      have selectedThermal :=
        atomOfPremiseIn context premises .thermalResult
          .thermalResult (by simp) (by rfl)
      have selectedAged :=
        atomOfPremiseIn context premises .agedResult
          .agedResult (by simp) (by rfl)
      have selectedRegression :=
        atomOfPremiseIn context premises .regressionResult
          .regressionResult (by simp) (by rfl)
      have selectedNonequilibrium :=
        atomOfPremiseIn context premises .nonequilibriumResult
          .nonequilibriumResult (by simp) (by rfl)
      have selectedResponse :=
        atomOfPremiseIn context premises .responseComparisonResult
          .responseComparisonResult (by simp) (by rfl)
      have selectedTransport :=
        atomOfPremiseIn context premises .transportResult
          .transportResult (by simp) (by rfl)
      exact atomClaim context .scopeSetup .scopeSetup
        (by rfl)
          ⟨selectedProjection, selectedScalar, selectedCorrelation,
            selectedPlateau, selectedLocal, selectedTime, selectedGood,
            selectedHydro, selectedExamples, selectedThermal, selectedAged,
            selectedRegression, selectedNonequilibrium, selectedResponse,
            selectedTransport, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveScopeResult
          [.scopeSetup, .scopeAssessment] .scopeResult
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .scopeSetup
          .scopeSetup (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .scopeAssessment
          .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopeResult
        (by rfl)
          (context.framework
            |>.scope_distinguishes_exact_reduction_from_local_and_transport_claims
              selectedSetup selectedAssessment)
  exact certifyRoute context .scopeQualification scopeRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.projectionResult, .canonicalScalarProductResult,
          .correlationResult, .plateauResult, .localResult,
          .timeReversalResult, .goodVariableResult,
          .hydrodynamicReduction, .examplesResult, .thermalResult,
          .agedResult, .regressionResult, .nonequilibriumResult,
          .responseComparisonResult, .transportResult, .scopeResult]
        .completeResult (by decide) (by decide)
    intro premises
    have selectedProjection :=
      atomOfPremiseIn context premises .projectionResult
        .projectionResult (by simp) (by rfl)
    have selectedScalar :=
      atomOfPremiseIn context premises .canonicalScalarProductResult
        .canonicalScalarProductResult (by simp) (by rfl)
    have selectedCorrelation :=
      atomOfPremiseIn context premises .correlationResult
        .correlationResult (by simp) (by rfl)
    have selectedPlateau :=
      atomOfPremiseIn context premises .plateauResult
        .plateauResult (by simp) (by rfl)
    have selectedLocal :=
      atomOfPremiseIn context premises .localResult
        .localResult (by simp) (by rfl)
    have selectedTime :=
      atomOfPremiseIn context premises .timeReversalResult
        .timeReversalResult (by simp) (by rfl)
    have selectedGood :=
      atomOfPremiseIn context premises .goodVariableResult
        .goodVariableResult (by simp) (by rfl)
    have selectedHydro :=
      atomOfPremiseIn context premises .hydrodynamicReduction
        .hydrodynamicReduction (by simp) (by rfl)
    have selectedExamples :=
      atomOfPremiseIn context premises .examplesResult
        .examplesResult (by simp) (by rfl)
    have selectedThermal :=
      atomOfPremiseIn context premises .thermalResult
        .thermalResult (by simp) (by rfl)
    have selectedAged :=
      atomOfPremiseIn context premises .agedResult
        .agedResult (by simp) (by rfl)
    have selectedRegression :=
      atomOfPremiseIn context premises .regressionResult
        .regressionResult (by simp) (by rfl)
    have selectedNonequilibrium :=
      atomOfPremiseIn context premises .nonequilibriumResult
        .nonequilibriumResult (by simp) (by rfl)
    have selectedResponse :=
      atomOfPremiseIn context premises .responseComparisonResult
        .responseComparisonResult (by simp) (by rfl)
    have selectedTransport :=
      atomOfPremiseIn context premises .transportResult
        .transportResult (by simp) (by rfl)
    have selectedScope :=
      atomOfPremiseIn context premises .scopeResult
        .scopeResult (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult
      (by rfl)
        (context.framework.complete_mori_1965_logic
          selectedProjection selectedScalar selectedCorrelation
            selectedPlateau selectedLocal selectedTime selectedGood
            selectedHydro selectedExamples selectedThermal selectedAged
            selectedRegression selectedNonequilibrium selectedResponse
            selectedTransport selectedScope)
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (projection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .projectionReduction)
    (correlation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forceCorrelation)
    (plateau : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plateauResolution)
    (localApproximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortMemoryApproximation)
    (scalarProduct : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalScalarProduct)
    (timeReversal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .timeReversalConsequences)
    (goodVariables : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .goodCollectiveVariables)
    (hydrodynamic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicSlowModes)
    (examples : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveExamples)
    (thermal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalAfterEffect)
    (aged : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .agedFluctuationLaw)
    (regression : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionTransport)
    (nonequilibrium : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonequilibriumTransport)
    (response : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mechanicalResponseComparison)
    (transport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transportCoefficientChain)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualification)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.Mori1965
