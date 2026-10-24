import PhysicsLogic.Papers.PetersRegts2017
import PhysicsLogic.Papers.PetersRegts2017.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Peters and Regts 2017

Every source-map atom receives proposition-valued paper-local semantics.
Route certificates establish dependency availability only; every dependent
result, obstruction, and scope step reconstructs its semantics from the
exact declared premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PetersRegts2017

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : HardCoreZeroTypes) where
  framework : HardCoreZeroFramework T
  witnessGraph : T.Graph
  witnessVertex : T.Vertex
  witnessAssignment : T.Assignment
  witnessActivity : T.Activity

namespace SemanticContext

variable {T : HardCoreZeroTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finiteHardCoreModelSetup =>
      context.framework.GraphSetupAt context.witnessGraph
  | .witnessVertexMembership =>
      context.framework.vertexBelongsTo
        context.witnessVertex context.witnessGraph
  | .ratioIdentityCalculation =>
      context.framework.RatioIdentityCalculation
  | .ratioIdentityResult =>
      context.framework.RatioIdentityResult context.witnessGraph
        context.witnessVertex context.witnessAssignment
  | .angularSmallActivitySetup =>
      context.framework.smallMagnitudeAndAngleAt
        context.framework.selectedDegree context.framework.selectedMargin
          context.witnessGraph context.witnessAssignment
  | .angularInvariantCalculation =>
      context.framework.AngularInvariantCalculation
  | .angularFinalBoundCalculation =>
      context.framework.AngularFinalBoundCalculation
  | .angularFinalCancellation =>
      context.framework.AngularFinalCancellationCalculation
  | .angularZeroFreeResult =>
      context.framework.AngularZeroFreeResult
        context.witnessGraph context.witnessAssignment
  | .thresholdRegimeSetup =>
      context.framework.ThresholdSetup
  | .regularTreeDynamicsCalculation =>
      context.framework.RegularTreeDynamicsCalculation
  | .regularTreeDynamicsResult =>
      context.framework.RegularTreeDynamicsResult
  | .parabolicBifurcationInput =>
      context.framework.ParabolicBifurcationInput
  | .boundaryZeroCalculation =>
      context.framework.BoundaryZeroCalculation
  | .thresholdOptimalityResult =>
      context.framework.regularTreeZerosArbitrarilyNearThreshold
        context.framework.selectedDegree
  | .coordinateSelectionCalculation =>
      context.framework.CoordinateSelectionCalculation
  | .coordinateSelectionResult =>
      context.framework.CoordinateSelectionResult
  | .uniformContractionCalculation =>
      context.framework.UniformContractionCalculation
  | .uniformContractionResult =>
      context.framework.UniformContractionResult
  | .complexDomainConstruction =>
      context.framework.ComplexInvariantDomainConstruction
  | .complexDomainResult =>
      context.framework.ComplexInvariantDomainResult
  | .weitzRatioCalculation =>
      context.framework.WeitzOccupationRatioCalculation
  | .weitzRatioResult =>
      context.framework.WeitzOccupationRatioResult
  | .emptyGraphBase =>
      context.framework.EmptyGraphBaseCalculation
  | .recurrenceDomainControl =>
      context.framework.RecurrenceDomainControlsOccupationRatio
  | .partitionCancellation =>
      context.framework.PartitionCancellationCalculation
  | .vertexSubsetInductionStep =>
      context.framework.VertexSubsetInductionStepCalculation
  | .multivariateTubeNonzero =>
      context.framework.UniformMultivariateTubeNonzero
  | .univariateDomainConstruction =>
      context.framework.UnivariateDomainConstructionCalculation
  | .sokalDomainResult =>
      context.framework.SokalConjectureResult
  | .externalInterpolationBridge =>
      context.framework.PatelRegtsApproximationBridge
  | .polynomialTimeApproximation =>
      context.framework.deterministicPolynomialTimeApproximationAt
        context.framework.selectedAlgorithm
        context.framework.hardCoreDescription
        context.framework.selectedRealActivity
  | .multivariateCounterexampleCalculation =>
      context.framework.MultivariateProductCounterexampleCalculation
  | .multivariateCounterexampleExclusionBridge =>
      context.framework.MultivariateCounterexampleExclusionBridge
  | .multivariateCounterexampleResult =>
      context.framework.multivariateProductDomainCounterexample
          context.framework.selectedDomain context.framework.selectedDegree ∧
        ¬context.framework.literalMultivariateProductDomainZeroFree
          context.framework.selectedDomain context.framework.selectedDegree
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopeConclusion =>
      context.framework.concernsHardCorePartitionZeros
          context.framework.hardCoreDescription ∧
        ¬context.framework.establishesThermodynamicAnalyticity
          context.framework.hardCoreDescription ∧
        ¬context.framework.establishesThermodynamicPhaseTransition
          context.framework.hardCoreDescription ∧
        ¬context.framework.establishesZeroFreeImpliesCorrelationDecay
          context.framework.hardCoreDescription ∧
        ¬context.framework.establishesClosedThresholdEndpoint
          context.framework.hardCoreDescription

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

theorem model_and_ratio_route_is_semantically_realized
    (context : SemanticContext T)
    (graphSetup :
      context.framework.GraphSetupAt context.witnessGraph)
    (vertexInGraph :
      context.framework.vertexBelongsTo
        context.witnessVertex context.witnessGraph)
    (calculation : context.framework.RatioIdentityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAndRatio := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modelAndRatioRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelSetup, .stateWitnessVertexMembership,
        .supplyRatioCalculation, .deriveRatioResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelSetup
        .modelSetup .finiteHardCoreModelSetup
          (by decide) (by rfl) graphSetup
    · exact certifyPremiseFreeAtomStep context .stateWitnessVertexMembership
        .vertexMembership .witnessVertexMembership
          (by decide) (by rfl) vertexInGraph
    · exact certifyPremiseFreeAtomStep context .supplyRatioCalculation
        .ratioCalculation .ratioIdentityCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveRatioResult
        [.modelSetup, .vertexMembership, .ratioCalculation]
        .ratioResult .ratioIdentityResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.fundamental_recurrence_identifies_the_cancellation_value
                (atomOfPremise context premises .ratioCalculation
                  .ratioIdentityCalculation (by simp) (by rfl))
                context.witnessGraph context.witnessVertex
                  context.witnessAssignment
                (atomOfPremise context premises .modelSetup
                  .finiteHardCoreModelSetup (by simp) (by rfl))
                (atomOfPremise context premises .vertexMembership
                  .witnessVertexMembership (by simp) (by rfl))
  exact
    certifyIndependentRoute context .modelAndRatio
      modelAndRatioRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem angular_warmup_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndRatio)
    (angularSetup :
      context.framework.smallMagnitudeAndAngleAt
        context.framework.selectedDegree context.framework.selectedMargin
          context.witnessGraph context.witnessAssignment)
    (invariant : context.framework.AngularInvariantCalculation)
    (finalBound : context.framework.AngularFinalBoundCalculation)
    (cancellation :
      context.framework.AngularFinalCancellationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularWarmup := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        angularWarmupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAngularSetup, .supplyAngularInvariant,
        .supplyAngularFinalBound, .supplyAngularFinal,
        .deriveAngularResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAngularSetup
        .angularSetup .angularSmallActivitySetup
          (by decide) (by rfl) angularSetup
    · exact certifyPremiseFreeAtomStep context .supplyAngularInvariant
        .angularInvariant .angularInvariantCalculation
          (by decide) (by rfl) invariant
    · exact certifyPremiseFreeAtomStep context .supplyAngularFinalBound
        .angularFinalBound .angularFinalBoundCalculation
          (by decide) (by rfl) finalBound
    · exact certifyPremiseFreeAtomStep context .supplyAngularFinal
        .angularFinal .angularFinalCancellation
          (by decide) (by rfl) cancellation
    · exact certifyPremiseAwareStep context .deriveAngularResult
        [.modelSetup, .vertexMembership, .ratioCalculation,
          .angularSetup, .angularInvariant, .angularFinalBound,
          .angularFinal]
        .angularResult .angularZeroFreeResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.angular_ratio_induction_gives_the_warmup_zero_free_region
                (atomOfPremise context premises .ratioCalculation
                  .ratioIdentityCalculation (by simp) (by rfl))
                (atomOfPremise context premises .angularInvariant
                  .angularInvariantCalculation (by simp) (by rfl))
                (atomOfPremise context premises .angularFinalBound
                  .angularFinalBoundCalculation (by simp) (by rfl))
                (atomOfPremise context premises .angularFinal
                  .angularFinalCancellation (by simp) (by rfl))
                context.witnessGraph context.witnessVertex
                  context.witnessAssignment
                (atomOfPremise context premises .modelSetup
                  .finiteHardCoreModelSetup (by simp) (by rfl))
                (atomOfPremise context premises .vertexMembership
                  .witnessVertexMembership (by simp) (by rfl))
                (atomOfPremise context premises .angularSetup
                  .angularSmallActivitySetup (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds angularWarmupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.modelAndRatio]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact modelCertificate
  exact
    certifyRoute context .angularWarmup angularWarmupRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem regular_tree_and_optimality_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThresholdSetup)
    (treeCalculation :
      context.framework.RegularTreeDynamicsCalculation)
    (bifurcationInput :
      context.framework.ParabolicBifurcationInput)
    (boundaryCalculation :
      context.framework.BoundaryZeroCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularTreeAndOptimality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        regularTreeAndOptimalityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThresholdSetup, .supplyTreeCalculation,
        .deriveTreeResult, .importBifurcationInput,
        .supplyBoundaryCalculation, .deriveOptimalityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateThresholdSetup
        .thresholdSetup .thresholdRegimeSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyTreeCalculation
        .treeCalculation .regularTreeDynamicsCalculation
          (by decide) (by rfl) treeCalculation
    · exact certifyPremiseAwareStep context .deriveTreeResult
        [.thresholdSetup, .treeCalculation]
        .treeResult .regularTreeDynamicsResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.attracting_tree_dynamics_gives_regular_tree_nonvanishing
                (atomOfPremise context premises .thresholdSetup
                  .thresholdRegimeSetup (by simp) (by rfl))
                (atomOfPremise context premises .treeCalculation
                  .regularTreeDynamicsCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .importBifurcationInput
        .bifurcationInput .parabolicBifurcationInput
          (by decide) (by rfl) bifurcationInput
    · exact certifyPremiseFreeAtomStep context .supplyBoundaryCalculation
        .boundaryCalculation .boundaryZeroCalculation
          (by decide) (by rfl) boundaryCalculation
    · exact certifyPremiseAwareStep context .deriveOptimalityResult
        [.treeResult, .bifurcationInput, .boundaryCalculation]
        .optimalityResult .thresholdOptimalityResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.parabolic_bifurcation_makes_the_threshold_bound_optimal
                (atomOfPremise context premises .treeResult
                  .regularTreeDynamicsResult (by simp) (by rfl))
                (atomOfPremise context premises .bifurcationInput
                  .parabolicBifurcationInput (by simp) (by rfl))
                (atomOfPremise context premises .boundaryCalculation
                  .boundaryZeroCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .regularTreeAndOptimality
      regularTreeAndOptimalityRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem explicit_coordinate_contraction_route_is_semantically_realized
    (context : SemanticContext T)
    (treeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularTreeAndOptimality)
    (selection : context.framework.CoordinateSelectionCalculation)
    (contraction : context.framework.UniformContractionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .explicitCoordinateContraction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        explicitCoordinateContractionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCoordinateCalculation, .deriveCoordinateResult,
        .supplyContractionCalculation, .deriveContractionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyCoordinateCalculation
        .coordinateCalculation .coordinateSelectionCalculation
          (by decide) (by rfl) selection
    · exact certifyPremiseAwareStep context .deriveCoordinateResult
        [.thresholdSetup, .coordinateCalculation]
        .coordinateResult .coordinateSelectionResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.threshold_setup_and_coordinate_selection_yield_coordinate_result
                (atomOfPremise context premises .thresholdSetup
                  .thresholdRegimeSetup (by simp) (by rfl))
                (atomOfPremise context premises .coordinateCalculation
                  .coordinateSelectionCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyContractionCalculation .contractionCalculation
          .uniformContractionCalculation
            (by decide) (by rfl) contraction
    · exact certifyPremiseAwareStep context .deriveContractionResult
        [.coordinateResult, .contractionCalculation]
        .contractionResult .uniformContractionResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.coordinate_result_and_contraction_yield_uniform_contraction
                (atomOfPremise context premises .coordinateResult
                  .coordinateSelectionResult (by simp) (by rfl))
                (atomOfPremise context premises .contractionCalculation
                  .uniformContractionCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          explicitCoordinateContractionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.regularTreeAndOptimality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact treeCertificate
  exact
    certifyRoute context .explicitCoordinateContraction
      explicitCoordinateContractionRoute
        (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complex_invariant_domain_route_is_semantically_realized
    (context : SemanticContext T)
    (treeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularTreeAndOptimality)
    (contractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .explicitCoordinateContraction)
    (construction :
      context.framework.ComplexInvariantDomainConstruction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexInvariantDomain := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        complexInvariantDomainRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDomainConstruction, .deriveDomainResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyDomainConstruction
        .domainCalculation .complexDomainConstruction
          (by decide) (by rfl) construction
    · exact certifyPremiseAwareStep context .deriveDomainResult
        [.contractionResult, .domainCalculation]
        .domainResult .complexDomainResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.real_contraction_extends_to_a_multivariate_invariant_domain
                (atomOfPremise context premises .contractionResult
                  .uniformContractionResult (by simp) (by rfl))
                (atomOfPremise context premises .domainCalculation
                  .complexDomainConstruction (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complexInvariantDomainRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.explicitCoordinateContraction, .regularTreeAndOptimality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact contractionCertificate
    · exact treeCertificate
  exact
    certifyRoute context .complexInvariantDomain
      complexInvariantDomainRoute
        (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_graph_induction_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndRatio)
    (treeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularTreeAndOptimality)
    (contractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .explicitCoordinateContraction)
    (domainCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexInvariantDomain)
    (weitzCalculation :
      context.framework.WeitzOccupationRatioCalculation)
    (base : context.framework.EmptyGraphBaseCalculation)
    (controls :
      context.framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation :
      context.framework.PartitionCancellationCalculation)
    (step : context.framework.VertexSubsetInductionStepCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteGraphInduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteGraphInductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyWeitzCalculation, .deriveWeitzResult,
        .supplyEmptyBase, .supplyRecurrenceControl,
        .supplyCancellationCalculation, .supplyInductionStep,
        .deriveTubeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyWeitzCalculation
        .weitzCalculation .weitzRatioCalculation
          (by decide) (by rfl) weitzCalculation
    · exact certifyPremiseAwareStep context .deriveWeitzResult
        [.weitzCalculation] .weitzResult .weitzRatioResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.telescoping_subgraph_ratios_supply_the_weitz_recurrence
                (atomOfPremise context premises .weitzCalculation
                  .weitzRatioCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyEmptyBase
        .baseCalculation .emptyGraphBase
          (by decide) (by rfl) base
    · exact certifyPremiseFreeAtomStep context .supplyRecurrenceControl
        .recurrenceControl .recurrenceDomainControl
          (by decide) (by rfl) controls
    · exact certifyPremiseFreeAtomStep context .supplyCancellationCalculation
        .cancellationCalculation .partitionCancellation
          (by decide) (by rfl) cancellation
    · exact certifyPremiseFreeAtomStep context .supplyInductionStep
        .inductionStep .vertexSubsetInductionStep
          (by decide) (by rfl) step
    · exact certifyPremiseAwareStep context .deriveTubeResult
        [.ratioCalculation, .domainResult, .weitzResult,
          .baseCalculation, .recurrenceControl,
          .cancellationCalculation, .inductionStep]
        .tubeResult .multivariateTubeNonzero
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.vertex_subset_induction_establishes_multivariate_tube_nonvanishing
                (atomOfPremise context premises .ratioCalculation
                  .ratioIdentityCalculation (by simp) (by rfl))
                (atomOfPremise context premises .weitzResult
                  .weitzRatioResult (by simp) (by rfl))
                (atomOfPremise context premises .domainResult
                  .complexDomainResult (by simp) (by rfl))
                (atomOfPremise context premises .recurrenceControl
                  .recurrenceDomainControl (by simp) (by rfl))
                (atomOfPremise context premises .cancellationCalculation
                  .partitionCancellation (by simp) (by rfl))
                (atomOfPremise context premises .baseCalculation
                  .emptyGraphBase (by simp) (by rfl))
                (atomOfPremise context premises .inductionStep
                  .vertexSubsetInductionStep (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteGraphInductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.modelAndRatio, .complexInvariantDomain,
        .explicitCoordinateContraction, .regularTreeAndOptimality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact modelCertificate
    · exact domainCertificate
    · exact contractionCertificate
    · exact treeCertificate
  exact
    certifyRoute context .finiteGraphInduction finiteGraphInductionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem univariate_and_algorithmic_consequences_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndRatio)
    (treeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularTreeAndOptimality)
    (contractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .explicitCoordinateContraction)
    (domainCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexInvariantDomain)
    (inductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteGraphInduction)
    (construction :
      context.framework.UnivariateDomainConstructionCalculation)
    (bridge : context.framework.PatelRegtsApproximationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .univariateAndAlgorithmicConsequences := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        univariateAndAlgorithmicConsequencesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyUnivariateConstruction, .deriveSokalResult,
        .importInterpolationBridge, .deriveAlgorithmResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyUnivariateConstruction
        .univariateConstruction .univariateDomainConstruction
          (by decide) (by rfl) construction
    · exact certifyPremiseAwareStep context .deriveSokalResult
        [.tubeResult, .univariateConstruction]
        .sokalResult .sokalDomainResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.epsilon_exhaustion_produces_the_univariate_sokal_domain
                (atomOfPremise context premises .tubeResult
                  .multivariateTubeNonzero (by simp) (by rfl))
                (atomOfPremise context premises .univariateConstruction
                  .univariateDomainConstruction (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .importInterpolationBridge
        .interpolationBridge .externalInterpolationBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveAlgorithmResult
        [.sokalResult, .thresholdSetup, .interpolationBridge]
        .algorithmResult .polynomialTimeApproximation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.sokal_result_threshold_setup_and_bridge_yield_approximation
                (atomOfPremise context premises .sokalResult
                  .sokalDomainResult (by simp) (by rfl))
                (atomOfPremise context premises .thresholdSetup
                  .thresholdRegimeSetup (by simp) (by rfl))
                (atomOfPremise context premises .interpolationBridge
                  .externalInterpolationBridge (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          univariateAndAlgorithmicConsequencesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteGraphInduction, .modelAndRatio, .complexInvariantDomain,
        .explicitCoordinateContraction, .regularTreeAndOptimality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact inductionCertificate
    · exact modelCertificate
    · exact domainCertificate
    · exact contractionCertificate
    · exact treeCertificate
  exact
    certifyRoute context .univariateAndAlgorithmicConsequences
      univariateAndAlgorithmicConsequencesRoute
        (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem multivariate_limitation_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndRatio)
    (treeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularTreeAndOptimality)
    (contractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .explicitCoordinateContraction)
    (domainCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexInvariantDomain)
    (inductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteGraphInduction)
    (univariateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .univariateAndAlgorithmicConsequences)
    (counterexample :
      context.framework.MultivariateProductCounterexampleCalculation)
    (exclusion :
      context.framework.MultivariateCounterexampleExclusionBridge)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multivariateLimitationAndScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        multivariateLimitationAndScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCounterexampleCalculation,
        .supplyCounterexampleExclusionBridge,
        .deriveCounterexampleResult, .stateScopeAssessment,
        .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyCounterexampleCalculation .counterexampleCalculation
          .multivariateCounterexampleCalculation
            (by decide) (by rfl) counterexample
    · exact certifyPremiseFreeAtomStep context
        .supplyCounterexampleExclusionBridge
          .counterexampleExclusionBridge
          .multivariateCounterexampleExclusionBridge
            (by decide) (by rfl) exclusion
    · exact certifyPremiseAwareStep context .deriveCounterexampleResult
        [.sokalResult, .counterexampleCalculation,
          .counterexampleExclusionBridge]
        .counterexampleResult .multivariateCounterexampleResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.sokal_result_counterexample_and_exclusion_yield_limitation
                (atomOfPremise context premises .sokalResult
                  .sokalDomainResult (by simp) (by rfl))
                (atomOfPremise context premises .counterexampleCalculation
                  .multivariateCounterexampleCalculation (by simp) (by rfl))
                (atomOfPremise context premises
                  .counterexampleExclusionBridge
                    .multivariateCounterexampleExclusionBridge
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveScopeResult
        [.scopeAssessment] .scopeResult .scopeConclusion
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.paper_scope_keeps_zero_freeness_distinct_from_phase_and_endpoint
                (atomOfPremise context premises .scopeAssessment
                  .scopeAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          multivariateLimitationAndScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.univariateAndAlgorithmicConsequences, .finiteGraphInduction,
        .modelAndRatio, .complexInvariantDomain,
        .explicitCoordinateContraction, .regularTreeAndOptimality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact univariateCertificate
    · exact inductionCertificate
    · exact modelCertificate
    · exact domainCertificate
    · exact contractionCertificate
    · exact treeCertificate
  exact
    certifyRoute context .multivariateLimitationAndScope
      multivariateLimitationAndScopeRoute
        (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (graphSetup :
      context.framework.GraphSetupAt context.witnessGraph)
    (vertexInGraph :
      context.framework.vertexBelongsTo
        context.witnessVertex context.witnessGraph)
    (ratioCalculation : context.framework.RatioIdentityCalculation)
    (angularSetup :
      context.framework.smallMagnitudeAndAngleAt
        context.framework.selectedDegree context.framework.selectedMargin
          context.witnessGraph context.witnessAssignment)
    (angularInvariant : context.framework.AngularInvariantCalculation)
    (angularFinalBound : context.framework.AngularFinalBoundCalculation)
    (angularFinal :
      context.framework.AngularFinalCancellationCalculation)
    (thresholdSetup : context.framework.ThresholdSetup)
    (treeCalculation :
      context.framework.RegularTreeDynamicsCalculation)
    (bifurcationInput :
      context.framework.ParabolicBifurcationInput)
    (boundaryCalculation :
      context.framework.BoundaryZeroCalculation)
    (coordinateSelection :
      context.framework.CoordinateSelectionCalculation)
    (contraction : context.framework.UniformContractionCalculation)
    (domainConstruction :
      context.framework.ComplexInvariantDomainConstruction)
    (weitzCalculation :
      context.framework.WeitzOccupationRatioCalculation)
    (base : context.framework.EmptyGraphBaseCalculation)
    (controls :
      context.framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation :
      context.framework.PartitionCancellationCalculation)
    (inductionStep :
      context.framework.VertexSubsetInductionStepCalculation)
    (univariateConstruction :
      context.framework.UnivariateDomainConstructionCalculation)
    (interpolationBridge :
      context.framework.PatelRegtsApproximationBridge)
    (counterexample :
      context.framework.MultivariateProductCounterexampleCalculation)
    (counterexampleExclusion :
      context.framework.MultivariateCounterexampleExclusionBridge)
    (scopeAssessment : context.framework.ScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have model :=
    model_and_ratio_route_is_semantically_realized
      context graphSetup vertexInGraph ratioCalculation
  have angular :=
    angular_warmup_route_is_semantically_realized
      context model angularSetup angularInvariant angularFinalBound
        angularFinal
  have tree :=
    regular_tree_and_optimality_route_is_semantically_realized
      context thresholdSetup treeCalculation bifurcationInput
        boundaryCalculation
  have coordinate :=
    explicit_coordinate_contraction_route_is_semantically_realized
      context tree coordinateSelection contraction
  have domain :=
    complex_invariant_domain_route_is_semantically_realized
      context tree coordinate domainConstruction
  have induction :=
    finite_graph_induction_route_is_semantically_realized
      context model tree coordinate domain weitzCalculation base controls
        cancellation inductionStep
  have univariate :=
    univariate_and_algorithmic_consequences_route_is_semantically_realized
      context model tree coordinate domain induction univariateConstruction
        interpolationBridge
  have limitation :=
    multivariate_limitation_and_scope_route_is_semantically_realized
      context model tree coordinate domain induction univariate
        counterexample counterexampleExclusion scopeAssessment
  intro routeId
  cases routeId with
  | modelAndRatio => exact model
  | angularWarmup => exact angular
  | regularTreeAndOptimality => exact tree
  | explicitCoordinateContraction => exact coordinate
  | complexInvariantDomain => exact domain
  | finiteGraphInduction => exact induction
  | univariateAndAlgorithmicConsequences => exact univariate
  | multivariateLimitationAndScope => exact limitation

end SemanticContext

end PhysicsLogic.Papers.PetersRegts2017
