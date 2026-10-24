import PhysicsLogic.Papers.ForsterNelsonStephen1977
import PhysicsLogic.Papers.ForsterNelsonStephen1977.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Forster-Nelson-Stephen 1977
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ForsterNelsonStephen1977

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : FNSTypes) where
  framework : DynamicRGFramework T

namespace SemanticContext

variable {T : FNSTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .modelAInfraredSetup =>
      context.framework.InfraredRGSetup context.framework.modelA
  | .modelAShellCalculation =>
      context.framework.MomentumShellCalculation context.framework.modelA
  | .modelAVelocityScaling =>
      context.framework.ModelAVelocityScalingResult context.framework.modelA
  | .modelACalculation => context.framework.ModelACalculation
  | .modelAInfraredResults =>
      context.framework.recursionRelationsDerivedFor context.framework.modelA ∧
        context.framework.homogeneityLawDerivedFor context.framework.modelA ∧
          context.framework.couplingFlowsToGaussianFixedPointAboveTwoDimensions
              context.framework.modelA ∧
            context.framework.logarithmicApproachAtTwoDimensions
                context.framework.modelA ∧
              context.framework.stableNontrivialFixedPointBelowTwoDimensions
                  context.framework.modelA ∧
                context.framework.conventionalHydrodynamicScalingAboveTwoDimensions
                    context.framework.modelA ∧
                  context.framework.longTimeTailCorrectionsDerivedFor
                    context.framework.modelA ∧
                    context.framework.SelectedPrintedFiniteBandForcingAt ∧
                      context.framework.SelectedPrintedCriticalDimensionRegimesAt
  | .modelBForcing =>
      context.framework.forcingNonzeroAtZeroWaveNumber context.framework.modelB
  | .modelBCalculation => context.framework.ModelBCalculation
  | .modelBInfraredResults =>
      context.framework.stableGaussianFixedPointAboveFourDimensions
          context.framework.modelB ∧
        context.framework.stableNontrivialFixedPointBelowFourDimensions
            context.framework.modelB ∧
          context.framework.hydrodynamicsBreaksDownBelowFourDimensions
              context.framework.modelB ∧
            context.framework.anomalousEnergySpectrumBelowFourDimensions
              context.framework.modelB ∧
              context.framework.SelectedPrintedFiniteBandForcingAt ∧
                context.framework.SelectedPrintedCriticalDimensionRegimesAt
  | .modelCFiniteBand =>
      context.framework.ModelCUniversalitySetup
  | .modelCFlowCalculation => context.framework.ModelCFlowCalculation
  | .infraredClassBridge => context.framework.InfraredClassBridge
  | .modelCUniversality =>
      context.framework.modelC ≠ context.framework.modelA ∧
        context.framework.finiteShellEliminationRemovesConstantForcePart
            context.framework.modelC ∧
          context.framework.flowsIntoInfraredClassOf
              context.framework.modelC context.framework.modelA ∧
            context.framework.sameInfraredPredictions
              context.framework.modelC context.framework.modelA
                context.framework.infraredHydrodynamicRegime ∧
                context.framework.SelectedPrintedFiniteBandForcingAt
  | .hydrodynamicReduction =>
      context.framework.toHydrodynamicModeContext.HydrodynamicReductionAt
        context.framework.modelC context.framework.modelA
          context.framework.infraredHydrodynamicRegime
  | .broadFiniteBandExpectation =>
      context.framework.BroadFiniteBandUniversalityExpectation
  | .modelAGalileanInvariance =>
      context.framework.galileanInvariant context.framework.modelA
  | .modelASymmetryCalculation => context.framework.SymmetryCalculation
  | .modelAAllOrderResult =>
      context.framework.wardIdentityAvailableFor context.framework.modelA ∧
        context.framework.vertexRenormalizationVanishesInInfrared
            context.framework.modelA ∧
          context.framework.exponentResultValidToAllOrdersFor
            context.framework.modelA
  | .scopeAssessment => context.framework.ScopeAssessment
  | .qualifiedScope =>
      context.framework.perturbativeAnalysisNearSelectedFixedPointOnly
          context.framework.modelB ∧
        ¬context.framework.exponentResultValidToAllOrdersFor
            context.framework.modelB ∧
          ¬context.framework.ultravioletTurbulenceControlledByInfraredExpansion
            context.framework.modelB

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
The velocity-scaling atom retains FNS's selected equation-(3.9) component
formula in addition to the generic shared scaling endpoint.
-/
theorem velocity_scaling_atom_retains_equation_three_nine
    (context : SemanticContext T)
    (scaling : context.interpretAtom .modelAVelocityScaling) :
    context.framework.EquationThreeNineVelocityCorrelationFormulaAt
      context.framework.modelA := by
  change context.framework.ModelAVelocityScalingResult
    context.framework.modelA at scaling
  exact
    context.framework
      |>.model_a_velocity_scaling_result_retains_equation_three_nine
        context.framework.modelA scaling

private theorem atomClaim
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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

theorem dynamic_rg_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.InfraredRGSetup context.framework.modelA)
    (calculation :
      context.framework.MomentumShellCalculation context.framework.modelA) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dynamicRGConstruction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom constructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelASetup, .supplyShellCalculation,
        .establishVelocityScaling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelASetup
        .modelASetup .modelAInfraredSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyShellCalculation
        .shellCalculation .modelAShellCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .establishVelocityScaling
        [.modelASetup, .shellCalculation] .velocityScaling
          .modelAVelocityScaling (by decide) (by rfl) fun premises =>
            context.framework
              |>.shell_elimination_and_rescaling_establish_velocity_scaling_with_equation_three_nine
                context.framework.modelA
                  (atomOfPremise context premises .modelASetup
                    .modelAInfraredSetup (by simp) (by rfl))
                  (atomOfPremise context premises .shellCalculation
                    .modelAShellCalculation (by simp) (by rfl))
  exact certifyIndependentRoute context .dynamicRGConstruction
    constructionRoute (by rfl) (by rfl)
      stepsSound (by rfl) (by rfl) (by rfl)

theorem model_a_infrared_route_is_semantically_realized
    (context : SemanticContext T)
    (base :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dynamicRGConstruction)
    (calculation : context.framework.ModelACalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAInfrared := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modelARoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyModelACalculation, .deriveModelAResults]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyModelACalculation
        .modelACalculation .modelACalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveModelAResults
        [.velocityScaling, .modelACalculation] .modelAResults
          .modelAInfraredResults (by decide) (by rfl) fun premises =>
            context.framework
              |>.model_a_recursion_flow_controls_long_distance_long_time_behavior
                (atomOfPremise context premises .velocityScaling
                  .modelAVelocityScaling (by simp) (by rfl)).1
                (atomOfPremise context premises .modelACalculation
                  .modelACalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dynamicRGConstruction] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact base
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .modelAInfrared modelARoute
        (by rfl) (by decide) dependencies
          stepsSound (by rfl) (by rfl) (by rfl)

theorem model_b_infrared_route_is_semantically_realized
    (context : SemanticContext T)
    (forcing :
      context.framework.forcingNonzeroAtZeroWaveNumber
        context.framework.modelB)
    (calculation : context.framework.ModelBCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelBInfrared := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modelBRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelBForcing, .supplyModelBCalculation,
        .deriveModelBResults]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelBForcing
        .modelBForcing .modelBForcing (by decide) (by rfl) forcing
    · exact certifyPremiseFreeAtomStep context .supplyModelBCalculation
        .modelBCalculation .modelBCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveModelBResults
        [.modelBForcing, .modelBCalculation] .modelBResults
          .modelBInfraredResults (by decide) (by rfl) fun premises =>
            context.framework
              |>.model_b_forcing_has_distinct_four_dimensional_infrared_threshold
                (atomOfPremise context premises .modelBForcing
                  .modelBForcing (by simp) (by rfl))
                (atomOfPremise context premises .modelBCalculation
                  .modelBCalculation (by simp) (by rfl))
  exact certifyIndependentRoute context .modelBInfrared modelBRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem model_c_universality_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ModelCUniversalitySetup)
    (calculation : context.framework.ModelCFlowCalculation)
    (bridge : context.framework.InfraredClassBridge)
    (expectation :
      context.framework.BroadFiniteBandUniversalityExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelCUniversality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modelCRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelCFiniteBand, .supplyModelCFlowCalculation,
        .stateClassBridge, .deriveModelCUniversality,
          .retainBroadFiniteBandExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelCFiniteBand
        .modelCFiniteBand .modelCFiniteBand (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyModelCFlowCalculation .modelCFlowCalculation
          .modelCFlowCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateClassBridge
        .classBridge .infraredClassBridge (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveModelCUniversality
        [.modelCFiniteBand, .modelCFlowCalculation, .classBridge]
          .modelCUniversality .modelCUniversality
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.finite_band_model_c_shares_model_a_infrared_predictions
                  (atomOfPremise context premises .modelCFiniteBand
                    .modelCFiniteBand (by simp) (by rfl))
                  (atomOfPremise context premises .modelCFlowCalculation
                    .modelCFlowCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .classBridge
                    .infraredClassBridge (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .retainBroadFiniteBandExpectation .broadFiniteBandExpectation
          .broadFiniteBandExpectation (by decide) (by rfl) expectation
  exact certifyIndependentRoute context .modelCUniversality modelCRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem hydrodynamic_slow_mode_route_is_semantically_realized
    (context : SemanticContext T)
    (construction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dynamicRGConstruction)
    (modelC :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelCUniversality) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicSlowModes := by
  have stepsSound :
      argument.StepsSound
        context.interpretAtom hydrodynamicSlowModeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveHydrodynamicReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .deriveHydrodynamicReduction
      [.modelASetup, .modelCUniversality] .hydrodynamicReduction
        .hydrodynamicReduction (by decide) (by rfl) fun premises =>
          context.framework
            |>.model_a_setup_and_model_c_result_realize_hydrodynamic_reduction
              (atomOfPremise context premises .modelASetup
                .modelAInfraredSetup (by simp) (by rfl))
              (let result := atomOfPremise context premises
                .modelCUniversality .modelCUniversality
                  (by simp) (by rfl)
               ⟨result.1, result.2.1, result.2.2.1,
                result.2.2.2.1⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dynamicRGConstruction, .modelCUniversality] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact construction
    · exact modelC
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .hydrodynamicSlowModes
        hydrodynamicSlowModeRoute (by rfl) (by decide) dependencies
          stepsSound (by rfl) (by rfl) (by rfl)

theorem galilean_ward_identity_route_is_semantically_realized
    (context : SemanticContext T)
    (galilean :
      context.framework.galileanInvariant context.framework.modelA)
    (calculation : context.framework.SymmetryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .galileanWardIdentity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom symmetryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGalileanInvariance, .supplySymmetryCalculation,
        .deriveAllOrderResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGalileanInvariance
        .galileanInvariance .modelAGalileanInvariance
          (by decide) (by rfl) galilean
    · exact certifyPremiseFreeAtomStep context .supplySymmetryCalculation
        .symmetryCalculation .modelASymmetryCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveAllOrderResult
        [.galileanInvariance, .symmetryCalculation] .allOrderResult
          .modelAAllOrderResult (by decide) (by rfl) fun premises =>
            context.framework
              |>.galilean_ward_identity_supports_model_a_all_order_exponent
                (atomOfPremise context premises .galileanInvariance
                  .modelAGalileanInvariance (by simp) (by rfl))
                (atomOfPremise context premises .symmetryCalculation
                  .modelASymmetryCalculation (by simp) (by rfl))
  exact certifyIndependentRoute context .galileanWardIdentity symmetryRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment (by decide) (by rfl) scope
    · exact certifyPremiseAwareStep context .retainQualifiedScope
        [.scopeAssessment] .qualifiedScope .qualifiedScope
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.model_b_and_ultraviolet_claims_retain_paper_scope
                (atomOfPremise context premises .scopeAssessment
                  .scopeAssessment (by simp) (by rfl))
  exact certifyIndependentRoute context .scope scopeRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (construction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dynamicRGConstruction)
    (modelA :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAInfrared)
    (modelB :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelBInfrared)
    (modelC :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelCUniversality)
    (hydrodynamic :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .hydrodynamicSlowModes)
    (symmetry :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .galileanWardIdentity)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.ForsterNelsonStephen1977
