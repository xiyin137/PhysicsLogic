import PhysicsLogic.Papers.Prandtl1904.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Prandtl 1904

Independent ledgers retain the singular boundary-layer reduction, the
qualified separation argument, the separately controlled suction
intervention, and the full source-scoped assessment. Countermodels distinguish
small viscosity, inviscid solutions, vorticity evolution, local path scope,
separation, qualitative visualization, and performed causal interventions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Prandtl1904

open PhysicsLogic.Logic

namespace Fidelity

open scoped Topology

def boundaryReductionDependencySteps : List StepId :=
  [.deriveBoundaryReduction, .deriveRegimeSplit,
    .stateSmallViscositySetup, .supplyRegimeCalculation,
    .retainBoundaryReductionScope, .supplyBoundaryReduction]

def separationDependencySteps : List StepId :=
  [.deriveSeparationResult, .deriveBoundaryReduction, .deriveRegimeSplit,
    .stateSmallViscositySetup, .supplyRegimeCalculation,
    .retainBoundaryReductionScope, .supplyBoundaryReduction,
    .deriveVorticityResult, .supplyVorticityCalculation,
    .supplySeparationCalculation, .deriveDirectedPressureRise,
    .stateSeparationInterpretation,
    .retainSeparationScope]

def suctionDependencySteps : List StepId :=
  [.deriveSuctionResult, .supplySuctionObservation,
    .stateSuctionMediation, .stateSuctionExplanationBridge]

def qualifiedResultDependencySteps : List StepId :=
  [.deriveQualifiedResult, .assembleCompleteResult, .deriveRegimeSplit,
    .stateSmallViscositySetup, .supplyRegimeCalculation,
    .deriveVorticityResult, .supplyVorticityCalculation,
    .deriveBoundaryReduction, .retainBoundaryReductionScope,
    .supplyBoundaryReduction, .deriveFlatPlateResult,
    .supplyFlatPlateCalculation, .deriveSeparationResult,
    .supplySeparationCalculation, .deriveDirectedPressureRise,
    .stateSeparationInterpretation,
    .retainSeparationScope, .deriveCoupledLimitResult,
    .supplyCoupledLimitCalculation, .deriveVisualizationResult,
    .stateVisualizationSetup, .supplyVisualizationCalculation,
    .retainVisualizationScope, .deriveSuctionResult,
    .supplySuctionObservation, .stateSuctionMediation,
    .stateSuctionExplanationBridge, .retainEpistemicScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .boundaryReduction,
     expectedSteps := boundaryReductionDependencySteps },
   { claim := .directedPressureRise,
     expectedSteps :=
       [.deriveDirectedPressureRise, .deriveBoundaryReduction,
        .deriveRegimeSplit, .stateSmallViscositySetup,
        .supplyRegimeCalculation, .retainBoundaryReductionScope,
        .supplyBoundaryReduction, .deriveVorticityResult,
        .supplyVorticityCalculation, .supplySeparationCalculation] },
   { claim := .separationResult,
     expectedSteps := separationDependencySteps },
   { claim := .suctionResult, expectedSteps := suctionDependencySteps },
   { claim := .qualifiedResult,
     expectedSteps := qualifiedResultDependencySteps },
   { claim := .coupledLimitResult,
     expectedSteps :=
       [.deriveCoupledLimitResult, .deriveSeparationResult, .deriveBoundaryReduction,
        .deriveRegimeSplit, .stateSmallViscositySetup, .supplyRegimeCalculation,
        .retainBoundaryReductionScope, .supplyBoundaryReduction, .deriveVorticityResult,
        .supplyVorticityCalculation, .supplySeparationCalculation,
        .deriveDirectedPressureRise, .stateSeparationInterpretation,
        .retainSeparationScope,
        .supplyCoupledLimitCalculation] },
   { claim := .flatPlateResult,
     expectedSteps :=
       [.deriveFlatPlateResult, .deriveBoundaryReduction, .deriveRegimeSplit,
        .stateSmallViscositySetup, .supplyRegimeCalculation, .retainBoundaryReductionScope,
        .supplyBoundaryReduction, .supplyFlatPlateCalculation] },
   { claim := .completeResult,
     expectedSteps :=
       [.assembleCompleteResult, .deriveRegimeSplit, .stateSmallViscositySetup,
        .supplyRegimeCalculation, .deriveVorticityResult, .supplyVorticityCalculation,
        .deriveBoundaryReduction, .retainBoundaryReductionScope, .supplyBoundaryReduction,
        .deriveFlatPlateResult, .supplyFlatPlateCalculation, .deriveSeparationResult,
        .supplySeparationCalculation, .deriveDirectedPressureRise,
        .stateSeparationInterpretation,
        .retainSeparationScope, .deriveCoupledLimitResult, .supplyCoupledLimitCalculation,
        .deriveVisualizationResult, .stateVisualizationSetup,
        .supplyVisualizationCalculation, .retainVisualizationScope, .deriveSuctionResult,
        .supplySuctionObservation, .stateSuctionMediation, .stateSuctionExplanationBridge] },
   { claim := .regimeSplit,
     expectedSteps :=
       [.deriveRegimeSplit, .stateSmallViscositySetup, .supplyRegimeCalculation] },
   { claim := .vorticityResult,
     expectedSteps :=
       [.deriveVorticityResult, .deriveRegimeSplit, .stateSmallViscositySetup,
        .supplyRegimeCalculation, .supplyVorticityCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .boundaryReduction,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .directedPressureRise,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .separationResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation,
         .paperDerivation, .interpretiveInference, .openObligation] },
   { claim := .suctionResult,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .interpretiveInference] },
   { claim := .qualifiedResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation,
         .paperDerivation, .interpretiveInference, .openObligation,
         .deformationArgument] },
   { claim := .coupledLimitResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation, .paperDerivation,
        .interpretiveInference, .openObligation, .deformationArgument] },
   { claim := .flatPlateResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation, .paperDerivation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation, .paperDerivation,
        .interpretiveInference, .openObligation, .deformationArgument] },
   { claim := .regimeSplit,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .vorticityResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .controlledApproximation, .paperDerivation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .smallViscosityRegime, expectedRoutes := [] },
   { route := .boundaryVorticity,
     expectedRoutes := [.smallViscosityRegime] },
   { route := .boundaryLayerReduction,
     expectedRoutes := [.smallViscosityRegime] },
   { route := .flatPlateDrag,
     expectedRoutes := [.boundaryLayerReduction] },
   { route := .flowSeparation,
     expectedRoutes := [.boundaryLayerReduction, .boundaryVorticity] },
   { route := .coupledSingularLimit,
     expectedRoutes := [.flowSeparation] },
   { route := .qualitativeVisualization,
     expectedRoutes := [.coupledSingularLimit] },
   { route := .suctionIntervention, expectedRoutes := [] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.smallViscosityRegime, .boundaryVorticity,
         .boundaryLayerReduction, .flatPlateDrag, .flowSeparation,
         .coupledSingularLimit, .qualitativeVisualization,
         .suctionIntervention] }]

inductive BoundaryId where
  | smallViscosityNotGloballyNegligible
  | inviscidSolutionNotSelectedViscousLimit
  | initialIrrotationalityNotDynamicalPreservation
  | wallAdherenceNotShortSurfacePathScope
  | tangentialWallAdherenceNotNormalImpermeability
  | wallAdherenceNotOuterVelocityRecovery
  | wallMatchingNotStationarySurface
  | coordinatePressureGradientNotFlowDirectedRise
  | adversePressureNotAutomaticSeparation
  | vanishingThicknessNotUniformInviscidVelocity
  | qualitativeRecordNotQuantitativeAccuracy
  | availableInterventionNotPerformedIntervention
  | smallViscosityNotDiscardedTermControl
  | smallPressureVariationNotPressureGradientMatching
  | controlledFullFlowNotExactReducedEquation
  | uniformVelocityAccuracyNotWallForceAccuracy
deriving DecidableEq, Repr

open BoundaryLayerFramework

noncomputable def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .uniformVelocityAccuracyNotWallForceAccuracy =>
      PaperFidelity.Separates WallForceSensitivity.RetainedVelocityAccuracyControl
        (|(WallForceSensitivity.wall (1 / 100)).oneFaceDrag -
          (WallForceSensitivity.wall 0).oneFaceDrag| ≤ 1)
  | .smallViscosityNotDiscardedTermControl =>
      PaperFidelity.Separates
        ((0 : Real) < (1 / 10 : Real) ^ 2 ∧ (1 / 10 : Real) ^ 2 < 1)
        (|(1 / 10 : Real) ^ 2 *
          PhysicsLogic.Framework.BoundaryLayerFieldReduction.dxx (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.rapidStreamwiseProfile (1 / 10)) 0 0 0| ≤
            (1 / 10 : Real) ^ 2)
  | .smallPressureVariationNotPressureGradientMatching =>
      PaperFidelity.Separates
        (∀ x y, y ∈ Set.Icc (0 : Real) (1 / 10) ->
          |PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingPressure (1 / 10) 0 x y -
            PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingEdgePressure (1 / 10) x| ≤ (1 / 10 : Real) ^ 2)
        (∀ x y, y ∈ Set.Icc (0 : Real) (1 / 10) ->
          |PhysicsLogic.Framework.BoundaryLayerFieldReduction.dx (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingPressure (1 / 10)) 0 x y -
            deriv (PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.oscillatingEdgePressure (1 / 10)) x| ≤ (1 / 10 : Real) ^ 2)
  | .controlledFullFlowNotExactReducedEquation =>
      PaperFidelity.Separates
        ((PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.harmonicPotentialFlow (1 / 10)).NonvacuousControlledReductionAt
          0 0 (1 / 10) (2 * (1 / 10 : Real) ^ 2))
        ((PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.harmonicPotentialFlow (1 / 10)).retainedTangentialResidual
          0 0 (1 / 10) = 0)
  | .smallViscosityNotGloballyNegligible =>
      PaperFidelity.Separates
        Countermodels.prandtlFrictionContrastReadout.HasSmallFrictionLayerContrastAt
        Countermodels.prandtlFrictionContrastReadout.HasGloballyNegligibleFrictionAt
  | .inviscidSolutionNotSelectedViscousLimit =>
      PaperFidelity.Separates
        Countermodels.inviscidSolutionWithWallSlip.SolvesInviscidEquationAt
        Countermodels.inviscidSolutionWithWallSlip.IsSelectedByZeroViscosityLimitAt
  | .initialIrrotationalityNotDynamicalPreservation =>
      PaperFidelity.Separates
        (Countermodels.HasAdmissibleIrrotationalInitialFlowAt
            Countermodels.irrotationalFlowWithBoundaryVorticity ∧
          Countermodels.HasBoundaryGeneratedVorticityAt
            Countermodels.irrotationalFlowWithBoundaryVorticity)
        (Countermodels.PreservesIrrotationalFlowAt
          Countermodels.irrotationalFlowWithBoundaryVorticity)
  | .wallAdherenceNotShortSurfacePathScope =>
      PaperFidelity.Separates
        (Countermodels.ThinLayerPathScopeReadout.HasSmallViscosityAndWallAdherenceAt
          Countermodels.smallViscosityAndWallAdherenceWithoutShortSurfacePath)
        (Countermodels.ThinLayerPathScopeReadout.HasShortSurfacePathScopeAt
          Countermodels.smallViscosityAndWallAdherenceWithoutShortSurfacePath)
  | .tangentialWallAdherenceNotNormalImpermeability =>
      PaperFidelity.Separates
        (Countermodels.prandtlTangentialWallMatchingWithPenetration.HasWallTangentialMatchingAt ∧
          Countermodels.prandtlTangentialWallMatchingWithPenetration.HasOuterTangentialMatchingAt)
        Countermodels.prandtlTangentialWallMatchingWithPenetration.HasWallNormalMatchingAt
  | .wallAdherenceNotOuterVelocityRecovery =>
      PaperFidelity.Separates
        (Countermodels.prandtlWallMatchingWithoutOuterRecovery.HasWallTangentialMatchingAt ∧
          Countermodels.prandtlWallMatchingWithoutOuterRecovery.HasWallNormalMatchingAt)
        Countermodels.prandtlWallMatchingWithoutOuterRecovery.HasOuterTangentialMatchingAt
  | .wallMatchingNotStationarySurface =>
      PaperFidelity.Separates
        Countermodels.prandtlMovingWallWithOuterRecovery.HasVelocityBoundaryConditionsAt
        Countermodels.prandtlMovingWallWithOuterRecovery.HasStationaryWallAt
  | .coordinatePressureGradientNotFlowDirectedRise =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveCoordinatePressureGradientAt
            Countermodels.reversedFlowWithPositiveCoordinatePressureGradient ∧
          Countermodels.HasConsistentFlowDirectedPressureProbeAt
            Countermodels.reversedFlowWithPositiveCoordinatePressureGradient)
        (Countermodels.HasFlowDirectedAdversePressureRiseAt
          Countermodels.reversedFlowWithPositiveCoordinatePressureGradient)
  | .adversePressureNotAutomaticSeparation =>
      PaperFidelity.Separates
        (Countermodels.HasAdversePressureRiseAt
          Countermodels.adversePressureWithoutSeparation)
        (Countermodels.HasZeroWallShearSeparationAt
          Countermodels.adversePressureWithoutSeparation)
  | .vanishingThicknessNotUniformInviscidVelocity =>
      PaperFidelity.Separates
        (SingularLayerLimit.ShrinkingPhysicalLayerFamily 1)
        (TendstoUniformlyOn (SingularLayerLimit.profile 1) (fun _ => 1)
          (𝓝[>] 0) (Set.Ioi 0))
  | .qualitativeRecordNotQuantitativeAccuracy =>
      PaperFidelity.Separates
        (Countermodels.HasQualitativeStreamlineRecordAt
          Countermodels.qualitativeStreamlineWithoutNumericalAccuracy)
        (Countermodels.IsQuantitativelyAccurateAt
          Countermodels.qualitativeStreamlineWithoutNumericalAccuracy)
  | .availableInterventionNotPerformedIntervention =>
      PaperFidelity.Separates
        (PhysicsLogic.Paradigm.Causality.Countermodels.availableButUnperformed
          |>.InterventionallyInfluencesAt .selected .selected .selected)
        (PhysicsLogic.Paradigm.Causality.Countermodels.availableButUnperformed
          |>.PerformedInterventionallyInfluencesAt
            .selected .selected .selected)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | uniformVelocityAccuracyNotWallForceAccuracy =>
      exact WallForceSensitivity.uniform_velocity_accuracy_does_not_control_the_actual_wall_force
  | smallViscosityNotDiscardedTermControl =>
      have actual := PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.small_viscosity_does_not_control_discarded_streamwise_diffusion
        (epsilon := (1 / 10 : Real)) (by norm_num) (by norm_num)
      refine ⟨⟨actual.1, actual.2.1⟩, ?_⟩
      rw [actual.2.2]
      norm_num
  | smallPressureVariationNotPressureGradientMatching =>
      have actual := PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.uniformly_small_pressure_variation_can_have_order_one_gradient_mismatch
        (epsilon := (1 / 10 : Real)) (by norm_num)
      refine ⟨fun x y point => actual.1 0 x y point, ?_⟩
      intro gradients
      have atWall := gradients 0 0 (by norm_num)
      rw [actual.2] at atWall
      norm_num at atWall
  | controlledFullFlowNotExactReducedEquation =>
      exact PhysicsLogic.Framework.BoundaryLayerFieldReduction.Countermodels.exact_full_flow_can_have_a_controlled_but_nonzero_reduced_residual
        (epsilon := (1 / 10 : Real)) (by norm_num)
  | smallViscosityNotGloballyNegligible =>
      exact
        Countermodels.small_viscosity_does_not_make_viscous_effects_globally_negligible
  | inviscidSolutionNotSelectedViscousLimit =>
      exact
        Countermodels.solving_inviscid_equations_does_not_select_the_viscous_limit
  | initialIrrotationalityNotDynamicalPreservation =>
      obtain ⟨initial, generated, notPreserved⟩ :=
        Countermodels.irrotational_admissibility_does_not_imply_dynamical_preservation
      exact ⟨⟨initial, generated⟩, notPreserved⟩
  | wallAdherenceNotShortSurfacePathScope =>
      obtain ⟨wall, _longPath, notShort⟩ :=
        Countermodels.small_viscosity_and_wall_adherence_do_not_supply_short_surface_path_scope
      exact ⟨wall, notShort⟩
  | tangentialWallAdherenceNotNormalImpermeability =>
      obtain ⟨tangential, outer, notNormal⟩ :=
        Countermodels.tangential_wall_adherence_does_not_prevent_normal_penetration
      exact ⟨⟨tangential, outer⟩, notNormal⟩
  | wallAdherenceNotOuterVelocityRecovery =>
      obtain ⟨tangential, normal, notOuter⟩ :=
        Countermodels.wall_adherence_does_not_supply_outer_velocity_recovery
      exact ⟨⟨tangential, normal⟩, notOuter⟩
  | wallMatchingNotStationarySurface =>
      exact Countermodels.prandtl_wall_matching_does_not_require_a_stationary_surface
  | coordinatePressureGradientNotFlowDirectedRise =>
      obtain ⟨gradient, probe, notDirected⟩ :=
        Countermodels.positive_coordinate_pressure_gradient_need_not_rise_along_reversed_flow
      exact ⟨⟨gradient, probe⟩, notDirected⟩
  | adversePressureNotAutomaticSeparation =>
      exact Countermodels.adverse_pressure_rise_need_not_be_sufficient_for_separation
  | vanishingThicknessNotUniformInviscidVelocity =>
      exact Countermodels.vanishing_thickness_does_not_supply_uniform_inviscid_velocity
  | qualitativeRecordNotQuantitativeAccuracy =>
      exact Countermodels.qualitative_streamline_picture_is_not_quantitative_prediction
  | availableInterventionNotPerformedIntervention =>
      exact
        Countermodels.available_suction_intervention_does_not_establish_performance

theorem fidelity_certificate
    {T : Prandtl1904Types}
    (context : SemanticContext T)
    (viscosity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallViscosityRegime)
    (vorticity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryVorticity)
    (reduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryLayerReduction)
    (plate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateDrag)
    (separation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flowSeparation)
    (limit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coupledSingularLimit)
    (visualization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualitativeVisualization)
    (suction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suctionIntervention)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | smallViscosityRegime => exact viscosity
  | boundaryVorticity => exact vorticity
  | boundaryLayerReduction => exact reduction
  | flatPlateDrag => exact plate
  | flowSeparation => exact separation
  | coupledSingularLimit => exact limit
  | qualitativeVisualization => exact visualization
  | suctionIntervention => exact suction
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Prandtl1904
