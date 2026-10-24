import PhysicsLogic.Logic.Semantics
import PhysicsLogic.Papers.Prandtl1904
import PhysicsLogic.Papers.Prandtl1904.SourceMap

/-!
# Semantic Coverage for Prandtl 1904

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Prandtl1904

open PhysicsLogic.Logic

structure SemanticContext (T : Prandtl1904Types) where
  framework : BoundaryLayerFramework T

namespace SemanticContext

variable {T : Prandtl1904Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .smallViscosityProblemSetup =>
      context.framework.SmallViscosityProblemSetup
  | .smallViscosityRegimeCalculation =>
      context.framework.SmallViscosityRegimeCalculation
  | .establishedRegimeSplit => context.framework.EstablishedRegimeSplit
  | .vorticityAndAccumulationCalculation =>
      context.framework.VorticityAndAccumulationCalculation
  | .establishedVorticityAndAccumulation =>
      context.framework.EstablishedVorticityAndAccumulation
  | .boundaryLayerSurfacePathScope =>
      context.framework.BoundaryLayerSurfacePathScope
  | .boundaryLayerReductionCalculation =>
      context.framework.BoundaryLayerReductionCalculation
  | .establishedBoundaryLayerReduction =>
      context.framework.EstablishedBoundaryLayerReduction
  | .steadyPlanarBoundaryLayerEquationFormula =>
      context.framework.SteadyPlanarBoundaryLayerEquationFormulaAt
  | .flatPlateCalculation => context.framework.FlatPlateCalculation
  | .establishedFlatPlateResult =>
      context.framework.EstablishedFlatPlateResult
  | .separationCalculation => context.framework.SeparationCalculation
  | .directedAdversePressureRise =>
      context.framework.adversePressureRiseAt
        context.framework.outerPressureProfile
          context.framework.solidBoundary
            context.framework.separationRegime
  | .separationEnergyInterpretation =>
      context.framework.SeparationEnergyInterpretation
  | .separationThresholdScope =>
      context.framework.SeparationThresholdScope
  | .establishedSeparationResult =>
      context.framework.EstablishedSeparationResult
  | .coupledDescriptionAndLimitCalculation =>
      context.framework.CoupledDescriptionAndLimitCalculation
  | .establishedCoupledDescriptionAndLimit =>
      context.framework.EstablishedCoupledDescriptionAndLimit
  | .visualizationSetup => context.framework.VisualizationSetup
  | .qualitativeVisualizationCalculation =>
      context.framework.QualitativeVisualizationCalculation
  | .visualizationScopeAssessment =>
      context.framework.VisualizationScopeAssessment
  | .establishedQualitativeVisualization =>
      context.framework.EstablishedQualitativeVisualization
  | .visualizationEvidenceAssessment =>
      context.framework.VisualizationEvidenceAssessment
  | .visualizationModelSupport =>
      context.framework.VisualizationModelSupport
  | .controlledSuctionObservation =>
      context.framework.ControlledSuctionObservation
  | .suctionMediation => context.framework.SuctionMediation
  | .suctionExplanationBridge => context.framework.SuctionExplanationBridge
  | .establishedSuctionIntervention =>
      context.framework.EstablishedSuctionIntervention
  | .suctionEvidenceAssessment => context.framework.SuctionEvidenceAssessment
  | .suctionModelDiscrimination =>
      context.framework.SuctionModelDiscrimination
  | .completePaperResult => context.framework.CompletePaperResult
  | .epistemicScopeAssessment => context.framework.EpistemicScopeAssessment
  | .qualifiedCompletePaperResult =>
      context.framework.QualifiedCompletePaperResult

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
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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

theorem small_viscosity_regime_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (calculation : context.framework.SmallViscosityRegimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallViscosityRegime := by
  have stepsSound :
      argument.StepsSound context.interpretAtom regimeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSmallViscositySetup, .supplyRegimeCalculation,
        .deriveRegimeSplit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSmallViscositySetup
        .smallViscositySetup .smallViscosityProblemSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyRegimeCalculation
        .regimeCalculation .smallViscosityRegimeCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRegimeSplit
          [.smallViscositySetup, .regimeCalculation]
          .regimeSplit (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .smallViscositySetup
          .smallViscosityProblemSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .regimeCalculation
          .smallViscosityRegimeCalculation (by simp) (by rfl)
      exact atomClaim context .regimeSplit .establishedRegimeSplit
        (by rfl)
          (context.framework
            |>.small_viscosity_requires_bulk_and_boundary_regime_split
              selectedSetup selectedCalculation)
  exact certifyRoute context .smallViscosityRegime regimeRoute (by rfl)
    (by
      change routedArgument.RoutesSemanticallyCertified
        context.interpretAtom []
      intro routeId routeMem
      simp at routeMem)
    stepsSound
      (by rfl) (by rfl) (by rfl)

theorem boundary_vorticity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (calculation : context.framework.VorticityAndAccumulationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryVorticity := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vorticityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom vorticityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVorticityCalculation, .deriveVorticityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyVorticityCalculation
        .vorticityCalculation .vorticityAndAccumulationCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVorticityResult
          [.regimeSplit, .vorticityCalculation]
          .vorticityResult (by decide) (by decide)
      intro premises
      have selectedRegime :=
        atomOfPremiseIn context premises .regimeSplit
          .establishedRegimeSplit (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .vorticityCalculation
          .vorticityAndAccumulationCalculation (by simp) (by rfl)
      exact atomClaim context .vorticityResult
        .establishedVorticityAndAccumulation (by rfl)
          (context.framework
            |>.boundary_vorticity_and_cyclic_accumulation_survive_small_viscosity
              selectedRegime selectedCalculation)
  exact certifyRoute context .boundaryVorticity
    vorticityRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem boundary_layer_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (scope : context.framework.BoundaryLayerSurfacePathScope)
    (calculation : context.framework.BoundaryLayerReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryLayerReduction := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds boundaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom boundaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainBoundaryReductionScope, .supplyBoundaryReduction,
        .deriveBoundaryReduction, .retainBoundaryEquationFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .retainBoundaryReductionScope .boundaryReductionScope
          .boundaryLayerSurfacePathScope
          (by decide) (by rfl) scope
    · exact certifyPremiseFreeAtomStep context .supplyBoundaryReduction
        .boundaryReductionCalculation .boundaryLayerReductionCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBoundaryReduction
          [.regimeSplit, .boundaryReductionScope,
            .boundaryReductionCalculation]
          .boundaryReduction (by decide) (by decide)
      intro premises
      have selectedRegime :=
        atomOfPremiseIn context premises .regimeSplit
          .establishedRegimeSplit (by simp) (by rfl)
      have selectedScope :=
        atomOfPremiseIn context premises .boundaryReductionScope
          .boundaryLayerSurfacePathScope (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .boundaryReductionCalculation
          .boundaryLayerReductionCalculation (by simp) (by rfl)
      exact atomClaim context .boundaryReduction
        .establishedBoundaryLayerReduction (by rfl)
          (context.framework
            |>.wall_adherence_and_scaling_yield_reduced_boundary_equations
              selectedRegime selectedScope selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainBoundaryEquationFormula
          [.boundaryReduction] .boundaryEquationFormula
          (by decide) (by decide)
      intro premises
      have selectedReduction :=
        atomOfPremiseIn context premises .boundaryReduction
          .establishedBoundaryLayerReduction (by simp) (by rfl)
      exact atomClaim context .boundaryEquationFormula
        .steadyPlanarBoundaryLayerEquationFormula (by rfl)
          (context.framework
            |>.established_boundary_layer_reduction_retains_steady_planar_equations
              selectedReduction)
  exact certifyRoute context .boundaryLayerReduction
    boundaryRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem flat_plate_drag_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (calculation : context.framework.FlatPlateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateDrag := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flatPlateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryLayerReduction, .smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact boundaryCertificate
    · exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom flatPlateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyFlatPlateCalculation, .deriveFlatPlateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyFlatPlateCalculation
        .flatPlateCalculation .flatPlateCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFlatPlateResult
          [.boundaryReduction, .flatPlateCalculation]
          .flatPlateResult (by decide) (by decide)
      intro premises
      have selectedBoundary :=
        atomOfPremiseIn context premises .boundaryReduction
          .establishedBoundaryLayerReduction (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .flatPlateCalculation
          .flatPlateCalculation (by simp) (by rfl)
      exact atomClaim context .flatPlateResult .establishedFlatPlateResult
        (by rfl)
          (context.framework
            |>.similarity_reduction_and_numerical_input_establish_flat_plate_drag
              selectedBoundary selectedCalculation)
  exact certifyRoute context .flatPlateDrag
    flatPlateRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem flow_separation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (calculation : context.framework.SeparationCalculation)
    (scope : context.framework.SeparationInterpretationAndScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flowSeparation := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have vorticityCertificate :=
    boundary_vorticity_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds separationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryLayerReduction, .boundaryVorticity,
        .smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact boundaryCertificate
    · exact vorticityCertificate
    · exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom separationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySeparationCalculation, .deriveDirectedPressureRise,
        .stateSeparationInterpretation, .retainSeparationScope,
        .deriveSeparationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplySeparationCalculation .separationCalculation
          .separationCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDirectedPressureRise
          [.boundaryReduction, .vorticityResult, .separationCalculation]
          .directedPressureRise (by decide) (by decide)
      intro premises
      have selectedBoundary :=
        atomOfPremiseIn context premises .boundaryReduction
          .establishedBoundaryLayerReduction (by simp) (by rfl)
      have selectedVorticity :=
        atomOfPremiseIn context premises .vorticityResult
          .establishedVorticityAndAccumulation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .separationCalculation
          .separationCalculation (by simp) (by rfl)
      exact atomClaim context .directedPressureRise
        .directedAdversePressureRise (by rfl)
          (context.framework
            |>.boundary_vorticity_and_calculation_derive_flow_directed_pressure_rise
              selectedBoundary selectedVorticity selectedCalculation)
    · exact certifyPremiseFreeAtomStep context
        .stateSeparationInterpretation .separationInterpretation
          .separationEnergyInterpretation
          (by decide) (by rfl) scope.1
    · exact certifyPremiseFreeAtomStep context .retainSeparationScope
        .separationScope .separationThresholdScope
          (by decide) (by rfl) scope.2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSeparationResult
          [.boundaryReduction, .vorticityResult, .separationCalculation,
            .directedPressureRise, .separationInterpretation,
            .separationScope]
          .separationResult (by decide) (by decide)
      intro premises
      have selectedBoundary :=
        atomOfPremiseIn context premises .boundaryReduction
          .establishedBoundaryLayerReduction (by simp) (by rfl)
      have selectedVorticity :=
        atomOfPremiseIn context premises .vorticityResult
          .establishedVorticityAndAccumulation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .separationCalculation
          .separationCalculation (by simp) (by rfl)
      have selectedPressureRise :=
        atomOfPremiseIn context premises .directedPressureRise
          .directedAdversePressureRise (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .separationInterpretation
          .separationEnergyInterpretation (by simp) (by rfl)
      have selectedThresholdScope :=
        atomOfPremiseIn context premises .separationScope
          .separationThresholdScope (by simp) (by rfl)
      have selectedScope :
          context.framework.SeparationInterpretationAndScope :=
        ⟨selectedInterpretation, selectedThresholdScope⟩
      exact atomClaim context .separationResult
        .establishedSeparationResult (by rfl)
          (context.framework
            |>.adverse_pressure_and_boundary_vorticity_establish_qualified_separation
              selectedBoundary selectedVorticity selectedCalculation
                selectedPressureRise selectedScope)
  exact certifyRoute context .flowSeparation
    separationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem coupled_singular_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (separationCalculation : context.framework.SeparationCalculation)
    (separationScope : context.framework.SeparationInterpretationAndScope)
    (calculation : context.framework.CoupledDescriptionAndLimitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coupledSingularLimit := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have vorticityCertificate :=
    boundary_vorticity_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have separationCertificate :=
    flow_separation_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coupledRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.flowSeparation, .boundaryLayerReduction, .boundaryVorticity,
        .smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact separationCertificate
    · exact boundaryCertificate
    · exact vorticityCertificate
    · exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom coupledRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCoupledLimitCalculation, .deriveCoupledLimitResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyCoupledLimitCalculation .coupledLimitCalculation
          .coupledDescriptionAndLimitCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCoupledLimitResult
          [.separationResult, .coupledLimitCalculation]
          .coupledLimitResult (by decide) (by decide)
      intro premises
      have selectedSeparation :=
        atomOfPremiseIn context premises .separationResult
          .establishedSeparationResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .coupledLimitCalculation
          .coupledDescriptionAndLimitCalculation (by simp) (by rfl)
      exact atomClaim context .coupledLimitResult
        .establishedCoupledDescriptionAndLimit (by rfl)
          (context.framework
            |>.coupled_bulk_and_layer_descriptions_retain_selected_flow_in_limit
              selectedSeparation selectedCalculation)
  exact certifyRoute context .coupledSingularLimit
    coupledRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem qualitative_visualization_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (separationCalculation : context.framework.SeparationCalculation)
    (separationScope : context.framework.SeparationInterpretationAndScope)
    (coupledCalculation :
      context.framework.CoupledDescriptionAndLimitCalculation)
    (visualizationSetup : context.framework.VisualizationSetup)
    (calculation : context.framework.QualitativeVisualizationCalculation)
    (scope : context.framework.VisualizationScopeAssessment)
    (evidence : context.framework.VisualizationEvidenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualitativeVisualization := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have vorticityCertificate :=
    boundary_vorticity_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have separationCertificate :=
    flow_separation_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
  have coupledCertificate :=
    coupled_singular_limit_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
          coupledCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds visualizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.coupledSingularLimit, .flowSeparation, .boundaryLayerReduction,
        .boundaryVorticity, .smallViscosityRegime]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact coupledCertificate
    · exact separationCertificate
    · exact boundaryCertificate
    · exact vorticityCertificate
    · exact regimeCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom visualizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVisualizationSetup, .supplyVisualizationCalculation,
        .retainVisualizationScope, .deriveVisualizationResult,
        .supplyVisualizationEvidence, .deriveVisualizationSupport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateVisualizationSetup
        .visualizationSetup .visualizationSetup
          (by decide) (by rfl) visualizationSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyVisualizationCalculation .visualizationCalculation
          .qualitativeVisualizationCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .retainVisualizationScope
        .visualizationScope .visualizationScopeAssessment
          (by decide) (by rfl) scope
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVisualizationResult
          [.coupledLimitResult, .visualizationSetup, .visualizationCalculation,
            .visualizationScope]
          .visualizationResult (by decide) (by decide)
      intro premises
      have selectedCoupled :=
        atomOfPremiseIn context premises .coupledLimitResult
          .establishedCoupledDescriptionAndLimit (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .visualizationSetup
          .visualizationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .visualizationCalculation
          .qualitativeVisualizationCalculation (by simp) (by rfl)
      have selectedScope :=
        atomOfPremiseIn context premises .visualizationScope
          .visualizationScopeAssessment (by simp) (by rfl)
      exact atomClaim context .visualizationResult
        .establishedQualitativeVisualization (by rfl)
          (context.framework
            |>.water_channel_records_support_qualitative_not_quantitative_flow_picture
              selectedCoupled selectedSetup selectedCalculation
                selectedScope)
    · exact certifyPremiseFreeAtomStep context
        .supplyVisualizationEvidence .visualizationEvidence
          .visualizationEvidenceAssessment
          (by decide) (by rfl) evidence
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVisualizationSupport
          [.visualizationResult, .visualizationEvidence]
          .visualizationSupport (by decide) (by decide)
      intro premises
      have selectedVisualization :=
        atomOfPremiseIn context premises .visualizationResult
          .establishedQualitativeVisualization (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremiseIn context premises .visualizationEvidence
          .visualizationEvidenceAssessment (by simp) (by rfl)
      exact atomClaim context .visualizationSupport .visualizationModelSupport
        (by rfl)
          (context.framework
            |>.qualitative_visualization_supports_boundary_layer_model
              selectedVisualization selectedEvidence)
  exact certifyRoute context .qualitativeVisualization
    visualizationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem suction_intervention_route_is_semantically_realized
    (context : SemanticContext T)
    (observation : context.framework.ControlledSuctionObservation)
    (mediation : context.framework.SuctionMediation)
    (explanationBridge : context.framework.SuctionExplanationBridge)
    (evidence : context.framework.SuctionEvidenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suctionIntervention := by
  have stepsSound :
      argument.StepsSound context.interpretAtom suctionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySuctionObservation, .stateSuctionMediation,
        .stateSuctionExplanationBridge, .deriveSuctionResult,
        .supplySuctionEvidence, .deriveSuctionDiscrimination]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplySuctionObservation
        .suctionObservation .controlledSuctionObservation
          (by decide) (by rfl) observation
    · exact certifyPremiseFreeAtomStep context .stateSuctionMediation
        .suctionMediation .suctionMediation
          (by decide) (by rfl) mediation
    · exact certifyPremiseFreeAtomStep context
        .stateSuctionExplanationBridge .suctionExplanationBridge
          .suctionExplanationBridge
          (by decide) (by rfl) explanationBridge
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSuctionResult
          [.suctionObservation, .suctionMediation,
            .suctionExplanationBridge]
          .suctionResult (by decide) (by decide)
      intro premises
      have selectedObservation :=
        atomOfPremiseIn context premises .suctionObservation
          .controlledSuctionObservation (by simp) (by rfl)
      have selectedMediation :=
        atomOfPremiseIn context premises .suctionMediation
          .suctionMediation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremiseIn context premises .suctionExplanationBridge
          .suctionExplanationBridge (by simp) (by rfl)
      exact atomClaim context .suctionResult
        .establishedSuctionIntervention (by rfl)
          (context.framework
            |>.targeted_layer_interception_establishes_causal_mechanistic_route
              selectedObservation selectedMediation selectedBridge)
    · exact certifyPremiseFreeAtomStep context .supplySuctionEvidence
        .suctionEvidence .suctionEvidenceAssessment
          (by decide) (by rfl) evidence
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSuctionDiscrimination
          [.suctionResult, .suctionEvidence]
          .suctionDiscrimination (by decide) (by decide)
      intro premises
      have selectedSuction :=
        atomOfPremiseIn context premises .suctionResult
          .establishedSuctionIntervention (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremiseIn context premises .suctionEvidence
          .suctionEvidenceAssessment (by simp) (by rfl)
      exact atomClaim context .suctionDiscrimination
        .suctionModelDiscrimination (by rfl)
          (context.framework
            |>.suction_record_discriminates_coupled_layer_from_global_inviscid_model
              selectedSuction selectedEvidence)
  exact certifyRoute context .suctionIntervention suctionRoute (by rfl)
    (by
      change routedArgument.RoutesSemanticallyCertified
        context.interpretAtom []
      intro routeId routeMem
      simp at routeMem)
    stepsSound
      (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (flatPlateCalculation : context.framework.FlatPlateCalculation)
    (separationCalculation : context.framework.SeparationCalculation)
    (separationScope : context.framework.SeparationInterpretationAndScope)
    (coupledCalculation :
      context.framework.CoupledDescriptionAndLimitCalculation)
    (visualizationSetup : context.framework.VisualizationSetup)
    (visualizationCalculation :
      context.framework.QualitativeVisualizationCalculation)
    (visualizationScope : context.framework.VisualizationScopeAssessment)
    (visualizationEvidence :
      context.framework.VisualizationEvidenceAssessment)
    (suctionObservation : context.framework.ControlledSuctionObservation)
    (suctionMediation : context.framework.SuctionMediation)
    (suctionExplanationBridge : context.framework.SuctionExplanationBridge)
    (suctionEvidence : context.framework.SuctionEvidenceAssessment)
    (epistemicScope : context.framework.EpistemicScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have vorticityCertificate :=
    boundary_vorticity_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have flatPlateCertificate :=
    flat_plate_drag_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
        flatPlateCalculation
  have separationCertificate :=
    flow_separation_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
  have coupledCertificate :=
    coupled_singular_limit_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
          coupledCalculation
  have visualizationCertificate :=
    qualitative_visualization_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
          coupledCalculation visualizationSetup visualizationCalculation
            visualizationScope visualizationEvidence
  have suctionCertificate :=
    suction_intervention_route_is_semantically_realized
      context suctionObservation suctionMediation
        suctionExplanationBridge suctionEvidence
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallViscosityRegime, .boundaryVorticity, .boundaryLayerReduction,
        .flatPlateDrag, .flowSeparation, .coupledSingularLimit,
        .qualitativeVisualization, .suctionIntervention]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact regimeCertificate
    · exact vorticityCertificate
    · exact boundaryCertificate
    · exact flatPlateCertificate
    · exact separationCertificate
    · exact coupledCertificate
    · exact visualizationCertificate
    · exact suctionCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult, .retainEpistemicScope,
        .deriveQualifiedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleCompleteResult
          [.regimeSplit, .vorticityResult, .boundaryReduction,
            .flatPlateResult, .separationResult, .coupledLimitResult,
            .visualizationResult, .suctionResult]
          .completeResult (by decide) (by decide)
      intro premises
      have selectedRegime :=
        atomOfPremiseIn context premises .regimeSplit
          .establishedRegimeSplit (by simp) (by rfl)
      have selectedVorticity :=
        atomOfPremiseIn context premises .vorticityResult
          .establishedVorticityAndAccumulation (by simp) (by rfl)
      have selectedBoundary :=
        atomOfPremiseIn context premises .boundaryReduction
          .establishedBoundaryLayerReduction (by simp) (by rfl)
      have selectedFlatPlate :=
        atomOfPremiseIn context premises .flatPlateResult
          .establishedFlatPlateResult (by simp) (by rfl)
      have selectedSeparation :=
        atomOfPremiseIn context premises .separationResult
          .establishedSeparationResult (by simp) (by rfl)
      have selectedCoupled :=
        atomOfPremiseIn context premises .coupledLimitResult
          .establishedCoupledDescriptionAndLimit (by simp) (by rfl)
      have selectedVisualization :=
        atomOfPremiseIn context premises .visualizationResult
          .establishedQualitativeVisualization (by simp) (by rfl)
      have selectedSuction :=
        atomOfPremiseIn context premises .suctionResult
          .establishedSuctionIntervention (by simp) (by rfl)
      exact atomClaim context .completeResult .completePaperResult
        (by rfl)
          (context.framework
            |>.paper_routes_establish_complete_prandtl_argument
              selectedRegime selectedVorticity selectedBoundary
                selectedFlatPlate selectedSeparation selectedCoupled
                  selectedVisualization selectedSuction)
    · exact certifyPremiseFreeAtomStep context .retainEpistemicScope
        .epistemicScope .epistemicScopeAssessment
          (by decide) (by rfl) epistemicScope
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveQualifiedResult
          [.completeResult, .epistemicScope]
          .qualifiedResult (by decide) (by decide)
      intro premises
      have selectedComplete :=
        atomOfPremiseIn context premises .completeResult
          .completePaperResult (by simp) (by rfl)
      have selectedScope :=
        atomOfPremiseIn context premises .epistemicScope
          .epistemicScopeAssessment (by simp) (by rfl)
      exact atomClaim context .qualifiedResult
        .qualifiedCompletePaperResult (by rfl)
          (context.framework
            |>.complete_result_preserves_established_mechanism_and_open_quantification
              selectedComplete selectedScope)
  exact certifyRoute context .completeAssessment
    completeRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Prandtl route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (flatPlateCalculation : context.framework.FlatPlateCalculation)
    (separationCalculation : context.framework.SeparationCalculation)
    (separationScope : context.framework.SeparationInterpretationAndScope)
    (coupledCalculation :
      context.framework.CoupledDescriptionAndLimitCalculation)
    (visualizationSetup : context.framework.VisualizationSetup)
    (visualizationCalculation :
      context.framework.QualitativeVisualizationCalculation)
    (visualizationScope : context.framework.VisualizationScopeAssessment)
    (visualizationEvidence :
      context.framework.VisualizationEvidenceAssessment)
    (suctionObservation : context.framework.ControlledSuctionObservation)
    (suctionMediation : context.framework.SuctionMediation)
    (suctionExplanationBridge : context.framework.SuctionExplanationBridge)
    (suctionEvidence : context.framework.SuctionEvidenceAssessment)
    (epistemicScope : context.framework.EpistemicScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have regimeCertificate :=
    small_viscosity_regime_route_is_semantically_realized
      context setup regimeCalculation
  have vorticityCertificate :=
    boundary_vorticity_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation
  have boundaryCertificate :=
    boundary_layer_reduction_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
  have flatPlateCertificate :=
    flat_plate_drag_route_is_semantically_realized
      context setup regimeCalculation boundaryScope boundaryCalculation
        flatPlateCalculation
  have separationCertificate :=
    flow_separation_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
  have coupledCertificate :=
    coupled_singular_limit_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
          coupledCalculation
  have visualizationCertificate :=
    qualitative_visualization_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation separationCalculation separationScope
          coupledCalculation visualizationSetup visualizationCalculation
            visualizationScope visualizationEvidence
  have suctionCertificate :=
    suction_intervention_route_is_semantically_realized
      context suctionObservation suctionMediation
        suctionExplanationBridge suctionEvidence
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context setup regimeCalculation vorticityCalculation boundaryScope
        boundaryCalculation flatPlateCalculation separationCalculation
          separationScope coupledCalculation visualizationSetup
            visualizationCalculation visualizationScope visualizationEvidence
              suctionObservation suctionMediation suctionExplanationBridge
                suctionEvidence epistemicScope
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.SmallViscosityProblemSetup)
    (regimeCalculation : context.framework.SmallViscosityRegimeCalculation)
    (vorticityCalculation :
      context.framework.VorticityAndAccumulationCalculation)
    (boundaryScope : context.framework.BoundaryLayerSurfacePathScope)
    (boundaryCalculation :
      context.framework.BoundaryLayerReductionCalculation)
    (flatPlateCalculation : context.framework.FlatPlateCalculation)
    (separationCalculation : context.framework.SeparationCalculation)
    (separationScope : context.framework.SeparationInterpretationAndScope)
    (coupledCalculation :
      context.framework.CoupledDescriptionAndLimitCalculation)
    (visualizationSetup : context.framework.VisualizationSetup)
    (visualizationCalculation :
      context.framework.QualitativeVisualizationCalculation)
    (visualizationScope : context.framework.VisualizationScopeAssessment)
    (visualizationEvidence :
      context.framework.VisualizationEvidenceAssessment)
    (suctionObservation : context.framework.ControlledSuctionObservation)
    (suctionMediation : context.framework.SuctionMediation)
    (suctionExplanationBridge : context.framework.SuctionExplanationBridge)
    (suctionEvidence : context.framework.SuctionEvidenceAssessment)
    (epistemicScope : context.framework.EpistemicScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context setup regimeCalculation
      vorticityCalculation boundaryScope boundaryCalculation
        flatPlateCalculation separationCalculation separationScope
          coupledCalculation visualizationSetup visualizationCalculation
            visualizationScope visualizationEvidence suctionObservation
              suctionMediation suctionExplanationBridge suctionEvidence
                epistemicScope
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Prandtl1904
