import PhysicsLogic.Papers.Penrose1965
import PhysicsLogic.Papers.Penrose1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Penrose 1965

Every source-map atom has paper-local proposition-valued semantics. The route
certificates keep collapse construction, global focusing, topology, physical
alternatives, and interpretive scope logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Penrose1965

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : PenroseTypes) where
  framework : CollapseFramework T

namespace SemanticContext

variable {T : PenroseTypes}

def TrappedResult (context : SemanticContext T) : Prop :=
  context.framework.trappedSurfaceConstructionCalculated
      context.framework.nonsphericalCollapse
        context.framework.selectedTrappedSurface
          context.framework.selectedSpacetime
            context.framework.selectedRegime ∧
    context.framework.closedSpacelikeSurfaceIn
      context.framework.selectedTrappedSurface
        context.framework.selectedSpacetime
          context.framework.selectedRegime ∧
    context.framework.trappedToward
      context.framework.selectedTrappedSurface
        context.framework.futureDirection context.framework.selectedSpacetime
          context.framework.selectedRegime ∧
    context.framework.nullEnergyCondition
        context.framework.selectedSpacetime context.framework.selectedRegime ∧
      context.framework.SelectedFutureTrappedSurfaceGeometryAt

def AlternativesResult (context : SemanticContext T) : Prop :=
  (context.framework.negativeLocalEnergyOccurs
        context.framework.selectedMatter context.framework.selectedSpacetime
          context.framework.selectedRegime ∨
      context.framework.fieldEquationsViolated
        context.framework.selectedEquations context.framework.selectedSpacetime
          context.framework.selectedRegime ∨
      ¬context.framework.nullCompleteToward
        context.framework.selectedSpacetime context.framework.futureDirection
          context.framework.selectedRegime ∨
      context.framework.spacetimeConceptFailsAtHighCurvature
        context.framework.selectedSpacetime context.framework.selectedRegime) ∧
    context.framework.physicalAlternativesExhaustAssessment
      context.framework.selectedSpacetime context.framework.selectedRegime

def QualifiedConclusion (context : SemanticContext T) : Prop :=
  (¬context.framework.nullCompleteToward
      context.framework.selectedSpacetime context.framework.futureDirection
        context.framework.selectedRegime) ∧
    ¬context.framework.curvatureDivergenceCalculated
      context.framework.selectedSpacetime context.framework.selectedRegime ∧
    ¬context.framework.blackHoleExistenceEstablished
      context.framework.selectedSpacetime context.framework.selectedRegime ∧
    ¬context.framework.visibleSingularityQuestionSettled
      context.framework.selectedSpacetime context.framework.selectedRegime

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .symmetryMotivationSetup =>
      context.framework.SymmetryMotivationSetup
  | .symmetryScopeAssessment =>
      context.framework.SymmetryScopeAssessment
  | .genericCollapseNotSettled =>
      ¬context.framework.settlesGenericNonsymmetricCollapse
        context.framework.sphericalReference
  | .collapseAndMatterSetup =>
      context.framework.CollapseAndMatterSetup
  | .trappedSurfaceConstruction =>
      context.framework.TrappedSurfaceConstruction
  | .futureTrappedSurface =>
      context.TrappedResult
  | .globalCausalSetup =>
      context.framework.GlobalCausalSetup
  | .futureNullCompletenessHypothesis =>
      context.framework.nullCompleteToward
        context.framework.selectedSpacetime context.framework.futureDirection
          context.framework.selectedRegime
  | .orthogonalNullCongruenceSetup =>
      context.framework.OrthogonalNullCongruenceSetupCalculation
  | .opticalScalarEvolutionCalculation =>
      context.framework.OpticalScalarEvolutionCalculation
  | .printedOpticalScalarFocusingFormula =>
      context.framework.AllNormalPrintedOpticalScalarFocusingFormulasAt
  | .finiteAffineAreaCollapseCalculation =>
      context.framework.FiniteAffineAreaCollapseCalculation
  | .areaCollapseCausticInterpretation =>
      context.framework.AreaCollapseCausticInterpretation
  | .sharedCongruenceFocusing =>
      context.framework.toCongruenceFocusingContext
        |>.EstablishedCongruenceFocusingAt
          context.framework.focusingModel
  | .orthogonalFamilyFocusingInterpretation =>
      context.framework.OrthogonalFamilyFocusingInterpretation
  | .nullFocusingCalculation =>
      context.framework.orthogonalNullCongruencesFocusAtFiniteAffineParameter
        context.framework.selectedTrappedSurface
          context.framework.futureDirection context.framework.selectedSpacetime
            context.framework.selectedRegime
  | .compactBoundaryBridge =>
      context.framework.CompactBoundaryCalculation
  | .compactBoundaryCalculation =>
      context.framework.causalBoundaryOf
          context.framework.futureCausalBoundary
            context.framework.selectedTrappedSurface
              context.framework.futureDirection
                context.framework.selectedSpacetime
                  context.framework.selectedRegime ∧
        context.framework.boundaryCompact
          context.framework.futureCausalBoundary
  | .noncompactCauchyDegreeObstruction =>
      context.framework.NoncompactCauchyDegreeObstruction
  | .futureNullIncompleteness =>
      ¬context.framework.nullCompleteToward
        context.framework.selectedSpacetime context.framework.futureDirection
          context.framework.selectedRegime
  | .physicalAlternativesAssessment =>
      context.framework.PhysicalAlternativesAssessment
  | .alternativesExhaustive =>
      context.framework.physicalAlternativesExhaustAssessment
        context.framework.selectedSpacetime context.framework.selectedRegime
  | .physicalAlternatives =>
      context.AlternativesResult
  | .paperScope =>
      context.framework.PaperScope
  | .qualifiedConclusion =>
      context.QualifiedConclusion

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

theorem trapped_surface_atom_retains_both_future_null_families
    (context : SemanticContext T)
    (result : context.interpretAtom .futureTrappedSurface) :
    context.framework.SelectedFutureTrappedSurfaceGeometryAt :=
  result.2.2.2.2

theorem trapped_surface_atom_has_negative_area_derivatives_at_every_point
    (context : SemanticContext T) (result : context.interpretAtom .futureTrappedSurface) :
    ∀ point family,
      deriv (context.framework.trappedSurfaceNullGeometryReadout.areaAt point family)
        context.framework.trappedSurfaceNullGeometryReadout.initialParameter < 0 :=
  context.framework.trappedSurfaceNullGeometryReadout.the_initial_area_derivative_is_negative_for_both_families
    (context.trapped_surface_atom_retains_both_future_null_families result).2

theorem optical_evolution_atoms_identify_the_initial_geometric_convergence
    (context : SemanticContext T)
    (global : context.interpretAtom .globalCausalSetup)
    (trapped : context.interpretAtom .futureTrappedSurface)
    (evolution : context.interpretAtom .opticalScalarEvolutionCalculation) :
    context.framework.convergenceValueAt context.framework.orthogonalFutureNullCongruence
        context.framework.futureDirection (context.framework.affineParameterValue context.framework.initialAffineParameter) =
      context.framework.trappedSurfaceNullGeometryReadout.convergenceAt
        context.framework.selectedSurfacePoint context.framework.selectedNullFamily := by
  have selected : context.framework.FutureTrappedSurfaceSetup :=
    ⟨rfl, trapped.2.1, trapped.2.2.1⟩
  have calculation := evolution context.framework.selectedSurfacePoint context.framework.selectedNullFamily
    selected global.2.2.2.2.2.2
  exact context.framework.the_initial_optical_convergence_is_computed_from_the_selected_surface
    (context.trapped_surface_atom_retains_both_future_null_families trapped)
    calculation.2.1.1 calculation.2.1.2

theorem optical_evolution_atoms_identify_every_initial_geometric_convergence
    (context : SemanticContext T)
    (global : context.interpretAtom .globalCausalSetup)
    (trapped : context.interpretAtom .futureTrappedSurface)
    (evolution : context.interpretAtom .opticalScalarEvolutionCalculation) :
    ∀ (point : context.framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
      context.framework.convergenceValueAt (context.framework.normalCongruence point family)
          context.framework.futureDirection
          (context.framework.affineParameterValue context.framework.initialAffineParameter) =
        context.framework.trappedSurfaceNullGeometryReadout.convergenceAt point family := by
  intro point family
  have selected : context.framework.FutureTrappedSurfaceSetup := ⟨rfl, trapped.2.1, trapped.2.2.1⟩
  have calculation := evolution point family selected global.2.2.2.2.2.2
  exact context.framework.each_initial_optical_convergence_is_computed_from_its_surface_normal
    point family (context.trapped_surface_atom_retains_both_future_null_families trapped)
    calculation.2.1.1 calculation.2.1.2

theorem focusing_atom_has_one_actual_zero_bound_for_every_normal
    (context : SemanticContext T)
    (focusing : context.interpretAtom .nullFocusingCalculation) :
    ∃ terminal : Real, context.framework.trappedSurfaceNullGeometryReadout.initialParameter < terminal ∧
      ∀ (point : context.framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
        ∃ parameter : T.Parameter,
          context.framework.affineParameterValue parameter ∈ Set.Ioc
            context.framework.trappedSurfaceNullGeometryReadout.initialParameter terminal ∧
          context.framework.nullCrossSectionalAreaValueAt (context.framework.normalAreaProfile point family)
            (context.framework.affineParameterValue parameter) = 0 := by
  obtain ⟨terminal, future, allNormals⟩ := focusing.2.2
  refine ⟨terminal, future, ?_⟩
  intro point family
  obtain ⟨_inSpacetime, _geodesic, _orthogonal, _represented,
    parameter, withinBound, zero, _caustic, _focus⟩ := allNormals point family
  exact ⟨parameter, withinBound, zero⟩

theorem focusing_atom_has_a_genuine_compact_surface_domain
    (context : SemanticContext T)
    (focusing : context.interpretAtom .nullFocusingCalculation) :
    context.framework.trappedSurfaceNullGeometryReadout.ClosedSurfaceDomainAt :=
  focusing.2.1

theorem topology_atom_retains_original_signed_degree_projection
    (context : SemanticContext T)
    (degree : context.interpretAtom .noncompactCauchyDegreeObstruction) :
    context.framework.SelectedCauchyDegreeProjectionAt :=
  degree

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
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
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

theorem symmetry_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SymmetryMotivationSetup)
    (assessment : context.framework.SymmetryScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .symmetryScope := by
  have setupClaim :=
    atomClaim context .symmetrySetup .symmetryMotivationSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .symmetryAssessment .symmetryScopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom symmetryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSymmetrySetup, .assessSymmetryScope, .deriveGenericScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSymmetrySetup
        .symmetrySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessSymmetryScope
        .symmetryAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveGenericScope
        [.symmetrySetup, .symmetryAssessment] .symmetryResult
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.symmetrySetup, .symmetryAssessment]
        premises .symmetrySetup .symmetryMotivationSetup
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.symmetrySetup, .symmetryAssessment]
        premises .symmetryAssessment .symmetryScopeAssessment
          (by simp) (by rfl)
      exact atomClaim context .symmetryResult .genericCollapseNotSettled
        (by rfl)
        (context.framework
          |>.symmetric_exact_solutions_do_not_settle_generic_collapse
            selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds symmetryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .symmetryScope symmetryRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem trapped_surface_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CollapseAndMatterSetup)
    (calculation : context.framework.TrappedSurfaceConstruction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trappedSurface := by
  have setupClaim :=
    atomClaim context .collapseSetup .collapseAndMatterSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .trappedCalculation .trappedSurfaceConstruction
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom trappedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCollapseSetup, .supplyTrappedCalculation,
        .deriveTrappedSurface]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCollapseSetup
        .collapseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTrappedCalculation
        .trappedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTrappedSurface
        [.collapseSetup, .trappedCalculation] .trappedResult
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.collapseSetup, .trappedCalculation]
        premises .collapseSetup .collapseAndMatterSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.collapseSetup, .trappedCalculation]
        premises .trappedCalculation .trappedSurfaceConstruction
          (by simp) (by rfl)
      exact atomClaim context .trappedResult .futureTrappedSurface
        (by rfl)
        (context.framework
          |>.critical_nonspherical_collapse_produces_a_future_trapped_surface
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trappedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .trappedSurface trappedRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem global_incompleteness_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trappedSurface)
    (global : context.framework.GlobalCausalSetup)
    (selection :
      context.framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : context.framework.OpticalScalarEvolutionCalculation)
    (collapse : context.framework.FiniteAffineAreaCollapseCalculation)
    (caustic : context.framework.AreaCollapseCausticInterpretation)
    (family : context.framework.OrthogonalFamilyFocusingInterpretation)
    (compactBoundary : context.framework.CompactBoundaryCalculation)
    (topology : context.framework.NoncompactCauchyDegreeObstruction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .globalIncompleteness := by
  have globalClaim :=
    atomClaim context .globalSetup .globalCausalSetup (by rfl) global
  have selectionClaim :=
    atomClaim context .nullCongruenceSetup
      .orthogonalNullCongruenceSetup (by rfl) selection
  have evolutionClaim :=
    atomClaim context .opticalScalarEvolution
      .opticalScalarEvolutionCalculation (by rfl) evolution
  have collapseClaim :=
    atomClaim context .finiteAffineCollapse
      .finiteAffineAreaCollapseCalculation (by rfl) collapse
  have causticClaim :=
    atomClaim context .causticInterpretation
      .areaCollapseCausticInterpretation (by rfl) caustic
  have familyClaim :=
    atomClaim context .familyInterpretation
      .orthogonalFamilyFocusingInterpretation (by rfl) family
  have boundaryBridgeClaim :=
    atomClaim context .boundaryBridge .compactBoundaryBridge
      (by rfl) compactBoundary
  have topologyClaim :=
    atomClaim context .topologyObstruction
      .noncompactCauchyDegreeObstruction (by rfl) topology
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds incompletenessRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.trappedSurface]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact trappedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        incompletenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGlobalSetup, .supposeFutureNullCompleteness,
        .selectOrthogonalNullCongruence, .supplyOpticalScalarEvolution,
        .retainPrintedOpticalScalarFormula, .supplyFiniteAffineCollapse,
        .interpretAreaCollapseAsCaustic,
        .realizeSharedCongruenceFocusing,
        .stateOrthogonalFamilyInterpretation, .supplyFocusingCalculation,
        .supplyBoundaryBridge, .supplyBoundaryCalculation,
        .supplyTopologyObstruction,
        .deriveFutureIncompleteness]
    have stepIdsNodup : argument.stepIds.Nodup := by
      decide
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGlobalSetup
        .globalSetup (by decide) globalClaim
    · exact PaperArgument.stepSound_of_reductio_hypothesis_lookup
        argument context.interpretAtom .supposeFutureNullCompleteness
          stepIdsNodup (by decide)
    · exact certifyPremiseFreeStep context .selectOrthogonalNullCongruence
        .nullCongruenceSetup
          (by decide) selectionClaim
    · exact certifyPremiseFreeStep context .supplyOpticalScalarEvolution
        .opticalScalarEvolution (by decide) evolutionClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedOpticalScalarFormula
        [.globalSetup, .trappedResult, .opticalScalarEvolution]
        .opticalScalarFormula (by decide)
      intro premises
      have routeGlobal := atomOfPremise context
        [.globalSetup, .trappedResult, .opticalScalarEvolution]
        premises .globalSetup .globalCausalSetup (by simp) (by rfl)
      have routeTrapped := atomOfPremise context
        [.globalSetup, .trappedResult, .opticalScalarEvolution]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have routeEvolution := atomOfPremise context
        [.globalSetup, .trappedResult, .opticalScalarEvolution]
        premises .opticalScalarEvolution .opticalScalarEvolutionCalculation
          (by simp) (by rfl)
      exact atomClaim context .opticalScalarFormula
        .printedOpticalScalarFocusingFormula (by rfl)
          (context.framework
            |>.optical_scalar_evolution_retains_every_normal_focusing_formula
              ⟨rfl, routeTrapped.2.1, routeTrapped.2.2.1⟩
              routeGlobal.2.2.2.2.2.2 routeEvolution)
    · exact certifyPremiseFreeStep context .supplyFiniteAffineCollapse
        .finiteAffineCollapse (by decide) collapseClaim
    · exact certifyPremiseFreeStep context .interpretAreaCollapseAsCaustic
        .causticInterpretation
          (by decide) causticClaim
    · apply certifyPremiseAwareStep context
        .realizeSharedCongruenceFocusing
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        .sharedFocusing (by decide)
      intro premises
      have routeGlobal := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .globalSetup .globalCausalSetup (by simp) (by rfl)
      have routeTrapped := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have routeComplete := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .futureCompletenessHypothesis
          .futureNullCompletenessHypothesis (by simp) (by rfl)
      have routeSelection := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .nullCongruenceSetup .orthogonalNullCongruenceSetup
          (by simp) (by rfl)
      have routeEvolution := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .opticalScalarEvolution .opticalScalarEvolutionCalculation
          (by simp) (by rfl)
      have routeCollapse := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .finiteAffineCollapse .finiteAffineAreaCollapseCalculation
          (by simp) (by rfl)
      have routeCaustic := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution,
          .finiteAffineCollapse, .causticInterpretation]
        premises .causticInterpretation .areaCollapseCausticInterpretation
          (by simp) (by rfl)
      exact atomClaim context .sharedFocusing .sharedCongruenceFocusing
        (by rfl)
        (context.framework
          |>.penrose_optical_scalar_route_realizes_shared_congruence_focusing
            routeGlobal
            ⟨rfl, routeTrapped.2.1, routeTrapped.2.2.1⟩ routeComplete
              routeSelection routeEvolution routeCollapse routeCaustic)
    · exact certifyPremiseFreeStep context
        .stateOrthogonalFamilyInterpretation
        .familyInterpretation
          (by decide) familyClaim
    · apply certifyPremiseAwareStep context .supplyFocusingCalculation
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        .focusingCalculation (by decide)
      intro premises
      have routeGlobal := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .globalSetup .globalCausalSetup (by simp) (by rfl)
      have routeTrapped := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have routeComplete := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .futureCompletenessHypothesis .futureNullCompletenessHypothesis (by simp) (by rfl)
      have routeSelection := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .nullCongruenceSetup .orthogonalNullCongruenceSetup (by simp) (by rfl)
      have routeEvolution := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .opticalScalarEvolution .opticalScalarEvolutionCalculation (by simp) (by rfl)
      have routeCollapse := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .finiteAffineCollapse .finiteAffineAreaCollapseCalculation (by simp) (by rfl)
      have routeCaustic := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .causticInterpretation .areaCollapseCausticInterpretation (by simp) (by rfl)
      have routeFamily := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .nullCongruenceSetup, .opticalScalarEvolution, .finiteAffineCollapse,
          .causticInterpretation, .familyInterpretation]
        premises .familyInterpretation .orthogonalFamilyFocusingInterpretation (by simp) (by rfl)
      have allNormals := context.framework.optical_scalar_route_supplies_null_focusing_calculation
        routeSelection routeEvolution routeCollapse routeCaustic routeFamily
      exact atomClaim context .focusingCalculation .nullFocusingCalculation (by rfl)
        (allNormals routeGlobal.2 ⟨routeTrapped.2.1, routeTrapped.2.2.1⟩ routeComplete)
    · exact certifyPremiseFreeStep context .supplyBoundaryBridge
        .boundaryBridge (by decide) boundaryBridgeClaim
    · apply certifyPremiseAwareStep context .supplyBoundaryCalculation
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        .boundaryCalculation (by decide)
      intro premises
      have routeGlobal := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        premises .globalSetup .globalCausalSetup (by simp) (by rfl)
      have routeTrapped := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have routeComplete := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        premises .futureCompletenessHypothesis
          .futureNullCompletenessHypothesis (by simp) (by rfl)
      have routeFocused := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        premises .focusingCalculation .nullFocusingCalculation
          (by simp) (by rfl)
      have routeBoundaryBridge := atomOfPremise context
        [.globalSetup, .trappedResult, .futureCompletenessHypothesis,
          .focusingCalculation, .boundaryBridge]
        premises .boundaryBridge .compactBoundaryBridge
          (by simp) (by rfl)
      exact atomClaim context .boundaryCalculation
        .compactBoundaryCalculation (by rfl)
          (routeBoundaryBridge routeGlobal.2
            ⟨routeTrapped.2.1, routeTrapped.2.2.1⟩
              routeComplete routeFocused)
    · exact certifyPremiseFreeStep context .supplyTopologyObstruction
        .topologyObstruction
          (by decide) topologyClaim
    · apply certifyPremiseAwareStep context .deriveFutureIncompleteness
        [.futureCompletenessHypothesis, .globalSetup, .trappedResult,
          .boundaryCalculation, .topologyObstruction]
        .incompletenessResult (by decide)
      intro premises
      have routeGlobal := atomOfPremise context
        [.futureCompletenessHypothesis, .globalSetup, .trappedResult,
          .boundaryCalculation, .topologyObstruction]
        premises .globalSetup .globalCausalSetup (by simp) (by rfl)
      have routeTrapped := atomOfPremise context
        [.futureCompletenessHypothesis, .globalSetup, .trappedResult,
          .boundaryCalculation, .topologyObstruction]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have routeBoundary := atomOfPremise context
        [.futureCompletenessHypothesis, .globalSetup, .trappedResult,
          .boundaryCalculation, .topologyObstruction]
        premises .boundaryCalculation .compactBoundaryCalculation
          (by simp) (by rfl)
      have routeTopology := atomOfPremise context
        [.futureCompletenessHypothesis, .globalSetup, .trappedResult,
          .boundaryCalculation, .topologyObstruction]
        premises .topologyObstruction .noncompactCauchyDegreeObstruction
          (by simp) (by rfl)
      exact atomClaim context .incompletenessResult
        .futureNullIncompleteness (by rfl) fun _ =>
          (context.framework
            |>.original_degree_projection_realizes_shared_topology_obstruction
              routeTopology) routeGlobal.2
            ⟨routeTrapped.2.1, routeTrapped.2.2.1⟩
              routeBoundary.1 routeBoundary.2
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.incompletenessResult, .opticalScalarFormula]
    have dependencyClaims :=
      RoutedArgument.routeDependencyClaimsHold_of_certified_routes
        routedArgument context.interpretAtom incompletenessRoute
          (by decide) dependencies
    have inheritedTrappedResult := atomOfPremise context
      (routedArgument.routeDependencyClaims incompletenessRoute)
      dependencyClaims .trappedResult .futureTrappedSurface
        (by decide) (by rfl)
    have trapped : context.framework.FutureTrappedSurfaceSetup :=
      ⟨rfl, inheritedTrappedResult.2.1, inheritedTrappedResult.2.2.1⟩
    have focusing : context.framework.NullFocusingCalculation :=
      context.framework
        |>.optical_scalar_route_supplies_null_focusing_calculation
          selection evolution collapse caustic family
    have result :=
      context.framework
        |>.trapped_surface_and_global_assumptions_force_future_null_incompleteness
          global trapped focusing compactBoundary topology
    intro claimId claimMem
    simp at claimMem
    rcases claimMem with rfl | rfl
    · exact atomClaim context .incompletenessResult
        .futureNullIncompleteness (by rfl) result
    · exact atomClaim context .opticalScalarFormula
        .printedOpticalScalarFocusingFormula (by rfl)
          (context.framework
            |>.optical_scalar_evolution_retains_every_normal_focusing_formula
              trapped global.2.2.2.2.2.2 evolution)

theorem physical_alternatives_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trappedSurface)
    (assessment : context.framework.PhysicalAlternativesAssessment)
    (exhaustive :
      context.framework.physicalAlternativesExhaustAssessment
        context.framework.selectedSpacetime context.framework.selectedRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalAlternatives := by
  have assessmentClaim :=
    atomClaim context .alternativesAssessment
      .physicalAlternativesAssessment (by rfl) assessment
  have exhaustiveClaim :=
    atomClaim context .alternativesExhaustive .alternativesExhaustive
      (by rfl) exhaustive
  have stepsSound :
      argument.StepsSound context.interpretAtom alternativesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAlternativesAssessment, .stateAlternativesExhaustive,
        .derivePhysicalAlternatives]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAlternativesAssessment
        .alternativesAssessment (by decide) assessmentClaim
    · exact certifyPremiseFreeStep context .stateAlternativesExhaustive
        .alternativesExhaustive (by decide) exhaustiveClaim
    · apply certifyPremiseAwareStep context .derivePhysicalAlternatives
        [.trappedResult, .alternativesAssessment, .alternativesExhaustive]
          .alternativesResult (by decide)
      intro premises
      have selectedTrappedResult := atomOfPremise context
        [.trappedResult, .alternativesAssessment, .alternativesExhaustive]
        premises .trappedResult .futureTrappedSurface (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.trappedResult, .alternativesAssessment, .alternativesExhaustive]
        premises .alternativesAssessment .physicalAlternativesAssessment
          (by simp) (by rfl)
      have selectedExhaustive := atomOfPremise context
        [.trappedResult, .alternativesAssessment, .alternativesExhaustive]
        premises .alternativesExhaustive .alternativesExhaustive
          (by simp) (by rfl)
      have selectedTrapped : context.framework.FutureTrappedSurfaceSetup :=
        ⟨rfl, selectedTrappedResult.2.1, selectedTrappedResult.2.2.1⟩
      exact atomClaim context .alternativesResult .physicalAlternatives
        (by rfl)
        (context.framework
          |>.trapped_collapse_supports_the_papers_physical_alternatives
            selectedTrapped selectedAssessment selectedExhaustive)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds alternativesRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.trappedSurface]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact trappedCertificate
  exact certifyRoute context .physicalAlternatives alternativesRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trappedSurface)
    (incompletenessCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .globalIncompleteness)
    (scope : context.framework.PaperScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scope .paperScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePaperScope, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .statePaperScope
        .scope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.incompletenessResult, .scope] .conclusion
          (by decide)
      intro premises
      have selectedIncomplete := atomOfPremise context
        [.incompletenessResult, .scope]
        premises .incompletenessResult .futureNullIncompleteness
          (by simp) (by rfl)
      have selectedScope := atomOfPremise context
        [.incompletenessResult, .scope]
        premises .scope .paperScope (by simp) (by rfl)
      exact atomClaim context .conclusion .qualifiedConclusion
        (by rfl)
        ⟨selectedIncomplete, selectedScope.1, selectedScope.2.1,
          selectedScope.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.globalIncompleteness, .trappedSurface]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact incompletenessCertificate
    · exact trappedCertificate
  exact certifyRoute context .scope scopeRoute (by rfl)
    dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (symmetrySetup : context.framework.SymmetryMotivationSetup)
    (symmetryAssessment : context.framework.SymmetryScopeAssessment)
    (collapseSetup : context.framework.CollapseAndMatterSetup)
    (trappedCalculation : context.framework.TrappedSurfaceConstruction)
    (global : context.framework.GlobalCausalSetup)
    (selection :
      context.framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : context.framework.OpticalScalarEvolutionCalculation)
    (collapse : context.framework.FiniteAffineAreaCollapseCalculation)
    (caustic : context.framework.AreaCollapseCausticInterpretation)
    (family : context.framework.OrthogonalFamilyFocusingInterpretation)
    (compactBoundary : context.framework.CompactBoundaryCalculation)
    (topology : context.framework.NoncompactCauchyDegreeObstruction)
    (alternativesAssessment :
      context.framework.PhysicalAlternativesAssessment)
    (alternativesExhaustive :
      context.framework.physicalAlternativesExhaustAssessment
        context.framework.selectedSpacetime context.framework.selectedRegime)
    (scope : context.framework.PaperScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have symmetryCertificate :=
    symmetry_scope_route_is_semantically_realized
      context symmetrySetup symmetryAssessment
  have trappedCertificate :=
    trapped_surface_route_is_semantically_realized
      context collapseSetup trappedCalculation
  have incompletenessCertificate :=
    global_incompleteness_route_is_semantically_realized
      context trappedCertificate global selection evolution collapse caustic
        family compactBoundary topology
  have alternativesCertificate :=
    physical_alternatives_route_is_semantically_realized
      context trappedCertificate alternativesAssessment alternativesExhaustive
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context trappedCertificate incompletenessCertificate scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.symmetryScope, .trappedSurface, .globalIncompleteness,
      .physicalAlternatives, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact symmetryCertificate
  · exact trappedCertificate
  · exact incompletenessCertificate
  · exact alternativesCertificate
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (symmetrySetup : context.framework.SymmetryMotivationSetup)
    (symmetryAssessment : context.framework.SymmetryScopeAssessment)
    (collapseSetup : context.framework.CollapseAndMatterSetup)
    (trappedCalculation : context.framework.TrappedSurfaceConstruction)
    (global : context.framework.GlobalCausalSetup)
    (selection :
      context.framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : context.framework.OpticalScalarEvolutionCalculation)
    (collapse : context.framework.FiniteAffineAreaCollapseCalculation)
    (caustic : context.framework.AreaCollapseCausticInterpretation)
    (family : context.framework.OrthogonalFamilyFocusingInterpretation)
    (compactBoundary : context.framework.CompactBoundaryCalculation)
    (topology : context.framework.NoncompactCauchyDegreeObstruction)
    (alternativesAssessment :
      context.framework.PhysicalAlternativesAssessment)
    (alternativesExhaustive :
      context.framework.physicalAlternativesExhaustAssessment
        context.framework.selectedSpacetime context.framework.selectedRegime)
    (scope : context.framework.PaperScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context symmetrySetup
    symmetryAssessment collapseSetup trappedCalculation global selection
      evolution collapse caustic family compactBoundary topology
        alternativesAssessment alternativesExhaustive scope

end SemanticContext

end PhysicsLogic.Papers.Penrose1965
