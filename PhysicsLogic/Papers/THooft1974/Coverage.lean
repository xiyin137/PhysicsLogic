import PhysicsLogic.Papers.THooft1974
import PhysicsLogic.Papers.THooft1974.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for 't Hooft 1974

Every source-map atom is interpreted by the paper-local planar gauge-theory
semantics. Each result step recovers its selected predecessor outputs and
local contracts from the checked premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.THooft1974

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : THooftTypes) where
  framework : PlanarGaugeFramework T
  selectedRank : Nat

namespace SemanticContext

variable {T : THooftTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .gaugeInvariantCountingSetup =>
      context.framework.GaugeInvariantCountingSetup
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram
  | .indexLineCalculation =>
      context.framework.IndexLineCalculation
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram
  | .indexCountingResult =>
      context.framework.indexLinesContinueThroughSource
          context.framework.selectedPlanarDiagram ∧
        context.framework.eachClosedIndexLoopContributesRank
          context.framework.selectedPlanarDiagram
  | .universalIndexSurfaceCalculation =>
      context.framework.UniversalIndexSurfaceCalculation
  | .universalTopologicalWeightCalculation =>
      context.framework.UniversalTopologicalWeightCalculation
  | .topologicalWeightSourceFormula =>
      context.framework.UniversalTopologicalWeightSourceFormulaAt
  | .topologicalClassification =>
      context.framework.TopologicalClassification
  | .largeRankTrajectory =>
      context.framework.THooftLargeRankTrajectory
  | .rankIndexedFamilyVaries =>
      context.framework.RankIndexedFamilyVaries
  | .hadronicObservableAvailable =>
      context.framework.HadronicObservableAvailable
  | .nonleadingHadronicContributionWitness =>
      context.framework.NonleadingHadronicContributionWitness
  | .selectedLeadingDiagramSetup =>
      context.framework.SelectedLeadingDiagramSetup context.selectedRank
  | .planarDominanceCalculation =>
      context.framework.PlanarDominanceCalculation
  | .sharedAsymptoticOrganization =>
      context.framework.toLargeRankContext
        |>.FixedCouplingAsymptoticallyOrganizedAt
          context.framework.fixedRescaledCoupling
            context.framework.selectedRegime context.framework.HadronicSector
  | .selectedPlanarLeadingResult =>
      context.framework.SelectedPlanarLeadingResult
  | .meshPartitionedSurface =>
      context.framework.meshPartitionedSurface
        context.framework.selectedPlanarDiagram
  | .dualComparisonCalculation =>
      context.framework.DualComparisonCalculation
  | .conditionalDualComparison =>
      context.framework.oneOverRankActsAsDualCoupling
          context.framework.selectedRegime ∧
        context.framework.meshPartitionedSurface
            context.framework.selectedPlanarDiagram ∧
          (context.framework.meshToContinuumBridge
              context.framework.selectedPlanarDiagram
                context.framework.selectedStringDescription →
            context.framework.dualStringApproximation
              context.framework.planarLimitDescription
                context.framework.selectedStringDescription)
  | .lightConeLocalSetup =>
      context.framework.LightConeLocalSetup
        context.framework.selectedPlanarDiagram
  | .lightConeBlockCalculation =>
      context.framework.LightConeBlockCalculation
        context.framework.selectedPlanarDiagram
  | .planarBlockSurfaceRepresentation =>
      context.framework.PlanarBlockSurfaceRepresentation
        context.framework.selectedPlanarDiagram
  | .hamiltonianPartsSetup =>
      context.framework.PlanarHamiltonianLocalSetup
  | .hamiltonianReconstructionCalculation =>
      context.framework.HamiltonianReconstructionCalculation
  | .planarHamiltonianEstablished =>
      context.framework.PlanarHamiltonianEstablished
  | .quarkAntiquarkSector =>
      context.framework.quarkAntiquarkSectorSelected
        context.framework.planarHamiltonian
  | .bindingInterpretationBridge =>
      context.framework.BindingInterpretationBridge
  | .programScopeAssessment =>
      context.framework.ProgramScopeAssessment
  | .conditionalBindingConclusion =>
      (context.framework.discreteSpectrum
          (context.framework.spectrumOf context.framework.planarHamiltonian) →
        context.framework.quarksInseparable
            context.framework.planarHamiltonian ∧
          context.framework.particlesCondenseIntoString
            context.framework.planarHamiltonian) ∧
        ¬context.framework.satisfactoryBoundQuarkTheoryEstablished
            context.framework.selectedFiniteRankTheory ∧
          ¬context.framework.baryonExpansionControlled
              context.framework.selectedFiniteRankTheory ∧
            context.framework.simpleBareCouplingExpansionFailsForSpectrum
                context.framework.selectedFiniteRankTheory ∧
              context.framework.oneOverRankMayOrganizeFiniteRankPhysics
                context.framework.selectedFiniteRankTheory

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

private theorem certifyPremiseAwareAtomStep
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

theorem index_counting_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.GaugeInvariantCountingSetup
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram)
    (calculation :
      context.framework.IndexLineCalculation
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .indexCounting := by
  have setupClaim :=
    atomClaim context .countingSetup .gaugeInvariantCountingSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .indexCalculation .indexLineCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom indexCountingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCountingSetup, .supplyIndexCalculation, .deriveIndexResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCountingSetup
        .countingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyIndexCalculation
        .indexCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveIndexResult
        [.countingSetup, .indexCalculation]
          .indexResult .indexCountingResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .countingSetup .gaugeInvariantCountingSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .indexCalculation .indexLineCalculation (by simp) (by rfl)
      exact context.framework
        |>.gauge_invariant_sources_make_index_counting_available
          context.framework.selectedSource
            context.framework.selectedPlanarDiagram
              selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds indexCountingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .indexCounting indexCountingRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem topological_rank_counting_route_is_semantically_realized
    (context : SemanticContext T)
    (surfaceCalculation :
      context.framework.UniversalIndexSurfaceCalculation)
    (weightCalculation :
      context.framework.UniversalTopologicalWeightCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalRankCounting := by
  have surfaceClaim :=
    atomClaim context .surfaceCalculation
      .universalIndexSurfaceCalculation (by rfl) surfaceCalculation
  have weightClaim :=
    atomClaim context .weightCalculation
      .universalTopologicalWeightCalculation (by rfl) weightCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom topologyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySurfaceCalculation, .supplyWeightCalculation,
        .retainTopologicalWeightSourceFormula,
        .deriveTopologyClassification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySurfaceCalculation
        .surfaceCalculation (by decide) surfaceClaim
    · exact certifyPremiseFreeStep context .supplyWeightCalculation
        .weightCalculation (by decide) weightClaim
    · apply certifyPremiseAwareAtomStep context
        .retainTopologicalWeightSourceFormula
        [.weightCalculation]
          .topologicalWeightSourceFormula .topologicalWeightSourceFormula
          (by decide) (by rfl)
      intro premises
      have selectedWeight := atomOfPremiseIn context premises
        .weightCalculation .universalTopologicalWeightCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.universal_topological_weight_calculation_retains_equations_three_two_through_three_seven
          selectedWeight
    · apply certifyPremiseAwareAtomStep context
        .deriveTopologyClassification
        [.surfaceCalculation, .topologicalWeightSourceFormula]
          .topologyClassification .topologicalClassification
          (by decide) (by rfl)
      intro premises
      have selectedSurface := atomOfPremiseIn context premises
        .surfaceCalculation .universalIndexSurfaceCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .topologicalWeightSourceFormula .topologicalWeightSourceFormula
          (by simp) (by rfl)
      exact context.framework
        |>.index_surface_and_euler_counting_classify_all_source_diagrams
          selectedSurface selectedFormula
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds topologyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .topologicalRankCounting topologyRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem topology_route_exposes_topological_weight_source_formula
    (context : SemanticContext T)
    (weightCalculation :
      context.framework.UniversalTopologicalWeightCalculation) :
    context.interpretAtom .topologicalWeightSourceFormula :=
  context.framework
    |>.universal_topological_weight_calculation_retains_equations_three_two_through_three_seven
      weightCalculation

theorem planar_large_rank_dominance_route_is_semantically_realized
    (context : SemanticContext T)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topologicalRankCounting)
    (trajectory : context.framework.THooftLargeRankTrajectory)
    (varies : context.framework.RankIndexedFamilyVaries)
    (observable : context.framework.HadronicObservableAvailable)
    (nonleadingWitness :
      context.framework.NonleadingHadronicContributionWitness)
    (setup :
      context.framework.SelectedLeadingDiagramSetup context.selectedRank)
    (calculation : context.framework.PlanarDominanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planarLargeRankDominance := by
  have trajectoryClaim :=
    atomClaim context .rankTrajectory .largeRankTrajectory
      (by rfl) trajectory
  have variationClaim :=
    atomClaim context .familyVariation .rankIndexedFamilyVaries
      (by rfl) varies
  have observableClaim :=
    atomClaim context .observableAvailable .hadronicObservableAvailable
      (by rfl) observable
  have nonleadingClaim :=
    atomClaim context .nonleadingWitness
      .nonleadingHadronicContributionWitness (by rfl) nonleadingWitness
  have setupClaim :=
    atomClaim context .leadingSetup .selectedLeadingDiagramSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .dominanceCalculation
      .planarDominanceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom planarRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRankTrajectory, .stateRankFamilyVariation,
        .stateHadronicObservable, .stateNonleadingContribution,
        .stateLeadingSetup, .supplyDominanceCalculation,
        .deriveAsymptoticOrganization, .derivePlanarLeadingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRankTrajectory
        .rankTrajectory (by decide) trajectoryClaim
    · exact certifyPremiseFreeStep context .stateRankFamilyVariation
        .familyVariation (by decide) variationClaim
    · exact certifyPremiseFreeStep context .stateHadronicObservable
        .observableAvailable (by decide) observableClaim
    · exact certifyPremiseFreeStep context .stateNonleadingContribution
        .nonleadingWitness (by decide) nonleadingClaim
    · exact certifyPremiseFreeStep context .stateLeadingSetup
        .leadingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDominanceCalculation
        .dominanceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveAsymptoticOrganization
        [.topologyClassification, .rankTrajectory, .familyVariation,
          .observableAvailable, .nonleadingWitness, .dominanceCalculation]
          .asymptoticOrganization .sharedAsymptoticOrganization
          (by decide) (by rfl)
      intro premises
      have classification := atomOfPremiseIn context premises
        .topologyClassification .topologicalClassification
          (by simp) (by rfl)
      have selectedTrajectory := atomOfPremiseIn context premises
        .rankTrajectory .largeRankTrajectory (by simp) (by rfl)
      have selectedVariation := atomOfPremiseIn context premises
        .familyVariation .rankIndexedFamilyVaries (by simp) (by rfl)
      have selectedObservable := atomOfPremiseIn context premises
        .observableAvailable .hadronicObservableAvailable
          (by simp) (by rfl)
      have selectedWitness := atomOfPremiseIn context premises
        .nonleadingWitness .nonleadingHadronicContributionWitness
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dominanceCalculation .planarDominanceCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.topological_suppression_realizes_shared_asymptotic_organization
          selectedVariation selectedObservable selectedTrajectory
            classification selectedCalculation selectedWitness
    · apply certifyPremiseAwareAtomStep context
        .derivePlanarLeadingResult
        [.topologyClassification, .rankTrajectory, .leadingSetup,
          .dominanceCalculation]
          .planarLeadingResult .selectedPlanarLeadingResult
          (by decide) (by rfl)
      intro premises
      have classification := atomOfPremiseIn context premises
        .topologyClassification .topologicalClassification
          (by simp) (by rfl)
      have selectedTrajectory := atomOfPremiseIn context premises
        .rankTrajectory .largeRankTrajectory (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .leadingSetup .selectedLeadingDiagramSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dominanceCalculation .planarDominanceCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.selected_hadronic_diagram_is_planar_at_leading_order
          context.selectedRank selectedTrajectory classification
            selectedCalculation selectedSetup
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds planarRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.topologicalRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact topologyCertificate
  exact
    certifyRoute context .planarLargeRankDominance planarRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dual_string_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topologicalRankCounting)
    (mesh :
      context.framework.meshPartitionedSurface
        context.framework.selectedPlanarDiagram)
    (calculation : context.framework.DualComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualStringComparison := by
  have meshClaim :=
    atomClaim context .meshSurface .meshPartitionedSurface
      (by rfl) mesh
  have calculationClaim :=
    atomClaim context .dualCalculation .dualComparisonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dualRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeshSurface, .supplyDualCalculation, .deriveDualComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeshSurface
        .meshSurface (by decide) meshClaim
    · exact certifyPremiseFreeStep context .supplyDualCalculation
        .dualCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveDualComparison
        [.topologyClassification, .meshSurface, .dualCalculation]
          .dualComparison .conditionalDualComparison (by decide) (by rfl)
      intro premises
      have classification := atomOfPremiseIn context premises
        .topologyClassification .topologicalClassification
          (by simp) (by rfl)
      have selectedMesh := atomOfPremiseIn context premises
        .meshSurface .meshPartitionedSurface (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dualCalculation .dualComparisonCalculation (by simp) (by rfl)
      exact context.framework
        |>.rank_expansion_has_dual_topology_but_string_limit_is_conditional
          classification selectedMesh selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dualRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.topologicalRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact topologyCertificate
  exact
    certifyRoute context .dualStringComparison dualRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem light_cone_surface_representation_route_is_semantically_realized
    (context : SemanticContext T)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topologicalRankCounting)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .planarLargeRankDominance)
    (localSetup :
      context.framework.LightConeLocalSetup
        context.framework.selectedPlanarDiagram)
    (calculation :
      context.framework.LightConeBlockCalculation
        context.framework.selectedPlanarDiagram) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightConeSurfaceRepresentation := by
  have setupClaim :=
    atomClaim context .lightConeSetup .lightConeLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .lightConeCalculation .lightConeBlockCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom lightConeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLightConeSetup, .supplyLightConeCalculation,
        .deriveBlockRepresentation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLightConeSetup
        .lightConeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLightConeCalculation
        .lightConeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBlockRepresentation
        [.planarLeadingResult, .lightConeSetup, .lightConeCalculation]
          .blockRepresentation .planarBlockSurfaceRepresentation
          (by decide) (by rfl)
      intro premises
      have planarResult := atomOfPremiseIn context premises
        .planarLeadingResult .selectedPlanarLeadingResult
          (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .lightConeSetup .lightConeLocalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .lightConeCalculation .lightConeBlockCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.light_cone_coordinates_turn_planar_diagrams_into_gaussian_block_surfaces
          context.framework.selectedPlanarDiagram
            planarResult.2.2.2.2.1 selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lightConeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.planarLargeRankDominance, .topologicalRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact planarCertificate
    · exact topologyCertificate
  exact
    certifyRoute context .lightConeSurfaceRepresentation lightConeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem planar_hamiltonian_route_is_semantically_realized
    (context : SemanticContext T)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topologicalRankCounting)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .planarLargeRankDominance)
    (lightConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lightConeSurfaceRepresentation)
    (localSetup : context.framework.PlanarHamiltonianLocalSetup)
    (calculation :
      context.framework.HamiltonianReconstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planarHamiltonian := by
  have setupClaim :=
    atomClaim context .hamiltonianSetup .hamiltonianPartsSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .hamiltonianCalculation
      .hamiltonianReconstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom hamiltonianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHamiltonianSetup, .supplyHamiltonianCalculation,
        .establishPlanarHamiltonian]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHamiltonianSetup
        .hamiltonianSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyHamiltonianCalculation
        .hamiltonianCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .establishPlanarHamiltonian
        [.blockRepresentation, .hamiltonianSetup, .hamiltonianCalculation]
          .hamiltonianEstablished .planarHamiltonianEstablished
          (by decide) (by rfl)
      intro premises
      have blockRepresentation := atomOfPremiseIn context premises
        .blockRepresentation .planarBlockSurfaceRepresentation
          (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .hamiltonianSetup .hamiltonianPartsSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .hamiltonianCalculation .hamiltonianReconstructionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.free_and_interaction_hamiltonians_reproduce_planar_diagram_evolution
          blockRepresentation selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hamiltonianRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lightConeSurfaceRepresentation, .planarLargeRankDominance,
        .topologicalRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact lightConeCertificate
    · exact planarCertificate
    · exact topologyCertificate
  exact
    certifyRoute context .planarHamiltonian hamiltonianRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem binding_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (topologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topologicalRankCounting)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .planarLargeRankDominance)
    (lightConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lightConeSurfaceRepresentation)
    (hamiltonianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .planarHamiltonian)
    (quarkSector :
      context.framework.quarkAntiquarkSectorSelected
        context.framework.planarHamiltonian)
    (bridge : context.framework.BindingInterpretationBridge)
    (scope : context.framework.ProgramScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bindingAndScope := by
  have sectorClaim :=
    atomClaim context .quarkSector .quarkAntiquarkSector
      (by rfl) quarkSector
  have bridgeClaim :=
    atomClaim context .bindingBridge .bindingInterpretationBridge
      (by rfl) bridge
  have scopeClaim :=
    atomClaim context .scopeAssessment .programScopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom bindingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuarkSector, .stateBindingBridge, .stateScopeAssessment,
        .deriveConditionalBinding]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuarkSector
        .quarkSector (by decide) sectorClaim
    · exact certifyPremiseFreeStep context .stateBindingBridge
        .bindingBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveConditionalBinding
        [.hamiltonianEstablished, .quarkSector, .bindingBridge,
          .scopeAssessment]
          .bindingConclusion .conditionalBindingConclusion
          (by decide) (by rfl)
      intro premises
      have established := atomOfPremiseIn context premises
        .hamiltonianEstablished .planarHamiltonianEstablished
          (by simp) (by rfl)
      have selectedSector := atomOfPremiseIn context premises
        .quarkSector .quarkAntiquarkSector (by simp) (by rfl)
      have selectedBridge := atomOfPremiseIn context premises
        .bindingBridge .bindingInterpretationBridge (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .scopeAssessment .programScopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.discrete_planar_hamiltonian_spectrum_would_bind_quarks_but_remains_open
          established selectedSector selectedBridge selectedScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bindingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.planarHamiltonian, .lightConeSurfaceRepresentation,
        .planarLargeRankDominance, .topologicalRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact hamiltonianCertificate
    · exact lightConeCertificate
    · exact planarCertificate
    · exact topologyCertificate
  exact
    certifyRoute context .bindingAndScope bindingRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (countingSetup :
      context.framework.GaugeInvariantCountingSetup
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram)
    (indexCalculation :
      context.framework.IndexLineCalculation
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram)
    (surfaceCalculation :
      context.framework.UniversalIndexSurfaceCalculation)
    (weightCalculation :
      context.framework.UniversalTopologicalWeightCalculation)
    (trajectory : context.framework.THooftLargeRankTrajectory)
    (varies : context.framework.RankIndexedFamilyVaries)
    (observable : context.framework.HadronicObservableAvailable)
    (nonleadingWitness :
      context.framework.NonleadingHadronicContributionWitness)
    (leadingSetup :
      context.framework.SelectedLeadingDiagramSetup context.selectedRank)
    (dominanceCalculation :
      context.framework.PlanarDominanceCalculation)
    (mesh :
      context.framework.meshPartitionedSurface
        context.framework.selectedPlanarDiagram)
    (dualCalculation :
      context.framework.DualComparisonCalculation)
    (lightConeSetup :
      context.framework.LightConeLocalSetup
        context.framework.selectedPlanarDiagram)
    (lightConeCalculation :
      context.framework.LightConeBlockCalculation
        context.framework.selectedPlanarDiagram)
    (hamiltonianSetup :
      context.framework.PlanarHamiltonianLocalSetup)
    (hamiltonianCalculation :
      context.framework.HamiltonianReconstructionCalculation)
    (quarkSector :
      context.framework.quarkAntiquarkSectorSelected
        context.framework.planarHamiltonian)
    (bindingBridge :
      context.framework.BindingInterpretationBridge)
    (scope : context.framework.ProgramScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have counting :=
    index_counting_route_is_semantically_realized
      context countingSetup indexCalculation
  have topology :=
    topological_rank_counting_route_is_semantically_realized
      context surfaceCalculation weightCalculation
  have planar :=
    planar_large_rank_dominance_route_is_semantically_realized
      context topology trajectory varies observable nonleadingWitness
        leadingSetup dominanceCalculation
  have dual :=
    dual_string_comparison_route_is_semantically_realized
      context topology mesh dualCalculation
  have lightCone :=
    light_cone_surface_representation_route_is_semantically_realized
      context topology planar lightConeSetup lightConeCalculation
  have hamiltonian :=
    planar_hamiltonian_route_is_semantically_realized
      context topology planar lightCone
        hamiltonianSetup hamiltonianCalculation
  have binding :=
    binding_and_scope_route_is_semantically_realized
      context topology planar lightCone hamiltonian
        quarkSector bindingBridge scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact counting
  · exact topology
  · exact planar
  · exact dual
  · exact lightCone
  · exact hamiltonian
  · exact binding

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (countingSetup :
      context.framework.GaugeInvariantCountingSetup
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram)
    (indexCalculation :
      context.framework.IndexLineCalculation
        context.framework.selectedSource
          context.framework.selectedPlanarDiagram)
    (surfaceCalculation :
      context.framework.UniversalIndexSurfaceCalculation)
    (weightCalculation :
      context.framework.UniversalTopologicalWeightCalculation)
    (trajectory : context.framework.THooftLargeRankTrajectory)
    (varies : context.framework.RankIndexedFamilyVaries)
    (observable : context.framework.HadronicObservableAvailable)
    (nonleadingWitness :
      context.framework.NonleadingHadronicContributionWitness)
    (leadingSetup :
      context.framework.SelectedLeadingDiagramSetup context.selectedRank)
    (dominanceCalculation :
      context.framework.PlanarDominanceCalculation)
    (mesh :
      context.framework.meshPartitionedSurface
        context.framework.selectedPlanarDiagram)
    (dualCalculation :
      context.framework.DualComparisonCalculation)
    (lightConeSetup :
      context.framework.LightConeLocalSetup
        context.framework.selectedPlanarDiagram)
    (lightConeCalculation :
      context.framework.LightConeBlockCalculation
        context.framework.selectedPlanarDiagram)
    (hamiltonianSetup :
      context.framework.PlanarHamiltonianLocalSetup)
    (hamiltonianCalculation :
      context.framework.HamiltonianReconstructionCalculation)
    (quarkSector :
      context.framework.quarkAntiquarkSectorSelected
        context.framework.planarHamiltonian)
    (bindingBridge :
      context.framework.BindingInterpretationBridge)
    (scope : context.framework.ProgramScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context countingSetup
      indexCalculation surfaceCalculation weightCalculation trajectory varies
        observable nonleadingWitness leadingSetup dominanceCalculation mesh
          dualCalculation lightConeSetup lightConeCalculation hamiltonianSetup
            hamiltonianCalculation quarkSector bindingBridge scope
  intro routeId
  cases routeId with
  | indexCounting =>
      exact routesCertified .indexCounting
        (by native_decide)
  | topologicalRankCounting =>
      exact routesCertified .topologicalRankCounting
        (by native_decide)
  | planarLargeRankDominance =>
      exact routesCertified .planarLargeRankDominance
        (by native_decide)
  | dualStringComparison =>
      exact routesCertified .dualStringComparison
        (by native_decide)
  | lightConeSurfaceRepresentation =>
      exact routesCertified .lightConeSurfaceRepresentation
        (by native_decide)
  | planarHamiltonian =>
      exact routesCertified .planarHamiltonian
        (by native_decide)
  | bindingAndScope =>
      exact routesCertified .bindingAndScope
        (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.THooft1974
